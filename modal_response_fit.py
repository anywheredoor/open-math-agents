import argparse
from fractions import Fraction as F
from math import gcd, isfinite, sqrt
from pathlib import Path

from core_profile_fit import (
    MeridionalProjection, add_modes, add_sampled_cross, complex_parts, flatten_complex, gram_fit, multiplicity,
    positive_residual_keys, projected_samples, radial_envelope, sampled_linearization, sampled_residual, symmetric_modes,
)
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, ZERO_VECTOR, curl, divergence
from fundamental_wave_fit import MeridionalQuadrature, inner
from preconditioned_profile_residual import SampledWeightedVelocityDual, fitted_combination, free_action
from profile_interpolation import cubic_roots_between, evaluate, minimum_quartic, quadratic_norm_coefficients
from second_tail_correction import homogeneous
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis, write_checkpoint
from verify_profile_checkpoint import verify_checkpoint


VELOCITY_DUAL_SECTORS = {(0, 0), (0, 2), (19, 1), (38, 0), (38, 2)}


class MixedResidualProjection:
    def __init__(self, momentum, velocity, momentum_scale):
        self.momentum = momentum
        self.velocity = velocity
        self.momentum_scale = momentum_scale

    def complement(self, raw):
        velocity = self.velocity.complement(raw) if self.velocity is not None else [0.0] * len(raw)
        return velocity + [self.momentum_scale * value for value in self.momentum.complement(raw)]


def response_basis(index, frequency, axes=(True, False), vertical_powers=None, radial_scales=None):
    m, n = index
    if vertical_powers is None:
        vertical_powers = (1, 3) if m == 0 else (0, 1, 2)
    if radial_scales is None:
        radial_scales = ((2, 0), (2, 8), (4, 18))
    for axial in axes:
        radial_power = m if axial else m + 1
        for j in vertical_powers:
            for degree, window in radial_scales:
                exponent = F(radial_power + j + degree, 2)
                envelope = radial_envelope(exponent, radial_power, j, window)
                if n:
                    parts = (envelope, {}), ({}, envelope)
                else:
                    parts = ((envelope, {}),) if j % 2 else (({}, envelope),)
                for pair in parts:
                    potential = (ZERO, ZERO, pair) if axial else (ZERO, pair, ZERO)
                    yield curl(potential, index, frequency)


def response_blocks(index, frequency, split):
    if not split:
        yield response_basis(index, frequency)
        return
    powers = ((1, 3, 5),) if index[0] == 0 else ((0, 2, 4), (1, 3, 5))
    for axis in (True, False):
        for vertical_powers in powers:
            yield response_basis(index, frequency, axes=(axis,), vertical_powers=vertical_powers,
                                 radial_scales=((2, 0), (2, 8), (2, 18), (4, 26)))


def sampled_minus_laplacian(modes, samples, frequency):
    return {index: samples.vector(curl(curl(vector, index, frequency), index, frequency))
            for index, vector in modes.items() if min(index) >= 0}


def enstrophy_inner(laplacian, force, *, count=multiplicity):
    return sum(count(index) * inner(values, force[index])
               for index, values in laplacian.items() if index in force)


def enstrophy_sensitivity_fields(modes, keys, samples, frequency):
    size = len(samples.points)
    weights = [point[3] for point in samples.points]
    fields, vorticities, laplacians = {}, {}, {}
    for index, vector in modes.items():
        omega = curl(vector, index, frequency)
        fields[index] = complex_parts(samples.vector(vector), size)
        vorticities[index] = complex_parts(samples.vector(omega), size)
        laplacians[index] = complex_parts(samples.vector(curl(omega, index, frequency)), size)
    v_cross_q, q_cross_omega = {}, {}
    for index in keys:
        v_cross_q[index] = [[0j] * size for _ in range(3)]
        q_cross_omega[index] = [[0j] * size for _ in range(3)]
        for m, n in modes:
            left, right = (m, n), (index[0] - m, index[1] - n)
            if right in modes:
                add_sampled_cross(v_cross_q[index], fields[left], laplacians[right], weights, float(AMPLITUDE))
                add_sampled_cross(q_cross_omega[index], laplacians[left], vorticities[right], weights, float(AMPLITUDE))
    return tuple(map(flatten_complex, (laplacians, v_cross_q, q_cross_omega)))


def enstrophy_line(laplacian, laplacian_step, initial, forward, raw_columns, factors, *, count=multiplicity):
    base_linear = inner(factors, [enstrophy_inner(laplacian, column, count=count) for column in raw_columns])
    step_linear = inner(factors, [enstrophy_inner(laplacian_step, column, count=count) for column in raw_columns])
    base_initial = enstrophy_inner(laplacian, initial, count=count)
    step_initial = enstrophy_inner(laplacian_step, initial, count=count)
    return [base_initial, step_initial + base_linear,
            enstrophy_inner(laplacian, forward, count=count) - base_initial - base_linear + step_linear,
            enstrophy_inner(laplacian_step, forward, count=count) - step_initial - step_linear]


def enstrophy_step_factor(defect, residual, maximum):
    # The norm cap equals the initial norm. Subtract its constant before taking roots.
    derivative = [defect[1], 2*defect[2], 3*defect[3], 0.0]
    candidates = [0.0, maximum, *cubic_roots_between(defect, 0.0, maximum),
                  *cubic_roots_between(derivative, 0.0, maximum),
                  *cubic_roots_between(residual[1:], 0.0, maximum),
                  minimum_quartic(residual, maximum)]
    feasible = (factor for factor in candidates if evaluate(residual, factor) <= residual[0] * (1 + 1e-12))
    return min(feasible, key=lambda factor: (abs(evaluate(defect, factor)), evaluate(residual, factor)))


def fit_modal_step(modes, frequency, sector_count, split_responses=False, *, match_enstrophy=False,
                   enstrophy_directions=False, scale_squared=SCALE_SQUARED, radial_points=40, angular_points=16,
                   weighted_velocity=False, momentum_weight=0.0, resolve_steady=False, enstrophy_fraction=1.0,
                   dual_pressure=False, requested_modes=None, samples=None, projectors=None):
    order = gcd(*(m for m, _ in modes)) or 1
    assert all((m // order - n) % 2 == 0 for m, n in modes)
    assert all(divergence(vector, index, frequency) == ZERO for index, vector in modes.items())
    if samples is None:
        samples = MeridionalQuadrature(radial_points, angular_points)
    momentum_cache, velocity_cache = ({}, {}) if projectors is None else projectors

    def momentum_projector(index):
        if index not in momentum_cache:
            momentum_cache[index] = MeridionalProjection(trace_pressure_basis(index, frequency), samples)
        return momentum_cache[index]

    def velocity_projector(index):
        if index not in velocity_cache:
            velocity_cache[index] = SampledWeightedVelocityDual(index, samples, frequency, scale_squared, dual_pressure)
        return velocity_cache[index]

    initial = sampled_residual(modes, samples, frequency, scale_squared)
    keys = positive_residual_keys(modes)
    row_size = 6 * len(samples.points)
    if weighted_velocity:
        dual_sectors = {(m // 19 * order, n) for m, n in VELOCITY_DUAL_SECTORS}
        velocity = {index: velocity_projector(index) for index in keys if index in dual_sectors}
        if momentum_weight:
            momentum = {index: momentum_projector(index) for index in keys}
            momentum_values = projected_samples(initial, keys, momentum, samples)
            velocity_values = projected_samples(initial, sorted(velocity), velocity, samples)
            velocity_squared = inner(velocity_values, velocity_values)
            momentum_squared = inner(momentum_values, momentum_values)
            if not velocity_squared or not momentum_squared:
                print("one sampled objective has already reached zero", flush=True)
                return modes
            momentum_scale = sqrt(momentum_weight * velocity_squared / momentum_squared)
            row_size *= 2
            projection = {index: MixedResidualProjection(momentum[index], velocity.get(index), momentum_scale)
                          for index in keys}
            print("sampled objective momentum scale", momentum_scale, flush=True)
        else:
            keys = sorted(velocity)
            projection = velocity
    else:
        projection = {index: momentum_projector(index) for index in keys}
    score_label = ("mixed velocity and momentum" if momentum_weight else "weighted velocity dual"
                   if weighted_velocity else "projected momentum")
    scores = []
    for index in keys:
        if index in initial:
            values = projection[index].complement(initial[index])
            scores.append((multiplicity(index) * inner(values, values), index))
    ranked = sorted(scores, reverse=True)
    if requested_modes is None:
        sectors = ranked[:sector_count]
    else:
        sectors = [(score, index) for score, index in ranked if index in requested_modes]
        if {index for _, index in sectors} != requested_modes:
            raise ValueError("a requested Fourier mode is outside the sampled residual objective")
    if enstrophy_directions:
        base_q, v_cross_q, q_cross_omega = enstrophy_sensitivity_fields(
            modes, [index for _, index in sectors], samples, frequency)
    directions = []
    for squared, index in sectors:
        if resolve_steady and index == (0, 0):
            # Keep these columns separate until applying the full linearized convection.
            basis = list(response_basis(index, frequency, vertical_powers=(1, 3, 5),
                                        radial_scales=((2, 0), (2, 6), (2, 14))))
            assert all(homogeneous(vector, 1) == ZERO_VECTOR for vector in basis)
            directions.extend(symmetric_modes(vector, index) for vector in basis)
            print("steady response directions retained for the coupled fit", len(basis), flush=True)
            continue
        target = projection[index].complement(initial[index])
        count = 0
        for block in response_blocks(index, frequency, split_responses):
            basis = list(block)
            raw_actions = [samples.vector(free_action(v, index, 1, frequency, scale_squared)) for v in basis]
            actions = [projection[index].complement(raw) for raw in raw_actions]
            if weighted_velocity:
                # Some corrections are orthogonal to the chosen tests by parity.
                retained = [j for j, action in enumerate(actions) if inner(action, action) > 1e-26]
                if not retained:
                    continue
                basis, raw_actions, actions = ([row[j] for j in retained] for row in (basis, raw_actions, actions))
            pairings = [[inner(values, target) for values in actions]]
            if enstrophy_directions:
                defect_pairings = []
                for vector, raw in zip(basis, raw_actions):
                    omega = curl(vector, index, frequency)
                    q = curl(omega, index, frequency)
                    defect_pairings.append(inner(samples.vector(q), initial[index])
                                           + inner(base_q.get(index, ()), raw)
                                           + inner(samples.vector(omega), v_cross_q[index])
                                           + inner(samples.vector(vector), q_cross_omega[index]))
                pairings.append(defect_pairings)
            for row in pairings:
                response = fitted_combination(basis, actions, row)
                if response != ZERO_VECTOR:
                    assert homogeneous(response, 1) == ZERO_VECTOR
                    directions.append(symmetric_modes(response, index))
                    count += 1
        print("modal sector", index, "response directions", count, "sampled", score_label, "contribution", sqrt(squared),
              flush=True)
    if not directions:
        return modes

    if weighted_velocity and not momentum_weight:
        full_keys = keys
    else:
        full_keys = positive_residual_keys(set(modes).union(*(direction.keys() for direction in directions)))
        for index in full_keys:
            if index not in projection:
                momentum_row = momentum_projector(index)
                if momentum_weight:
                    velocity_row = velocity_projector(index) if index in dual_sectors else None
                    projection[index] = MixedResidualProjection(momentum_row, velocity_row, momentum_scale)
                else:
                    projection[index] = momentum_row
    size = len(samples.points)
    background = {index: (complex_parts(samples.vector(v), size),
                          complex_parts(samples.vector(curl(v, index, frequency)), size))
                  for index, v in modes.items()}
    values = projected_samples(initial, full_keys, projection, samples, row_size=row_size)
    squared = inner(values, values)
    raw_columns = [sampled_linearization(background, direction, samples, frequency, scale_squared)
                   for direction in directions]
    columns = [projected_samples(column, full_keys, projection, samples, row_size=row_size) for column in raw_columns]
    equality = None
    if match_enstrophy:
        laplacian = sampled_minus_laplacian(modes, samples, frequency)
        enstrophy = enstrophy_inner(laplacian, initial)
        sectors = [(multiplicity(index) * inner(values, initial[index]), index) for index, values in laplacian.items()]
        print("sampled enstrophy defect", enstrophy, "largest signed sector contributions",
              sorted(sectors, key=lambda item: abs(item[0]), reverse=True)[:5], flush=True)
        sensitivities = [enstrophy_inner(sampled_minus_laplacian(direction, samples, frequency), initial)
                         + enstrophy_inner(laplacian, column) for direction, column in zip(directions, raw_columns)]
        equality = (sensitivities, -enstrophy_fraction * enstrophy)
    fit = gram_fit(columns, values, equality)
    denominator = 10**10
    amounts = [F(round(value * denominator), denominator) for value in fit]
    step = {}
    for amount, direction in zip(amounts, directions):
        if amount:
            step = add_modes(step, direction, amount)
    factors = [float(amount) for amount in amounts]
    linear = [inner(factors, row) for row in zip(*columns)]

    def check(factor):
        candidate = add_modes(modes, step, factor)
        trial_force = sampled_residual(candidate, samples, frequency, scale_squared)
        return candidate, trial_force, projected_samples(trial_force, full_keys, projection, samples, row_size=row_size)

    full, forward_force, forward = check(F(1))
    quadratic = [t - a - b for t, a, b in zip(forward, values, linear)]
    polynomial = quadratic_norm_coefficients(values, linear, quadratic)
    if match_enstrophy:
        laplacian_step = sampled_minus_laplacian(step, samples, frequency)
        defect = enstrophy_line(laplacian, laplacian_step, initial, forward_force, raw_columns, factors)
        selected = enstrophy_step_factor(defect, polynomial, 2.0)
    else:
        selected = minimum_quartic(polynomial, 2.0)
    selected = F(round(selected * denominator), denominator)
    options = [(squared, F(0), modes, initial), (inner(forward, forward), F(1), full, forward_force)]
    if selected not in (0, 1):
        candidate, trial_force, checked = check(selected)
        options.append((inner(checked, checked), selected, candidate, trial_force))
    if match_enstrophy:
        eligible = [option for option in options if option[0] <= squared * (1 + 1e-10)]
        ranked = [(abs(enstrophy_inner(sampled_minus_laplacian(candidate, samples, frequency), force)), score, scale, candidate)
                  for score, scale, candidate, force in eligible]
        new_defect, new_squared, scale, fitted = min(ranked, key=lambda option: option[:2])
        print("sampled absolute enstrophy defect after step", new_defect, "starting defect", abs(enstrophy), flush=True)
    else:
        new_squared, scale, fitted, _ = min(options, key=lambda option: option[0])
    print("sampled", score_label, "residual score", sqrt(new_squared), "fraction", sqrt(new_squared / squared),
          "modal step factor", scale, flush=True)
    return fitted


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--sectors", type=int, default=4)
    parser.add_argument("--mode", nargs=2, type=int, action="append", metavar=("M", "N"),
                        help="fit this Fourier mode in place of ranking the sectors automatically")
    parser.add_argument("--iterations", type=int, default=1)
    parser.add_argument("--split-responses", action="store_true", help="fit separate potential directions and vertical parities")
    parser.add_argument("--match-enstrophy", action="store_true")
    parser.add_argument("--enstrophy-directions", action="store_true")
    parser.add_argument("--enstrophy-fraction", type=float, default=1.0,
                        help="target this fraction of the initial defect in the linearized enstrophy constraint")
    parser.add_argument("--weighted-velocity", action="store_true", help="fit the sampled weighted free-inverse defect")
    parser.add_argument("--dual-pressure", action="store_true", help="include gradients in the weighted dual tests")
    parser.add_argument("--momentum-weight", type=float, default=0.0,
                        help="add a relative squared projected momentum penalty to the weighted velocity objective")
    parser.add_argument("--resolve-steady", action="store_true",
                        help="keep the axisymmetric steady directions separate in the coupled fit")
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--radial-points", type=int, default=40)
    parser.add_argument("--angular-points", type=int, default=16)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if min(args.frequency, args.sectors, args.iterations, args.scale_squared, args.radial_points, args.angular_points) <= 0:
        parser.error("the frequency, scale, and counts must be positive")
    if args.enstrophy_directions and not args.match_enstrophy:
        parser.error("use --enstrophy-directions with --match-enstrophy")
    if not 0 < args.enstrophy_fraction <= 1 or (args.enstrophy_fraction != 1 and not args.match_enstrophy):
        parser.error("the enstrophy fraction must be in (0, 1] and requires --match-enstrophy when changed")
    if not isfinite(args.momentum_weight) or args.momentum_weight < 0 or (args.momentum_weight and not args.weighted_velocity):
        parser.error("the momentum weight must be finite and nonnegative and requires --weighted-velocity")
    if args.dual_pressure and not args.weighted_velocity:
        parser.error("dual pressure requires --weighted-velocity")
    requested_modes = {tuple(index) for index in args.mode} if args.mode else None
    if requested_modes and any(min(index) < 0 for index in requested_modes):
        parser.error("select nonnegative Fourier pairs")
    modes = read_checkpoint(args.checkpoint)
    current = modes
    samples = MeridionalQuadrature(args.radial_points, args.angular_points)
    projectors = {}, {}
    for step in range(1, args.iterations + 1):
        try:
            fitted = fit_modal_step(current, args.frequency, args.sectors, args.split_responses,
                                    match_enstrophy=args.match_enstrophy, enstrophy_directions=args.enstrophy_directions,
                                    scale_squared=args.scale_squared,
                                    radial_points=args.radial_points, angular_points=args.angular_points,
                                    weighted_velocity=args.weighted_velocity, momentum_weight=args.momentum_weight,
                                    resolve_steady=args.resolve_steady, enstrophy_fraction=args.enstrophy_fraction,
                                    dual_pressure=args.dual_pressure, requested_modes=requested_modes,
                                    samples=samples, projectors=projectors)
        except ValueError as error:
            parser.error(str(error))
        assert all(homogeneous(vector, 1) == homogeneous(modes.get(index, ZERO_VECTOR), 1)
                   for index, vector in fitted.items())
        write_checkpoint(args.output, fitted)
        print("saved modal selection at step", step, flush=True)
        if fitted == current:
            break
        current = fitted
    if args.verify:
        verify_checkpoint(fitted, args.frequency, scale_squared=args.scale_squared)
