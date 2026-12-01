import argparse
from fractions import Fraction as F
from math import exp, gcd, sqrt
from pathlib import Path

from core_profile_fit import (MeridionalProjection, add_modes, complex_parts, gram_fit, positive_residual_keys,
                              pressure_gradients, projected_samples, radial_envelope, sampled_linearization,
                              sampled_modes, sampled_residual)
from core_profile_fit import conjugate_multiplicity as rotating_count
from full_profile_residual import ZERO, ZERO_VECTOR, conjugate, curl, divergence, real_scale, similarity_drift
from fundamental_wave_fit import MeridionalQuadrature, inner
from modal_response_fit import (enstrophy_inner, enstrophy_line, enstrophy_step_factor, response_blocks,
                                sampled_minus_laplacian)
from preconditioned_profile_residual import SampledWeightedVelocityDual, fitted_combination, free_action
from profile_interpolation import evaluate, minimum_quartic, quadratic_norm_coefficients
from second_tail_correction import homogeneous
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis, write_checkpoint


def gaussian_nonaxisymmetric_square(modes, samples, scale_squared=SCALE_SQUARED):
    weights = [exp(-float(scale_squared) * (1 / t - 1) / 8) for t, *_ in samples.points] * 6
    return sum(inner(values, [weight * value for weight, value in zip(weights, values)])
               for (m, _), vector in modes.items() if m for values in [samples.vector(vector)])


def rotating_modes(modes, samples, scale_squared=SCALE_SQUARED):
    order = gcd(*(m for m, _ in modes))
    if not order:
        raise ValueError("the source must contain nonaxisymmetric modes")
    branch = {index: vector for index, vector in modes.items() if index[0] == order * index[1]}
    selected = gaussian_nonaxisymmetric_square(branch, samples, scale_squared)
    if not selected:
        raise ValueError("the source must contain a nonzero co-rotating branch")
    amplitude = F(format(sqrt(gaussian_nonaxisymmetric_square(modes, samples, scale_squared) / selected), ".12g"))
    return order, amplitude, {index: real_scale(amplitude, vector) if index[0] else vector
                              for index, vector in branch.items()}


def mean_pressure_basis():
    # A single rotating wave does not impose the half-turn reflection on its mean stress.
    return pressure_gradients((0, 0), offsets=(0, 1, 3, 6), parities=(0, 1, 2, 3, 4), unrestricted_mean=True)


def rotating_projector(index, frequency, samples):
    basis = mean_pressure_basis() if index == (0, 0) else trace_pressure_basis(index, frequency)
    return MeridionalProjection(basis, samples)


def rotating_projection(force, projectors, samples):
    return projected_samples(force, projectors, projectors, samples, count=rotating_count)


def rotating_weighted_projectors(order, samples, frequency, scale_squared, *, hardy_weight=False):
    return {(order * n, n): SampledWeightedVelocityDual(
        (order * n, n), samples, frequency, scale_squared, dual_pressure=True, unrestricted_mean=True,
        hardy_weight=hardy_weight)
        for n in range(3)}


def rotating_mean_directions(frequency, extended=False):
    vertical_powers = range(5) if extended else range(3)
    windows = (0, 4, 10, 18) if extended else (0, 6)
    for axial in (True, False):
        radial_power = 0 if axial else 1
        for vertical_power in vertical_powers:
            exponent = F(radial_power + vertical_power + 2, 2)
            for window in windows:
                potential = radial_envelope(exponent, radial_power, vertical_power, window), {}
                vector = curl((ZERO, ZERO, potential) if axial else (ZERO, potential, ZERO), (0, 0), frequency)
                yield {(0, 0): vector}


def sampled_dilation(modes, samples, frequency):
    fields = {index: tuple(similarity_drift(part, index[1], frequency) for part in vector)
              for index, vector in modes.items() if min(index) >= 0}
    return sampled_modes(fields, samples)


def nonaxisymmetric_samples(modes, samples):
    return sampled_modes({index: vector for index, vector in modes.items() if index[0] > 0}, samples)


def gaussian_core_constraint(modes, directions, samples, scale_squared, length_rates):
    data = nonaxisymmetric_samples(modes, samples)
    squared_radii = [(1 / t - 1) for t, *_ in samples.points] * 6
    scale = float(scale_squared)
    weights = [exp(-scale * radius / 8) for radius in squared_radii]
    weighted = {key: [weight * value for weight, value in zip(weights, values)] for key, values in data.items()}
    weight_derivative = [0.5 / scale - radius / 8 for radius in squared_radii]
    length_derivative = sum(inner(weighted[key], [value * rate for value, rate in zip(values, weight_derivative)])
                            for key, values in data.items())
    return [2 * sum(inner(weighted[key], values) for key, values in nonaxisymmetric_samples(direction, samples).items()
                    if key in weighted) + rate * length_derivative for direction, rate in zip(directions, length_rates)]


def select_balanced_step(modes, correction, frequency, samples, scale_squared, projectors, initial, linear, quadratic,
                         laplacian, dilation, force, forward_force, raw_columns, amounts, core_fraction,
                         weighted_score=None):
    q_step = sampled_minus_laplacian(correction, samples, frequency)
    d_step = sampled_dilation(correction, samples, frequency)
    enstrophy = enstrophy_line(laplacian, q_step, force, forward_force, raw_columns, amounts, count=rotating_count)
    slope = [enstrophy_inner(laplacian, dilation, count=rotating_count),
             enstrophy_inner(q_step, dilation, count=rotating_count) + enstrophy_inner(laplacian, d_step, count=rotating_count),
             enstrophy_inner(q_step, d_step, count=rotating_count)]
    d_base = rotating_projection(dilation, projectors, samples)
    d_delta = rotating_projection(d_step, projectors, samples)
    start = inner(initial, initial)
    if not start:
        return modes, scale_squared
    if core_fraction:
        original = nonaxisymmetric_samples(modes, samples)
        change = nonaxisymmetric_samples(correction, samples)
        zeros = [0.0] * (6 * len(samples.points))
        pairs = [(original.get(index, zeros), change.get(index, zeros)) for index in original.keys() | change.keys()]
        radii = [(1 / t - 1) for t, *_ in samples.points] * 6

        def core_square(t, length):
            weights = [exp(-float(length) * radius / 8) for radius in radii]
            return sqrt(float(length)) * sum(sum(w * (a + t * b)**2 for w, a, b in zip(weights, base, delta))
                                             for base, delta in pairs)

        starting_core = core_square(0.0, scale_squared)
    best = (start, F(0), scale_squared)
    for factor in (F(1, 2**j) for j in range(8)):
        t = float(factor)
        coefficient = evaluate(slope, t)
        if coefficient <= 0:
            continue
        length = F(round(10**10 * (float(scale_squared) - evaluate(enstrophy, t) / coefficient)), 10**10)
        if length <= 0:
            continue
        if core_fraction and core_square(t, length) < core_fraction**2 * starting_core:
            continue
        if weighted_score is None:
            shift = float(length - scale_squared)
            residual = [a + t * (b + t * c) + shift * (d + t * e)
                        for a, b, c, d, e in zip(initial, linear, quadratic, d_base, d_delta)]
            score = inner(residual, residual) * float(scale_squared / length)**1.5
        else:
            score = weighted_score(add_modes(modes, correction, factor), length)
        best = min(best, (score, factor, length))
    score, factor, length = best
    label = "weighted velocity dual" if weighted_score is not None else "momentum residual"
    print("rotating shape fit factor", factor, "initial and final squared lengths", scale_squared, length,
          "relative sampled physical", label, sqrt(score / start), flush=True)
    if core_fraction and starting_core:
        print("relative sampled Gaussian nonaxisymmetric core", sqrt(core_square(float(factor), length) / starting_core), flush=True)
    return add_modes(modes, correction, factor) if factor else modes, length


def fit_rotating_step(modes, order, frequency, samples, *, fit_steady, harmonics, match_enstrophy, enstrophy_fraction=1.0,
                      scale_squared=SCALE_SQUARED, balance_length=False, core_fraction=0.0, extended_steady=False,
                      weighted_velocity=False, hardy_weight=False, amplitude=AMPLITUDE):
    force = sampled_residual(modes, samples, frequency, scale_squared, amplitude)
    if balance_length:
        laplacian = sampled_minus_laplacian(modes, samples, frequency)
        dilation = sampled_dilation(modes, samples, frequency)
        slope = enstrophy_inner(laplacian, dilation, count=rotating_count)
        if slope <= 0:
            raise ValueError("the sampled enstrophy length coefficient is nonpositive")
        defect = enstrophy_inner(laplacian, force, count=rotating_count)
        scale_squared = F(round(10**10 * (float(scale_squared) - defect / slope)), 10**10)
        if scale_squared <= 0:
            raise ValueError("the input shape has no sampled positive enstrophy length")
        force = sampled_residual(modes, samples, frequency, scale_squared, amplitude)
    directions = list(rotating_mean_directions(frequency, extended_steady)) if fit_steady else []
    projectors = {index: rotating_projector(index, frequency, samples) for index in positive_residual_keys(modes)}
    for harmonic in sorted(harmonics):
        index = order * harmonic, harmonic
        if index not in force:
            raise ValueError(f"harmonic {harmonic} has no sampled forcing in the current profile")
        projector = projectors[index]
        target = projector.complement(force[index])
        old_count = len(directions)
        for block in response_blocks(index, frequency, split=True):
            basis = list(block)
            actions = [projector.complement(samples.vector(free_action(vector, index, 1, frequency, scale_squared)))
                       for vector in basis]
            response = fitted_combination(basis, actions, [inner(values, target) for values in actions])
            if response != ZERO_VECTOR:
                directions.append({index: response, (-index[0], -harmonic): conjugate(response)})
        print("rotating harmonic", harmonic, "directions retained", len(directions) - old_count, flush=True)
    if not directions:
        return modes, scale_squared
    assert all(homogeneous(vector, 1) == ZERO_VECTOR for direction in directions for vector in direction.values())
    if weighted_velocity:
        projectors = rotating_weighted_projectors(order, samples, frequency, scale_squared, hardy_weight=hardy_weight)
    else:
        for index in positive_residual_keys(set(modes).union(*(direction.keys() for direction in directions))):
            if index not in projectors:
                projectors[index] = rotating_projector(index, frequency, samples)
    initial = rotating_projection(force, projectors, samples)
    size = len(samples.points)
    background = {key: (complex_parts(samples.vector(vector), size),
                        complex_parts(samples.vector(curl(vector, key, frequency)), size))
                  for key, vector in modes.items()}
    raw_columns = [sampled_linearization(background, direction, samples, frequency, scale_squared, amplitude)
                   for direction in directions]
    columns = [rotating_projection(column, projectors, samples) for column in raw_columns]
    equality = None
    if match_enstrophy or balance_length:
        laplacian = sampled_minus_laplacian(modes, samples, frequency)
        defect = enstrophy_inner(laplacian, force, count=rotating_count)
        linear_defect = [enstrophy_inner(sampled_minus_laplacian(direction, samples, frequency), force, count=rotating_count)
                         + enstrophy_inner(laplacian, column, count=rotating_count)
                         for direction, column in zip(directions, raw_columns)]
        if match_enstrophy:
            equality = linear_defect, -enstrophy_fraction * defect
    weighted_score = None
    fit_columns = columns
    if balance_length:
        if weighted_velocity:
            def weighted_values(candidate, length):
                dual = rotating_weighted_projectors(order, samples, frequency, length, hardy_weight=hardy_weight)
                force_at_length = sampled_residual(candidate, samples, frequency, length, amplitude)
                values = rotating_projection(force_at_length, dual, samples)
                return [float(length / scale_squared)**0.25 * value for value in values]

            def weighted_score(candidate, length):
                values = weighted_values(candidate, length)
                return inner(values, values)

            shift = scale_squared / 10000
            low = weighted_values(modes, scale_squared - shift)
            high = weighted_values(modes, scale_squared + shift)
            derivative = [(b - a) / (2 * float(shift)) for a, b in zip(low, high)]
        else:
            projected_dilation = rotating_projection(dilation, projectors, samples)
            derivative = [d - 0.75 * v / float(scale_squared) for d, v in zip(projected_dilation, initial)]
        length_rates = [-change / slope for change in linear_defect]
        fit_columns = [[value + rate * d for value, d in zip(column, derivative)]
                       for column, rate in zip(columns, length_rates)]
        if core_fraction:
            equality = gaussian_core_constraint(modes, directions, samples, scale_squared, length_rates), 0.0
    active = [i for i, column in enumerate(fit_columns) if any(column)] if weighted_velocity else list(range(len(directions)))
    if not active:
        return modes, scale_squared
    constraint = ([equality[0][i] for i in active], equality[1]) if equality is not None else None
    fit = gram_fit([fit_columns[i] for i in active], initial, constraint)
    amounts = [F(0)] * len(directions)
    for i, value in zip(active, fit):
        amounts[i] = F(round(value * 10**10), 10**10)
    correction = {}
    for amount, direction in zip(amounts, directions):
        if amount:
            correction = add_modes(correction, direction, amount)
    if not correction:
        return modes, scale_squared

    def trial(factor):
        candidate = add_modes(modes, correction, factor)
        candidate_force = sampled_residual(candidate, samples, frequency, scale_squared, amplitude)
        values = rotating_projection(candidate_force, projectors, samples)
        return inner(values, values), candidate, values, candidate_force

    score, full, forward, forward_force = trial(F(1))
    linear = [inner(amounts, row) for row in zip(*columns)]
    quadratic = [f - a - b for f, a, b in zip(forward, initial, linear)]
    if balance_length:
        return select_balanced_step(modes, correction, frequency, samples, scale_squared, projectors, initial, linear,
                                    quadratic, laplacian, dilation, force, forward_force, raw_columns, amounts, core_fraction,
                                    weighted_score)
    residual = quadratic_norm_coefficients(initial, linear, quadratic)
    if match_enstrophy:
        laplacian_step = sampled_minus_laplacian(correction, samples, frequency)
        defect_poly = enstrophy_line(laplacian, laplacian_step, force, forward_force, raw_columns, amounts,
                                     count=rotating_count)
        selected = enstrophy_step_factor(defect_poly, residual, 1.0)
    else:
        selected = minimum_quartic(residual, 1.0)
    optimum = F(round(selected * 10**10), 10**10)
    starting_score = inner(initial, initial)
    options = [(starting_score, F(0), modes, force), (score, F(1), full, forward_force)]
    if optimum not in (0, 1):
        value, candidate, _, candidate_force = trial(optimum)
        options.append((value, optimum, candidate, candidate_force))
    if match_enstrophy:
        ranked = [(abs(enstrophy_inner(sampled_minus_laplacian(candidate, samples, frequency), candidate_force,
                                       count=rotating_count)), value, factor, candidate)
                  for value, factor, candidate, candidate_force in options if value <= starting_score * (1 + 1e-10)]
        candidate_defect, value, factor, candidate = min(ranked, key=lambda option: option[:2])
        print("initial and final absolute sampled enstrophy defects", abs(defect), candidate_defect, flush=True)
    else:
        value, factor, candidate, _ = min(options, key=lambda option: option[0])
    print("rotating fit factor", factor, "initial and final sampled momentum scores",
          sqrt(starting_score), sqrt(value), flush=True)
    return candidate, scale_squared


def report_rotating_fit(modes, order, frequency, samples, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE):
    assert all(m == order * n and divergence(vector, (m, n), frequency) == ZERO
               for (m, n), vector in modes.items())
    force = sampled_residual(modes, samples, frequency, scale_squared, amplitude)
    projectors = {index: rotating_projector(index, frequency, samples) for index in positive_residual_keys(modes)}
    residual = rotating_projection(force, projectors, samples)
    score = inner(residual, residual)
    laplacian = sampled_minus_laplacian(modes, samples, frequency)
    enstrophy = enstrophy_inner(laplacian, force, count=rotating_count)
    print("rotation speed", -frequency / order, "amplitude", amplitude, "squared length", scale_squared, "sampled momentum score", sqrt(score),
          "sampled enstrophy defect", enstrophy, flush=True)
    size = 6 * len(samples.points)
    sectors = [(inner(row, row), index) for i, index in enumerate(projectors)
               for row in [residual[i * size:(i + 1) * size]]]
    print("largest sampled momentum sectors", sorted(sectors, reverse=True)[:3], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, required=True)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--fit-steady", action="store_true")
    parser.add_argument("--extended-steady", action="store_true", help="add higher vertical powers and more radial windows")
    parser.add_argument("--fit-harmonic", action="append", type=int, default=[], metavar="N")
    parser.add_argument("--iterations", type=int, default=1)
    balance = parser.add_mutually_exclusive_group()
    balance.add_argument("--match-enstrophy", action="store_true")
    balance.add_argument("--balance-length", action="store_true", help="fit while retuning to the positive enstrophy length")
    parser.add_argument("--weighted-velocity", action="store_true",
                        help="fit the weighted free-inverse defect in the mean and the first two wave sectors")
    parser.add_argument("--hardy-weight", action="store_true", help="use the stronger Hardy-weighted velocity objective")
    parser.add_argument("--core-fraction", type=float, default=0.0,
                        help="preserve the linearized Gaussian core and retain at least this fraction of its sampled norm")
    parser.add_argument("--enstrophy-fraction", type=float, default=1.0,
                        help="target this fraction of the initial defect in the linearized enstrophy fit")
    parser.add_argument("--radial-points", type=int, default=32)
    parser.add_argument("--angular-points", type=int, default=12)
    parser.add_argument("--gauss", action="store_true", help="use Gauss–Legendre quadrature for the sampled fit")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, args.radial_points, args.angular_points, args.iterations,
           *args.fit_harmonic) <= 0 or not args.amplitude:
        parser.error("the frequency, length and quadrature counts must be positive, and amplitude nonzero")
    if (args.match_enstrophy or args.balance_length) and not (args.fit_steady or args.fit_harmonic):
        parser.error("enstrophy matching requires a steady or harmonic fit")
    if args.extended_steady and not args.fit_steady:
        parser.error("the extended steady basis requires --fit-steady")
    if not 0 < args.enstrophy_fraction <= 1 or (args.enstrophy_fraction != 1 and not args.match_enstrophy):
        parser.error("the enstrophy fraction must be in (0, 1] and requires --match-enstrophy when changed")
    if not 0 <= args.core_fraction <= 1 or (args.core_fraction and not args.balance_length):
        parser.error("a positive core fraction requires --balance-length and must be at most one")
    if args.weighted_velocity and not args.balance_length:
        parser.error("the weighted velocity fit requires --balance-length")
    if args.hardy_weight and not args.weighted_velocity:
        parser.error("the Hardy weight requires --weighted-velocity")
    samples = MeridionalQuadrature(args.radial_points, args.angular_points, gauss=args.gauss)
    try:
        order, scale, branch = rotating_modes(read_checkpoint(args.checkpoint), samples, args.scale_squared)
    except ValueError as error:
        parser.error(str(error))
    print("co-rotating branch Gaussian normalization factor", scale, flush=True)
    length = args.scale_squared
    if args.fit_steady or args.fit_harmonic:
        try:
            for iteration in range(1, args.iterations + 1):
                candidate, length = fit_rotating_step(branch, order, args.frequency, samples, fit_steady=args.fit_steady,
                                                      harmonics=set(args.fit_harmonic), match_enstrophy=args.match_enstrophy,
                                                      enstrophy_fraction=args.enstrophy_fraction, scale_squared=length,
                                                      balance_length=args.balance_length, core_fraction=args.core_fraction,
                                                      extended_steady=args.extended_steady, weighted_velocity=args.weighted_velocity,
                                                      hardy_weight=args.hardy_weight, amplitude=args.amplitude)
                if args.output is not None:
                    write_checkpoint(args.output, candidate)
                print("rotating fit iteration", iteration, "squared length", length, flush=True)
                if candidate == branch:
                    break
                branch = candidate
        except ValueError as error:
            parser.error(str(error))
    elif args.output is not None:
        write_checkpoint(args.output, branch)
    report_rotating_fit(branch, order, args.frequency, samples, length, args.amplitude)
