import argparse
from fractions import Fraction as F
from math import gcd, isqrt, pi, sqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from core_profile_fit import (MeridionalProjection, conjugate_multiplicity, multiplicity, pressure_gradients,
                              radial_envelope, sampled_residual)
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (
    ZERO, ZERO_VECTOR, add_vectors, conjugate, curl, divergence, norm_squared,
    real_scale, reflected, residual_coefficient, shift, similarity_drift, spatial_inner,
)
from fundamental_wave_fit import MeridionalQuadrature, gram_matrix, inner
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, solve
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI


def free_action(vector, index, drift_sign, frequency=FREQUENCY, scale_squared=SCALE_SQUARED):
    assert divergence(vector, index, frequency) == ZERO
    drift = real_scale(drift_sign * scale_squared, tuple(similarity_drift(part, index[1], frequency) for part in vector))
    action = add_vectors(drift, curl(curl(vector, index, frequency), index, frequency))
    assert divergence(action, index, frequency) == ZERO
    return action


def test_basis(index, radial_scales=((1, 0), (3, 5), (5, 16)), *, frequency=FREQUENCY, unrestricted_mean=False):
    m, n = index
    vertical_powers = (0, 1, 2, 3) if unrestricted_mean and index == (0, 0) else ((1, 3) if m == 0 else (0, 1))
    for axial in (True, False):
        radial_power = m if axial else m + 1
        for j in vertical_powers:
            for degree, window in radial_scales:
                exponent = F(radial_power + j + degree, 2)
                envelope = radial_envelope(exponent, radial_power, j, window)
                envelopes = ((envelope, {}), ({}, envelope)) if n else ((envelope, {}),)
                for pair in envelopes:
                    potential = (ZERO, ZERO, pair) if axial else (ZERO, pair, ZERO)
                    yield curl(potential, index, frequency)


def fit_coefficients(actions, pairings):
    scales = [sqrt(inner(column, column)) for column in actions]
    active = [i for i, scale in enumerate(scales) if scale > 0]
    coefficients = [0.0] * len(actions)
    if not active:
        return coefficients
    columns = [[value / scales[i] for value in actions[i]] for i in active]
    matrix = gram_matrix(columns)
    for j in range(len(columns)):
        matrix[j][j] += 1e-8
    rhs = [pairings[i] / scales[i] for i in active]
    for i, value in zip(active, solve(matrix, rhs)):
        coefficients[i] = value / scales[i]
    return coefficients


def fitted_combination(basis, actions, pairings):
    fit = fit_coefficients(actions, pairings)
    size = max(map(abs, fit), default=0.0)
    if not size:
        return ZERO_VECTOR
    unit = 10**12
    magnitude = F(str(size))
    coefficients = [magnitude * F(round(value / size * unit), unit) for value in fit]
    return add_vectors(ZERO_VECTOR, *(real_scale(value, field) for value, field in zip(coefficients, basis) if value))


def sampled_dual_squared(force_samples, actions, tests):
    pairings = [inner(force_samples, test) for test in tests]
    return max(0.0, inner(pairings, fit_coefficients(actions, pairings)))


def dual_basis(index, frequency, weighted_velocity, unrestricted_mean=False, expanded_tests=False):
    scales = ((3, 0), (4, 4), (5, 10), (7, 17)) if weighted_velocity else ((1, 0), (3, 5), (5, 16))
    if expanded_tests:
        scales += ((3, 1), (4, 7), (5, 13), (7, 23), (9, 33))
    return list(test_basis(index, scales, frequency=frequency, unrestricted_mean=unrestricted_mean))


def dual_action(test, index, frequency, scale_squared, weighted_velocity, hardy_weight=False):
    action = free_action(test, index, -1, frequency, scale_squared)
    if not weighted_velocity:
        return action
    action = curl(action, index, frequency)
    return action if hardy_weight else inverse_weight(action, scale_squared)


def inverse_weight(vector, scale_squared):
    radial = tuple(tuple(shift(part, r_power=2) for part in pair) for pair in vector)
    axial = tuple(tuple(shift(part, z_power=2) for part in pair) for pair in vector)
    return add_vectors(vector, real_scale(scale_squared, radial), real_scale(scale_squared, axial))


def hardy_sample_weights(samples, scale_squared):
    return [sqrt(1 + float(scale_squared) * (1 / t - 1)) for t, *_ in samples.points] * 6


def sample_with_weights(samples, vector, weights):
    values = samples.vector(vector)
    return values if weights is None else [value * weight for value, weight in zip(values, weights)]


def hardy_denominator_squared(vector, scale_squared):
    radial = tuple(tuple(shift(part, r_power=1) for part in pair) for pair in vector)
    axial = tuple(tuple(shift(part, z_power=1) for part in pair) for pair in vector)
    return norm_squared(vector) + scale_squared * (norm_squared(radial) + norm_squared(axial))


def dual_pressure_projection(index, samples, frequency, scale_squared, unrestricted_mean=False, *, hardy_weights=None):
    both_parities = unrestricted_mean and index == (0, 0)
    gradients = list(pressure_gradients(index, offsets=(1, 2, 4, 6), frequency=frequency,
                                        parities=(0, 1, 2, 3) if both_parities else None,
                                        unrestricted_mean=both_parities))
    assert all(curl(gradient, index, frequency) == ZERO_VECTOR for gradient in gradients)
    if hardy_weights is not None:
        return MeridionalProjection(gradients, samples, sample_weights=hardy_weights)
    return MeridionalProjection((inverse_weight(gradient, scale_squared) for gradient in gradients), samples)


class SampledWeightedVelocityDual:
    def __init__(self, index, samples, frequency, scale_squared, dual_pressure=False, unrestricted_mean=False,
                 *, hardy_weight=False):
        self.size = 6 * len(samples.points)
        orthonormal = []
        weights = hardy_sample_weights(samples, scale_squared) if hardy_weight else None
        pressure = None
        if dual_pressure:
            pressure = dual_pressure_projection(index, samples, frequency, scale_squared, unrestricted_mean,
                                                hardy_weights=weights)
        for test in dual_basis(index, frequency, True, unrestricted_mean):
            action = sample_with_weights(samples, dual_action(test, index, frequency, scale_squared, True, hardy_weight), weights)
            if pressure is not None:
                action = pressure.complement(action)
            values = samples.vector(curl(test, index, frequency))
            norm = sqrt(inner(action, action))
            if not norm:
                continue
            action = [value / norm for value in action]
            values = [value / norm for value in values]
            for _ in range(2):
                for old_action, old_values in orthonormal:
                    overlap = inner(action, old_action)
                    action = [a - overlap * b for a, b in zip(action, old_action)]
                    values = [a - overlap * b for a, b in zip(values, old_values)]
            norm = sqrt(inner(action, action))
            if norm > 1e-7:
                orthonormal.append(([value / norm for value in action], [value / norm for value in values]))
        self.tests = [values for _, values in orthonormal]

    def complement(self, force):
        return [inner(force, test) for test in self.tests] + [0.0] * (self.size - len(self.tests))


def report_sampled_dual(modes, indices, frequency, scale_squared, amplitude, weighted_velocity=False, dual_pressure=False,
                        *, rotating_branch=False, gauss=False, hardy_weight=False, expanded_tests=False):
    samples = MeridionalQuadrature(40, 16, gauss=gauss)
    count = conjugate_multiplicity if rotating_branch else multiplicity
    force = sampled_residual(modes, samples, frequency, scale_squared, amplitude)
    normalization = 0.0
    hardy_weights = hardy_sample_weights(samples, scale_squared) if hardy_weight else None
    if weighted_velocity:
        weights = ([1 / weight for weight in hardy_weights] if hardy_weight
                   else [1 / (1 + float(scale_squared) * (1 / t - 1)) for t, *_ in samples.points] * 6)
    for index, vector in modes.items():
        if min(index) < 0:
            continue
        if weighted_velocity:
            values = [value * weight for value, weight in zip(samples.vector(vector), weights)]
        else:
            values = samples.vector(curl(vector, index, frequency))
        normalization += count(index) * inner(values, values)
    if not normalization:
        print("zero sampled velocity normalization", flush=True)
        return
    sectors = {}
    for index in sorted(indices):
        if index not in force:
            continue
        basis = dual_basis(index, frequency, weighted_velocity, rotating_branch, expanded_tests)
        actions = [sample_with_weights(samples, dual_action(test, index, frequency, scale_squared,
                                                           weighted_velocity, hardy_weight), hardy_weights)
                   for test in basis]
        if dual_pressure:
            pressure = dual_pressure_projection(index, samples, frequency, scale_squared, rotating_branch,
                                                hardy_weights=hardy_weights)
            actions = [pressure.complement(action) for action in actions]
        tests = [samples.vector(curl(test, index, frequency)) for test in basis]
        sectors[index] = count(index) * sampled_dual_squared(force[index], actions, tests) / normalization
    label = "Hardy-weighted velocity" if hardy_weight else ("weighted velocity" if weighted_velocity else "gradient")
    relative = sqrt(sum(sectors.values()))
    length = sqrt(float(scale_squared))
    length_factor = length if weighted_velocity else 1 / length
    physical = abs(float(amplitude)) * pi * sqrt(2 * length_factor * normalization / len(samples.points))
    print("relative sampled dual estimate", relative, "physical sampled dual estimate", physical * relative,
          "relative sector squares", sectors, "norm", label, flush=True)


def certified_lower_squared(force, index, samples, frequency=FREQUENCY, scale_squared=SCALE_SQUARED,
                            amplitude=AMPLITUDE, *, weighted_velocity=False, dual_pressure=False, rotating_branch=False,
                            hardy_weight=False, expanded_tests=False):
    basis = dual_basis(index, frequency, weighted_velocity, rotating_branch, expanded_tests)
    hardy_weights = hardy_sample_weights(samples, scale_squared) if hardy_weight else None
    force_samples = samples.vector(force)
    actions = [sample_with_weights(samples, dual_action(test, index, frequency, scale_squared,
                                                       weighted_velocity, hardy_weight), hardy_weights)
               for test in basis]
    if dual_pressure:
        pressure = dual_pressure_projection(index, samples, frequency, scale_squared, rotating_branch,
                                            hardy_weights=hardy_weights)
        actions = [pressure.complement(action) for action in actions]
    pairings = [inner(force_samples, samples.vector(curl(test, index, frequency))) for test in basis]
    test = fitted_combination(basis, actions, pairings)
    if test == ZERO_VECTOR:
        return F(0)
    pairing = spatial_inner(force, curl(test, index, frequency))
    denominator = dual_action(test, index, frequency, scale_squared, weighted_velocity, hardy_weight)
    if dual_pressure:
        correction = pressure.rational_projection(sample_with_weights(samples, denominator, hardy_weights))
        denominator = add_vectors(denominator, real_scale(-1, correction))
    denom = hardy_denominator_squared(denominator, scale_squared) if hardy_weight else norm_squared(denominator)
    assert denom.low > 0
    if weighted_velocity:
        length_factor = F("7.2801") if scale_squared == SCALE_SQUARED else 1 / sqrt_upper(1 / scale_squared)
    else:
        length_upper = F("7.2802") if scale_squared == SCALE_SQUARED else sqrt_upper(scale_squared)
        length_factor = 1 / length_upper
    count = conjugate_multiplicity(index) if rotating_branch else multiplicity(index)
    scale = amplitude**2 * PI.low**2 * count * length_factor
    distance = max(F(0), pairing.low, -pairing.high)
    return scale * distance**2 / denom.high


def certified_response(force, index, samples, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE, *,
                       rotating_branch=False):
    basis = list(test_basis(index, ((0, 0), (2, 5), (4, 16)), frequency=frequency, unrestricted_mean=rotating_branch))
    force_samples = samples.vector(force)
    actions = [samples.vector(free_action(test, index, 1, frequency, scale_squared)) for test in basis]
    pairings = [inner(force_samples, action) for action in actions]
    response = fitted_combination(basis, actions, pairings)
    applied = free_action(response, index, 1, frequency, scale_squared)
    difference = 2 * spatial_inner(force, applied) - norm_squared(applied)
    response_norm = norm_squared(curl(response, index, frequency))
    if scale_squared == SCALE_SQUARED:
        length_lower, length_upper = F("7.2801"), F("7.2802")
    else:
        length_lower, length_upper = 1 / sqrt_upper(1 / scale_squared), sqrt_upper(scale_squared)
    assert 0 < length_lower**2 <= scale_squared <= length_upper**2
    count = conjugate_multiplicity(index) if rotating_branch else multiplicity(index)
    scale_low = amplitude**2 * PI.low**2 * count / length_upper
    scale_high = amplitude**2 * PI.high**2 * count / length_lower
    if difference.low <= 0:
        return F(0), F(0)
    return scale_high * response_norm.high, scale_low * difference.low / scale_squared


def display_lower(squared, weighted_velocity):
    if not weighted_velocity:
        return isqrt(squared.numerator // squared.denominator)
    precision = 10**6
    scaled = squared * precision**2
    whole, fraction = divmod(isqrt(scaled.numerator // scaled.denominator), precision)
    return f"{whole}.{fraction:06d}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--mode", nargs=2, type=int, action="append", metavar=("M", "N"))
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--sampled", action="store_true")
    parser.add_argument("--gauss", action="store_true", help="select tests with Gauss–Legendre quadrature")
    parser.add_argument("--rotating-branch", action="store_true", help="use conjugate harmonics and both mean parities")
    parser.add_argument("--weighted-velocity", action="store_true",
                        help="use the velocity norm with multiplier (1 + |y|^2)^-1")
    parser.add_argument("--hardy-weight", action="store_true",
                        help="use the multiplier (1 + |y|^2)^-1/2 in the weighted velocity norm")
    parser.add_argument("--expanded-tests", action="store_true",
                        help="include additional radial windows in the dual test basis")
    parser.add_argument("--dual-pressure", action="store_true",
                        help="fit a gradient in the weighted adjoint denominator")
    parser.add_argument("--projected-upper", type=F,
                        help="certified upper bound on the full physical projected momentum residual")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared) <= 0 or not args.amplitude:
        parser.error("frequency and squared length must be positive and amplitude must be nonzero")
    modes = read_checkpoint(args.checkpoint)
    order = gcd(*(m for m, _ in modes)) if args.rotating_branch else None
    if args.rotating_branch and not order:
        parser.error("the rotating branch requires nonaxisymmetric harmonics")
    for (m, n), vector in modes.items():
        if args.rotating_branch:
            assert m == order * n
        else:
            assert reflected(vector) == modes[-m, n]
        assert conjugate(vector) == modes[-m, -n]
    default_index = (0, 0) if args.rotating_branch else (19, 1)
    indices = {tuple(mode) for mode in args.mode} if args.mode else {default_index}
    if any(min(index) < 0 for index in indices):
        parser.error("select nonnegative Fourier pairs")
    if args.rotating_branch and any(m != order * n for m, n in indices):
        parser.error("a selected mode is outside the rotating Fourier branch")
    if args.projected_upper is not None and args.projected_upper <= 0:
        parser.error("the certified upper bound must be positive")
    if args.weighted_velocity and args.projected_upper is not None:
        parser.error("the projected upper bound is for the gradient-norm check")
    if args.dual_pressure and not args.weighted_velocity:
        parser.error("the dual pressure option requires --weighted-velocity")
    if args.hardy_weight and not args.weighted_velocity:
        parser.error("the Hardy weight requires --weighted-velocity")
    if args.sampled:
        if args.projected_upper is not None:
            parser.error("the projected upper bound is for the exact check")
        report_sampled_dual(modes, indices, args.frequency, args.scale_squared, args.amplitude,
                            args.weighted_velocity, args.dual_pressure, rotating_branch=args.rotating_branch, gauss=args.gauss,
                            hardy_weight=args.hardy_weight, expanded_tests=args.expanded_tests)
        raise SystemExit(0)
    lower, response_squared, improvement = F(0), F(0), F(0)
    samples = MeridionalQuadrature(48, 20, gauss=args.gauss)
    norm = "Hardy-weighted velocity" if args.hardy_weight else ("weighted velocity" if args.weighted_velocity else "gradient")
    for index in sorted(indices):
        force = residual_coefficient(modes, index, args.frequency, scale_squared=args.scale_squared,
                                     amplitude=args.amplitude)
        print(index, "exact selected residual assembled", flush=True)
        squared = certified_lower_squared(force, index, samples, args.frequency, args.scale_squared, args.amplitude,
                                           weighted_velocity=args.weighted_velocity, dual_pressure=args.dual_pressure,
                                           rotating_branch=args.rotating_branch, hardy_weight=args.hardy_weight,
                                           expanded_tests=args.expanded_tests)
        lower += squared
        print(index, "certified free-inverse residual lower bound", display_lower(squared, args.weighted_velocity), norm,
              flush=True)
        if args.projected_upper is not None:
            trial_squared, decrease = certified_response(force, index, samples, args.frequency, args.scale_squared,
                                                         args.amplitude, rotating_branch=args.rotating_branch)
            response_squared += trial_squared
            improvement += decrease
    print("full free-inverse residual lower bound", display_lower(lower, args.weighted_velocity), norm, flush=True)
    if args.projected_upper is not None:
        remainder_squared = args.projected_upper**2 - improvement
        assert remainder_squared >= 0
        response_upper = 1 + isqrt(response_squared.numerator // response_squared.denominator)
        decrease_lower = improvement.numerator // improvement.denominator
        upper = min(args.projected_upper,
                    response_upper + 1 + isqrt(remainder_squared.numerator // remainder_squared.denominator))
        print("response norm upper bound and squared residual decrease lower bound", response_upper, decrease_lower,
              flush=True)
        print("conditional upper bound from the approximate free response", upper, flush=True)
