from fractions import Fraction as F
from math import sqrt

from counterrotating_mean_probe import FREQUENCY, Z2, phase_dq, phase_dz, toroidal_feedback, untilted_similarity_powers
from joint_seed_fit import candidate_fit, fields
from swirl_galerkin import AMPLITUDE, Q, SCALE_SQUARED, add, angular_residual, curl_potential, midpoint, mul, solve, term, times
from vertical_wave_probe import R2, Z, apply, combination, integral, lift, pair_inner


HARMONIC_FREQUENCY = 2 * FREQUENCY


def weighted(weight, pair):
    return apply(lambda polynomial: mul(weight, polynomial), pair)


def scaled(coefficient, pair):
    return apply(lambda polynomial: times(coefficient, polynomial), pair)


def multiply_complex(a, b, pair):
    real, imaginary = pair
    return add(times(a, real), times(-b, imaginary)), add(times(b, real), times(a, imaginary))


def explicit_z_dilation(polynomial):
    return {(b, j): j * value for (b, j), value in polynomial.items() if j}


def divide_by_z(polynomial):
    assert all(j > 0 for _, j in polynomial)
    return {(b, j - 1): value for (b, j), value in polynomial.items()}


def toroidal_operator(swirl, degree, profiles):
    # Unknown r^degree z times the complex envelope; residual divided by r^(degree-2) z.
    p, u = profiles
    radial_derivative = phase_dq(swirl, HARMONIC_FREQUENCY)
    vertical_derivative = phase_dz(swirl, HARMONIC_FREQUENCY)
    drift = combination(
        multiply_complex(F(degree + 2, 2), HARMONIC_FREQUENCY, swirl),
        weighted(Q, radial_derivative),
        scaled(F(1, 2), apply(explicit_z_dilation, swirl)),
    )
    diffusion_with_radial_factor = combination(
        scaled(4 * (degree + 1), radial_derivative),
        scaled(4, weighted(R2, phase_dq(radial_derivative, HARMONIC_FREQUENCY))),
        phase_dz(vertical_derivative, HARMONIC_FREQUENCY),
        scaled(2, apply(divide_by_z, vertical_derivative)),
    )
    convection = combination(
        weighted(p, combination(scaled(degree + 1, swirl), scaled(2, weighted(R2, radial_derivative)))),
        weighted(u, combination(swirl, weighted(Z, vertical_derivative))),
    )
    return combination(
        weighted(R2, combination(scaled(SCALE_SQUARED, drift),
                                 scaled(-1, diffusion_with_radial_factor),
                                 scaled(AMPLITUDE, convection))),
        scaled(1 - degree**2, swirl),
    )


def residual_inner(left, right, number):
    real = integral(mul(Z2, pair_inner(left, right)), number)
    imaginary_product = add(mul(left[0], right[1]), times(-1, mul(left[1], right[0])))
    imaginary = integral(mul(Z2, imaginary_product), number)
    return complex(midpoint(real), midpoint(imaginary))


def fit_swirl(basis, target, degree, profiles):
    actions = [toroidal_operator((component, {}), degree, profiles) for component in basis]
    number = degree - 1
    gram = [[residual_inner(left, right, number) for right in actions] for left in actions]
    scales = [sqrt(row[i].real) for i, row in enumerate(gram)]
    scaled_gram = [[value / (scales[i] * scales[j]) for j, value in enumerate(row)] for i, row in enumerate(gram)]
    rhs = [-residual_inner(action, target, number) / scale for action, scale in zip(actions, scales)]
    coefficients = [value / scale for value, scale in zip(solve(scaled_gram, rhs), scales)]
    denominator = 10**9
    rational = [(F(round(c.real * denominator), denominator), F(round(c.imag * denominator), denominator))
                for c in coefficients]
    return combination(*(multiply_complex(a, b, (component, {}))
                         for (a, b), component in zip(rational, basis)))


def fourth_harmonic_bounds(swirl, degree):
    real, imaginary = swirl
    radial_force = weighted(Z2, scaled(-AMPLITUDE, (
        add(mul(real, real), times(-1, mul(imaginary, imaginary))),
        times(2, mul(real, imaginary)),
    )))
    number = 2 * degree
    force_frequency = 2 * HARMONIC_FREQUENCY
    curl = phase_dz(radial_force, force_frequency)
    curlcurl_radial = phase_dz(curl, force_frequency)
    curlcurl_axial = combination(scaled(number, curl), scaled(2, weighted(R2, phase_dq(curl, force_frequency))))
    unchecked = integral(pair_inner(radial_force, radial_force), number)
    numerator = integral(pair_inner(curl, curl), number)
    test_norm = (integral(pair_inner(curlcurl_radial, curlcurl_radial), number)
                 + integral(pair_inner(curlcurl_axial, curlcurl_axial), number - 1))
    assert numerator.low > 0 and test_norm.low > 0
    return numerator * numerator / test_norm, unchecked


if __name__ == "__main__":
    azimuthal_number = 19
    degree = 2 * azimuthal_number - 1
    potential, steady_swirl = map(untilted_similarity_powers, fields(candidate_fit(6)))
    profiles = tuple(map(lift, curl_potential(potential)))
    steady_feedback, harmonic = toroidal_feedback(10, azimuthal_number)
    gain = -AMPLITUDE * F(4974257, 100000000)
    target = scaled(gain, weighted(R2, harmonic))
    target_squared = integral(mul(Z2, pair_inner(target, target)), degree - 1)
    assert target_squared.low > 0
    harmonic_power = F(43, 2)
    basis = [term(harmonic_power + extra + j, j=2 * j) for j in range(3) for extra in range(4)]
    swirl = fit_swirl(basis, target, degree, profiles)
    residual = combination(target, toroidal_operator(swirl, degree, profiles))
    harmonic_squared = integral(mul(Z2, pair_inner(residual, residual)), degree - 1)
    remaining = harmonic_squared / target_squared
    assert F("0.11070")**2 < remaining.low <= remaining.high < F("0.11071")**2
    print("relative toroidal second harmonic residual", sqrt(float(remaining.low)), sqrt(float(remaining.high)), flush=True)
    print("normalized raw toroidal source squared", float(target_squared.low), float(target_squared.high), flush=True)

    angular = lift(angular_residual(steady_swirl, potential, dilation=F(1, 2)))
    baseline = integral(mul(Z2, mul(angular, angular)), 2)
    cross = integral(mul(Z2, mul(angular, steady_feedback)), azimuthal_number + 1)
    feedback_squared = integral(mul(Z2, mul(steady_feedback, steady_feedback)), 2 * azimuthal_number)
    total = (baseline + 2 * gain * cross + gain**2 * feedback_squared + 2 * harmonic_squared) / baseline
    assert F("0.9507")**2 < total.low <= total.high < F("0.9510")**2
    print("relative total axisymmetric toroidal residual", sqrt(float(total.low)), sqrt(float(total.high)), flush=True)

    lower, upper = fourth_harmonic_bounds(swirl, degree)
    assert lower.low > F("1.328e-11") and upper.high < F("3.629e-10")
    print("normalized fourth harmonic squared projected force bounds", float(lower.low), float(upper.high), flush=True)
