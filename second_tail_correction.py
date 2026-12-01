from fractions import Fraction as F
from math import comb, sqrt

from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (
    ZERO, ZERO_VECTOR, add_vectors, curl, cross, derivative, divergence, norm_squared,
    over_r, profile_fields, real_scale, residual_modes, residual_terms, shift, times_i,
)
from fundamental_wave_fit import MeridionalQuadrature, profile_with_wave, wave_projection
from pulsating_swirl_probe import scaled
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, add, times
from vertical_wave_probe import PI, apply, combination


def homogeneous(vector, degree):
    return tuple(apply(lambda p: {key: value for key, value in p.items()
                                  if 2 * key[0] - key[1] - key[2] == degree}, part)
                 for part in vector)


def second_coefficient(vector, index, frequency=FREQUENCY):
    next_order = []
    for part in homogeneous(vector, 1):
        weighted = apply(lambda p: {(b + 1, k, j): -b * value for (b, k, j), value in p.items()}, part)
        phase = times_i(-index[1] * frequency, apply(lambda p: shift(p, exponent=1), part))
        next_order.append(combination(weighted, phase))
    return add_vectors(homogeneous(vector, 3), tuple(next_order))


def angular_polynomial(polynomial, radial_power):
    # On the unit sphere use r^2=1-z^2, then remove the required power of r.
    if not polynomial:
        return {}
    common = min(radial_power, min(k for _, k, _ in polynomial))
    result = {}
    for (_, k, j), value in polynomial.items():
        assert (k - common) % 2 == 0
        exponent = (k - common) // 2
        for l in range(exponent + 1):
            power = j + 2 * l
            result[power] = result.get(power, 0) + (-1)**l * comb(exponent, l) * value
    assert (radial_power - common) % 2 == 0
    for _ in range((radial_power - common) // 2):
        quotient = {}
        for j in range(max(result, default=0), 1, -1):
            coefficient = -result.get(j, 0)
            if coefficient:
                quotient[j - 2] = coefficient
                result[j - 2] = result.get(j - 2, 0) - coefficient
        assert result.get(0, 0) == result.get(1, 0) == 0
        result = quotient
    return {j: value for j, value in result.items() if value}


def sphere_term(polynomial, radial_power, degree):
    return {(F(degree + radial_power + j, 2), radial_power, j): value
            for j, value in polynomial.items() if value}


def canonical_scalar(pair, radial_power, degree):
    return apply(lambda p: sphere_term(angular_polynomial(p, radial_power), radial_power, degree), pair)


def canonical_vector(vector, m, degree):
    radial, angular, vertical = vector
    plus = canonical_scalar(combination(radial, times_i(1, angular)), abs(m + 1), degree)
    minus = canonical_scalar(combination(radial, times_i(-1, angular)), abs(m - 1), degree)
    return (
        scaled(F(1, 2), combination(plus, minus)),
        times_i(F(-1, 2), combination(plus, scaled(-1, minus))),
        canonical_scalar(vertical, abs(m), degree),
    )


def pressure_for_divergence(source, index, frequency=FREQUENCY):
    m, n = index
    m = abs(m)
    real, imaginary = apply(lambda p: angular_polynomial(p, m), source)
    pressure_real, pressure_imaginary = {}, {}
    log_frequency = 2 * n * frequency
    for j in range(max(real.keys() | imaginary.keys(), default=-1), -1, -1):
        a = 2 - log_frequency**2 - (m + j) * (m + j + 1)
        b = 3 * log_frequency
        x, y = real.get(j, 0), imaginary.get(j, 0)
        denominator = a**2 + b**2
        if not denominator:
            # The only resonance in these sectors is the odd axisymmetric l=1 term.
            assert m == 0 and n == 0 and j == 1 and x == y == 0
            continue
        pressure_real[j] = (a * x + b * y) / denominator
        pressure_imaginary[j] = (a * y - b * x) / denominator
        if j >= 2:
            real[j - 2] = real.get(j - 2, 0) - j * (j - 1) * pressure_real[j]
            imaginary[j - 2] = imaginary.get(j - 2, 0) - j * (j - 1) * pressure_imaginary[j]
    return tuple(sphere_term(p, m, 2) for p in (pressure_real, pressure_imaginary))


def required_second_coefficient(modes, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE):
    # The ordinary differentiation rules apply to rho^(-2b-2in*omega) as well.
    leading = {index: homogeneous(vector, 1) for index, vector in modes.items()}
    leading = {index: vector for index, vector in leading.items() if vector != ZERO_VECTOR}
    curls = {index: curl(vector, index, frequency) for index, vector in leading.items()}
    source = {index: curl(vorticity, index, frequency) for index, vorticity in curls.items()}
    for (m, n), vorticity in curls.items():
        for (k, l), velocity in leading.items():
            index = m + k, n + l
            source[index] = add_vectors(source.get(index, ZERO_VECTOR),
                                        real_scale(amplitude, cross(vorticity, velocity)))
    target = {}
    for (m, n), vector in source.items():
        index = m, n
        pressure = pressure_for_divergence(divergence(vector, index, frequency), index, frequency)
        gradient = (derivative(pressure, n, "radial", frequency), times_i(m, over_r(pressure)),
                    derivative(pressure, n, "vertical", frequency))
        assert curl(gradient, index, frequency) == ZERO_VECTOR
        solenoidal = real_scale(1 / scale_squared, add_vectors(vector, real_scale(-1, gradient)))
        assert canonical_scalar(divergence(solenoidal, index, frequency), abs(m), 4) == ZERO
        target[index] = canonical_vector(solenoidal, m, 3)
    return target


def regularized_correction(difference, index, cutoff_power, frequency=FREQUENCY, *, degree=3):
    radial, angular, vertical = difference
    cross_with_x = (
        scaled(-1, apply(lambda p: shift(p, z_power=1), angular)),
        combination(apply(lambda p: shift(p, z_power=1), radial),
                    scaled(-1, apply(lambda p: shift(p, r_power=1), vertical))),
        apply(lambda p: shift(p, r_power=1), angular),
    )
    log_frequency = 2 * index[1] * frequency
    real_part = F(degree - 2)
    denominator = real_part**2 + log_frequency**2
    assert denominator
    potential = add_vectors(real_scale(real_part / denominator, cross_with_x),
                            tuple(times_i(-log_frequency / denominator, part) for part in cross_with_x))
    potential = canonical_vector(potential, index[0], degree - 1)

    def cutoff(polynomial):
        return add(*(times((-1)**j * comb(cutoff_power, j), shift(polynomial, exponent=j))
                     for j in range(cutoff_power + 1)))

    correction = curl(tuple(apply(cutoff, part) for part in potential), index, frequency)
    assert divergence(correction, index, frequency) == ZERO
    assert canonical_vector(homogeneous(correction, degree), index[0], degree) == difference
    return correction


def correct_profile(modes, cutoff_power, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE):
    target = required_second_coefficient(modes, frequency, scale_squared, amplitude)
    repaired = dict(modes)
    discrepancies = []
    for index in sorted(modes.keys() | target.keys()):
        actual = second_coefficient(modes.get(index, ZERO_VECTOR), index, frequency)
        difference = canonical_vector(add_vectors(target.get(index, ZERO_VECTOR), real_scale(-1, actual)), index[0], 3)
        if difference != ZERO_VECTOR:
            assert canonical_vector(curl(difference, index, frequency), index[0], 4) != ZERO_VECTOR
            discrepancies.append(index)
            repaired[index] = add_vectors(modes.get(index, ZERO_VECTOR),
                                          regularized_correction(difference, index, cutoff_power, frequency))
        assert (canonical_vector(second_coefficient(repaired.get(index, ZERO_VECTOR), index, frequency), index[0], 3)
                == target.get(index, ZERO_VECTOR))
    print("Fourier pairs with a pressure-independent second-tail defect", discrepancies, flush=True)
    return repaired


def tail_refit():
    number = 19
    amplitude = F(round(sqrt(0.04974257) * 10**12), 10**12)
    modes = profile_fields(amplitude, number)
    index = number, 1
    samples = MeridionalQuadrature()
    wave, _ = wave_projection(number, "compatible", samples, modes[0, 0], modes[0, 2],
                              samples.vector(curl(modes[index], index)))
    return profile_with_wave(modes, wave, number)


if __name__ == "__main__":
    repaired = correct_profile(tail_refit(), cutoff_power=8)
    assert len(repaired) >= 7
    energy = interval(0)
    dissipation = interval(0)
    for index, vector in repaired.items():
        energy += norm_squared(vector, subtract_tail=True)
        dissipation += norm_squared(curl(vector, index))
    print("total renormalized energy and energy defect", float(energy.low), float(energy.high),
          float((SCALE_SQUARED * energy - 4 * dissipation).high), flush=True)
    residuals = residual_modes(residual_terms(repaired))
    for index, vector in residuals.items():
        order_four = homogeneous(curl(vector, index), 4)
        assert canonical_vector(order_four, index[0], 4) == ZERO_VECTOR
    norm_bound = sum((norm_squared(vector) for vector in residuals.values()), start=interval(0))
    scale_squared = AMPLITUDE**2 * PI.high**2 / (SCALE_SQUARED * F("7.2801"))
    print("full raw residual upper bound after second-tail correction", sqrt(float(scale_squared * norm_bound.high)),
          flush=True)
