from fractions import Fraction as F
from math import sqrt

from corrected_axisymmetric_seed import interval
from joint_seed_fit import candidate_fit, fields
from swirl_galerkin import AMPLITUDE, SHIFT, add, angular_residual, dq, midpoint, mul, term, times
from vertical_wave_probe import R2, Z, apply, combination, cylindrical_derivative, dz, integral, lift, pair_inner


FREQUENCY = F(35, 2)
T = term(1)
Z2 = term(j=2)


def untilted_similarity_powers(polynomial):
    # Change the mean tail from degree -(1-g)/g to -1, keeping its fitted coefficients.
    return {(b - SHIFT, j): value for (b, j), value in polynomial.items()}


def phase_dq(pair, frequency=FREQUENCY):
    real, imaginary = pair
    return (add(dq(real), times(frequency, mul(T, imaginary))),
            add(dq(imaginary), times(-frequency, mul(T, real))))


def phase_dz(pair, frequency=FREQUENCY):
    real, imaginary = pair
    weight = times(2 * frequency, mul(Z, T))
    return (add(dz(real), mul(weight, imaginary)),
            add(dz(imaginary), times(-1, mul(weight, real))))


def wave_gradient_squared(power, parity, number):
    envelope = add(term(power), times(parity, term(power + F(1, 2), j=1)))
    radial = {}, times(number, envelope)
    azimuthal = (times(-1, cylindrical_derivative(envelope, number)),
                 times(2 * FREQUENCY, mul(R2, mul(T, envelope))))
    curl_r = apply(lambda p: times(-1, p), phase_dz(azimuthal))
    curl_phi = phase_dz(radial)
    # The last term is minus i*m times the radial component.
    curl_z = combination(apply(lambda p: times(number, p), azimuthal),
                         apply(lambda p: times(2, mul(R2, p)), phase_dq(azimuthal)),
                         (times(number, radial[1]), times(-number, radial[0])))
    return (integral(add(pair_inner(curl_r, curl_r), pair_inner(curl_phi, curl_phi)), number)
            + integral(pair_inner(curl_z, curl_z), number - 1))


def toroidal_feedback(power, number):
    exponent = 2 * power + F(3, 2)
    steady = add(
        times(2 * number + 2, term(exponent)),
        times(-2 * exponent, mul(R2, term(exponent + 1))),
    )
    second_harmonic = (times(2 * number * FREQUENCY, mul(R2, term(exponent + 1))),
                       times(F(number, 2), steady))
    return times(4 * number * FREQUENCY, steady), second_harmonic


if __name__ == "__main__":
    number = 19
    potential, swirl = map(untilted_similarity_powers, fields(candidate_fit(6)))
    angular = lift(angular_residual(swirl, potential, dilation=F(1, 2)))
    mean_squared = integral(mul(Z2, mul(angular, angular)), 2)
    assert mean_squared.low > 0
    print("normalized mean toroidal residual squared", midpoint(mean_squared), flush=True)
    for power in range(10, 16):
        stress, second_harmonic = toroidal_feedback(power, number)
        cross = integral(mul(Z2, mul(angular, stress)), number + 1)
        norm = integral(mul(Z2, mul(stress, stress)), 2 * number)
        harmonic_norm = integral(mul(Z2, pair_inner(second_harmonic, second_harmonic)), 2 * number)
        assert harmonic_norm.low > 0
        total_norm = norm + 2 * harmonic_norm
        assert norm.low > 0 and cross.low * cross.high > 0
        parity = -1 if cross.low > 0 else 1
        amplitude_squared = F(round(10**9 * abs(midpoint(cross)) / (midpoint(total_norm) * float(AMPLITUDE))), 10**9)
        gain = parity * AMPLITUDE * amplitude_squared
        ratio = (mean_squared + 2 * gain * cross + gain**2 * total_norm) / mean_squared
        optimal_ratio = interval(1) - cross * cross / (mean_squared * total_norm)
        gradient_squared = amplitude_squared * wave_gradient_squared(power, parity, number)
        assert gradient_squared.low > 0
        assert F("0.95")**2 < optimal_ratio.low
        if power == 10:
            assert F("0.9529")**2 < ratio.low <= ratio.high < F("0.9531")**2
            assert AMPLITUDE**2 * F(157, 50)**2 * gradient_squared.low / 8 > 6000**2
            assert AMPLITUDE**2 * F(22, 7)**2 * gradient_squared.high / 7 < 6600**2
        else:
            assert F("0.9531")**2 < optimal_ratio.low
        print(power, "parity", parity, "amplitude squared", amplitude_squared,
              "remaining axisymmetric toroidal force fraction", sqrt(float(ratio.low)), sqrt(float(ratio.high)),
              "normalized mean squared wave gradient", midpoint(gradient_squared), flush=True)
