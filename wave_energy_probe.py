from fractions import Fraction as F
from functools import cache
from math import comb

from joint_seed_fit import candidate_fit, fields
from swirl_galerkin import (
    AMPLITUDE, G, R2, SCALE_SQUARED, Z2, add, curl_potential, dq, mul, radial_enclosure,
    radial_ratio, term, times,
)


@cache
def spherical_weight(vertical_power, horizontal_power):
    return sum(F((-1)**k * comb(horizontal_power, k), 2 * (vertical_power + k) + 1)
               for k in range(horizontal_power + 1))


def integral(polynomial, wave_number):
    # The common azimuthal average 1/2 and the factor pi^2 cancel in every quotient.
    grouped = {}
    for (exponent, vertical_power), coefficient in polynomial.items():
        integer = round(exponent)
        shift = exponent - integer
        value = (coefficient * radial_ratio(wave_number + vertical_power, integer, shift)
                 * spherical_weight(vertical_power, wave_number - 1))
        grouped[shift] = grouped.get(shift, F(0)) + value
    return sum(value * radial_enclosure(0, 1 + shift) for shift, value in grouped.items())


def square(field):
    return mul(field, field)


def energy_forms(exponent, wave_number, potential, swirl):
    first = term(exponent)
    second = term(F(exponent) + F(1, 2))
    radial, _ = curl_potential(potential)
    radial_strain = add(radial, times(2, mul(R2, dq(radial))))

    def radial_derivative(field):
        return add(times(wave_number, field), times(2, mul(R2, dq(field))))

    def horizontal_laplacian(field):
        return times(4, add(times(wave_number + 1, dq(field)), mul(R2, dq(dq(field)))))

    a = times(wave_number, first)
    b = radial_derivative(first)
    c = times(wave_number, second)
    d = radial_derivative(second)
    norm_first = integral(add(square(a), square(b)), wave_number)
    norm_second = integral(mul(Z2, add(square(c), square(d))), wave_number)
    strain_first = integral(add(mul(radial_strain, square(a)), mul(radial, square(b))), wave_number)
    strain_second = integral(mul(Z2, add(mul(radial_strain, square(c)), mul(radial, square(d)))), wave_number)
    shear = times(4 * wave_number, mul(
        mul(mul(square(R2), Z2), dq(swirl)), add(mul(first, dq(second)), times(-1, mul(second, dq(first)))))
    )
    strain_cross = integral(shear, wave_number)

    even_vertical = add(square(dq(a)), square(radial_derivative(dq(first))))
    viscous_first = integral(add(
        times(4, mul(Z2, even_vertical)),
        mul(R2, square(horizontal_laplacian(first))),
    ), wave_number)
    odd_vertical_radial = add(c, times(2, mul(Z2, dq(c))))
    odd_vertical_azimuthal = add(d, times(2, mul(Z2, radial_derivative(dq(second)))))
    viscous_second = integral(add(
        square(odd_vertical_radial), square(odd_vertical_azimuthal),
        mul(mul(R2, Z2), square(horizontal_laplacian(second))),
    ), wave_number)
    drift = (F(5, 2) * G - 1) * SCALE_SQUARED
    first_diagonal = viscous_first + AMPLITUDE * strain_first
    second_diagonal = viscous_second + AMPLITUDE * strain_second
    off_diagonal = AMPLITUDE / 2 * strain_cross
    assert positive_definite(first_diagonal, second_diagonal, off_diagonal)
    return first_diagonal - drift * norm_first, second_diagonal - drift * norm_second, off_diagonal


def positive_definite(first, second, off_diagonal):
    return (first.low > 0 and second.low > 0
            and first.low * second.low > max(off_diagonal.low**2, off_diagonal.high**2))


if __name__ == "__main__":
    potential, swirl = fields(candidate_fit(6))
    growing = []
    for exponent in range(10, 18):
        first, second, off_diagonal = energy_forms(exponent, 19, potential, swirl)
        if first.high < 0 or second.high < 0:
            growing.append(exponent)
        else:
            assert positive_definite(first, second, off_diagonal)
        print(exponent, "growth in one test" if exponent in growing else "dissipative on this pair")
    assert growing == [10]
    print("viscosity plus the base strain is dissipative on each tested pair before the dilation term")
