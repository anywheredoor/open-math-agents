from fractions import Fraction as F
from functools import cache
from math import comb, isqrt

from joint_seed_fit import candidate_fit, fields
from swirl_galerkin import AMPLITUDE, G, SCALE_SQUARED, SHIFT, add, curl_potential, times


def cartesian_component(polynomial, x, y, z):
    return {(b, x, y, z + 2 * j): value for (b, j), value in polynomial.items()}


def derivative(polynomial, coordinate):
    differentiated = []
    for (exponent, *powers), value in polynomial.items():
        if powers[coordinate]:
            reduced = powers[:]
            reduced[coordinate] -= 1
            differentiated.append({(exponent, *reduced): powers[coordinate] * value})
        powers[coordinate] += 1
        differentiated.append({(exponent + 1, *powers): -2 * exponent * value})
    return add(*differentiated)


def product(left, right):
    coefficients = {}
    for powers, value in left.items():
        for other, factor in right.items():
            key = tuple(a + b for a, b in zip(powers, other))
            coefficients[key] = coefficients.get(key, 0) + value * factor
    return {key: value for key, value in coefficients.items() if value}


def compact_square(polynomial, gradient_order):
    # Rotational invariance lets us evaluate the tensor norm at Cartesian y=0.
    flat = [(b, i, k, value) for (b, i, j, k), value in polynomial.items() if j == 0]
    if not flat:
        return {}
    radial_parity, axial_parity = flat[0][1] % 2, flat[0][2] % 2
    common_power = F(gradient_order + 1, 2) + SHIFT
    compact = []
    for b, i, k, value in flat:
        assert (i % 2, k % 2) == (radial_parity, axial_parity)
        power = b - F(i + k, 2) - common_power
        assert power.denominator == 1 and power >= 0
        compact.append({(int(power), i // 2, k // 2): value})
    combined = add(*compact)
    return product({(0, radial_parity, axial_parity): F(1)}, product(combined, combined))


def derivative_norm_polynomials(potential, swirl):
    p, u = curl_potential(potential)
    velocity = (
        add(cartesian_component(p, 1, 0, 0), times(-1, cartesian_component(swirl, 0, 1, 1))),
        add(cartesian_component(p, 0, 1, 0), cartesian_component(swirl, 1, 0, 1)),
        cartesian_component(u, 0, 0, 1),
    )
    gradient = [[derivative(component, axis) for axis in range(3)] for component in velocity]
    strain = [times(F(1, 2), add(gradient[i][j], gradient[j][i])) for i in range(3) for j in range(3)]
    hessian = [derivative(entry, axis) for row in gradient for entry in row for axis in range(3)]
    min_strain_bound = times(F(2, 3), add(*(compact_square(entry, 1) for entry in strain)))
    return min_strain_bound, add(*(compact_square(entry, 2) for entry in hessian))


@cache
def multinomial(total, first, second):
    return comb(total, first) * comb(total - first, second)


def bernstein_coefficients(polynomial, degree):
    homogeneous = {}
    for (a, b, c), value in polynomial.items():
        increase = degree - (a + b + c)
        for i in range(increase + 1):
            for j in range(increase - i + 1):
                key = a + i, b + j, c + increase - i - j
                homogeneous[key] = homogeneous.get(key, 0) + value * multinomial(increase, i, j)
    return {key: value / multinomial(degree, key[0], key[1]) for key, value in homogeneous.items()}


def simplex_upper(polynomial, elevate=0):
    degree = max(map(sum, polynomial)) + elevate
    return max(bernstein_coefficients(polynomial, degree).values())


def sqrt_upper(value, denominator=10**4):
    scaled = value * denominator**2
    return F(1 + isqrt(scaled.numerator // scaled.denominator), denominator)


def polynomial_threshold(strain, hessian, rho, exponent_bound, start):
    weight = F(1, 12)
    factor = exponent_bound**2 * AMPLITUDE**2
    strain = times(4 * (1 + weight) * factor, product({(2, 0, 0): F(1)}, strain))
    hessian = times((1 + 1 / weight) * factor, product({(2, 0, 0): F(1)}, hessian))
    degree = max(max(map(sum, strain)), max(map(sum, hessian))) + 12
    strain_coefficients = bernstein_coefficients(strain, degree)
    hessian_coefficients = bernstein_coefficients(hessian, degree)
    keys = strain_coefficients.keys() | hessian_coefficients.keys()
    angular = rho / 2 * SCALE_SQUARED
    denominator = degree * (degree - 1)
    for m in range(start, 1, -1):
        viscosity = (m - 2)**2
        for (a, b, c) in keys:
            nonlinear = strain_coefficients.get((a, b, c), 0) + hessian_coefficients.get((a, b, c), 0) / F((m - 1)**2)
            linear = (a * (a - 1) * viscosity**2 + 2 * a * b * viscosity * angular
                      + b * (b - 1) * angular**2) / denominator
            if nonlinear > linear:
                return m + 1
    return 2


if __name__ == "__main__":
    potential, swirl = fields(candidate_fit(6))
    strain, hessian = derivative_norm_polynomials(potential, swirl)
    radial_strain = product({(0, 2, 0): F(1)}, strain)
    radial_hessian = product({(0, 3, 0): F(1)}, hessian)
    strain_bound = sqrt_upper(simplex_upper(strain, elevate=4))
    hessian_bound = sqrt_upper(simplex_upper(product({(0, 1, 0): F(1)}, hessian), elevate=4))
    radial_strain_bound = sqrt_upper(simplex_upper(radial_strain, elevate=8))
    radial_hessian_bound = sqrt_upper(simplex_upper(radial_hessian, elevate=8))

    # For t >= 2^-20, t^SHIFT <= (17/16). For t <= 2^-20, t^(1+SHIFT) <= 2^-19.
    exponent_bound = F(17, 16)
    assert exponent_bound**251 > 2**20
    assert 20 * (1 + SHIFT) > 19
    rho = 1 - 3 * G / 2
    m = 3
    while (exponent_bound * AMPLITUDE * (2 * radial_strain_bound + radial_hessian_bound / (m - 1)) > (m - 2)**2):
        m += 1
    print("upper bounds for compact strain and Hessian", float(strain_bound), float(hessian_bound), flush=True)
    print("upper bounds with additional radial weight", float(radial_strain_bound), float(radial_hessian_bound), flush=True)
    print("threshold from separate uniform bounds", m, flush=True)
    m = min(m, polynomial_threshold(radial_strain, radial_hessian, rho, exponent_bound, m))
    assert AMPLITUDE / SCALE_SQUARED * F(1, 2**19) * (2 * strain_bound + hessian_bound / (m - 1)) < rho / 2
    assert m <= 37
    print("all azimuthal modes with abs(m) >=", m, "have gradient-norm energy decay rate at least", float(rho / 2))
