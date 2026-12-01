from fractions import Fraction as F
from functools import cache
from math import sqrt

from corrected_axisymmetric_seed import Interval, LOG_TWO, interval
from joint_seed_fit import candidate_fit, fields
from swirl_galerkin import (
    AMPLITUDE, G, Q, SCALE_SQUARED, add, curl_potential, dq, mul, radial_enclosure,
    midpoint, radial_ratio, rising, term, times,
)
from wave_energy_probe import spherical_weight


# Unlike the seed coefficients, indices here count powers of z rather than z^2.
Z = term(j=1)
R2 = add(Q, times(-1, term(j=2)))


def lift(polynomial):
    return {(exponent, 2 * power): coefficient for (exponent, power), coefficient in polynomial.items()}


def dz(polynomial):
    explicit = {(b, j - 1): j * value for (b, j), value in polynomial.items() if j}
    return add(explicit, times(2, mul(Z, dq(polynomial))))


def cylindrical_derivative(polynomial, degree):
    return add(times(degree, polynomial), times(2, mul(R2, dq(polynomial))))


# Each cylindrical component stores its cosine and sine coefficients.
def combination(*pairs):
    return tuple(add(*(pair[i] for pair in pairs)) for i in range(2))


def apply(function, pair):
    return tuple(function(polynomial) for polynomial in pair)


def azimuthal(pair, number):
    return times(number, pair[1]), times(-number, pair[0])


def pair_inner(left, right):
    return add(*(mul(a, b) for a, b in zip(left, right)))


def mode_inner(left, right):
    return add(pair_inner(left[0], right[0]), pair_inner(left[1], right[1]),
               mul(R2, pair_inner(left[2], right[2])))


def arctan_enclosure(denominator):
    terms = 12
    low = sum(F((-1)**n, (2 * n + 1) * denominator**(2 * n + 1)) for n in range(terms))
    return Interval(low, low + F(1, (2 * terms + 1) * denominator**(2 * terms + 1)))


PI = 16 * arctan_enclosure(5) - 4 * arctan_enclosure(239)


@cache
def half_radial_anchor(shift):
    # The normalized beta integral has base (4/pi), log derivative 2 log 2 - 2.
    log_derivative = 2 * LOG_TWO - 2
    log_second = interval(4) - PI * PI / 3
    center = interval(4) / PI * (1 + shift * log_derivative
                                + shift**2 / 2 * (log_derivative * log_derivative + log_second))
    tail = 2 + 2 * min(shift, 0)
    third_derivative = F(4, 3) * (1 + 1 / tail + 6 / tail**2 + 24 / tail**3 + 48 / tail**4)
    remainder = abs(shift)**3 * third_derivative / 6
    return center + Interval(-remainder, remainder)


@cache
def radial_factor(power, center, shift):
    if center.denominator == 1:
        return radial_ratio(power, int(center), shift)
    n = int(center - F(1, 2))
    assert n >= power + 1
    return (rising(F(1, 2), power) * rising(1 + shift, n - power - 1)
            / rising(F(3, 2) + shift, n - 1))


def integral(polynomial, number):
    grouped = {}
    for (exponent, z_power), coefficient in polynomial.items():
        if z_power % 2:
            continue
        angle = z_power // 2
        center = F(round(2 * exponent), 2)
        shift = exponent - center
        value = coefficient * radial_factor(number + angle, center, shift) * spherical_weight(angle, number - 1)
        key = center.denominator, shift
        grouped[key] = grouped.get(key, F(0)) + value
    return sum((value * (radial_enclosure(0, 1 + shift) if denominator == 1 else half_radial_anchor(shift))
                for (denominator, shift), value in grouped.items()), start=interval(0))


def trial(exponent, number, vertical_potential, odd=False, angular_power=0):
    # Both potentials are in the same symmetry sector under rotation by pi about y1.
    z_power = 2 * angular_power + int(odd)
    polynomial = term(exponent + F(z_power, 2), j=z_power)
    f = ({}, polynomial) if odd else (polynomial, {})
    if vertical_potential:
        return azimuthal(f, number), apply(lambda p: times(-1, cylindrical_derivative(p, number)), f), ({}, {})
    return (apply(lambda p: times(-1, mul(R2, dz(p))), f), ({}, {}),
            apply(lambda p: cylindrical_derivative(p, number + 2), f))


def curl_parts(mode, number, radial_degree=None):
    radial_degree = number - 1 if radial_degree is None else radial_degree
    radial, angular, vertical = mode
    curl_radial = combination(azimuthal(vertical, number), apply(lambda p: times(-1, dz(p)), angular))
    curl_angular = combination(apply(dz, radial),
                               apply(lambda p: times(-1, cylindrical_derivative(p, radial_degree + 1)), vertical))
    curl_vertical = combination(apply(lambda p: cylindrical_derivative(p, radial_degree + 1), angular),
                                apply(lambda p: times(-1, p), azimuthal(radial, number)))
    return curl_radial, curl_angular, curl_vertical


def viscous(left, right, number):
    a, b, c = curl_parts(left, number)
    d, e, f = curl_parts(right, number)
    return integral(add(pair_inner(a, d), pair_inner(b, e)), number) + integral(pair_inner(c, f), number - 1)


def strain_weights(potential, swirl):
    r0, z0 = map(lift, curl_potential(potential))
    s0 = lift(swirl)
    return (
        add(r0, times(2, mul(R2, dq(r0)))), r0,
        mul(R2, add(z0, mul(Z, dz(z0)))),
        times(2, mul(mul(R2, Z), dq(s0))),
        mul(R2, add(dz(r0), times(2, mul(Z, dq(z0))))),
        mul(R2, add(s0, mul(Z, dz(s0)))),
    )


def strain(left, right, weights, number):
    diagonal = [mul(weight, pair_inner(a, b)) for weight, a, b in zip(weights[:3], left, right)]
    off_diagonal = [times(F(1, 2), mul(weight, add(pair_inner(left[i], right[j]), pair_inner(left[j], right[i]))))
                    for weight, (i, j) in zip(weights[3:], ((0, 1), (0, 2), (1, 2)))]
    return integral(add(*diagonal, *off_diagonal), number)


def growth_form(left, right, weights, number):
    mass = integral(mode_inner(left, right), number)
    energy_drain = viscous(left, right, number) + AMPLITUDE * strain(left, right, weights, number)
    return mass, -energy_drain


def combine_modes(modes, coefficients):
    return tuple(combination(*(apply(lambda p: times(c, p), mode[axis])
                               for c, mode in zip(coefficients, modes))) for axis in range(3))


def approximate_maximizer(matrix):
    size = len(matrix)
    shift = 1 + max(sum(abs(entry) for entry in row) for row in matrix)
    vector = [1 / sqrt(size)] * size
    for _ in range(600):
        updated = [shift * vector[i] + sum(a * b for a, b in zip(row, vector)) for i, row in enumerate(matrix)]
        norm = sqrt(sum(entry**2 for entry in updated))
        vector = [entry / norm for entry in updated]
    return vector


def mass_orthonormalizer(mass):
    # Columns of the returned matrix are inverses of the transposed Cholesky factor.
    size = len(mass)
    lower = [[0.0] * size for _ in mass]
    for i, row in enumerate(lower):
        for j in range(i):
            row[j] = (mass[i][j] - sum(row[k] * lower[j][k] for k in range(j))) / lower[j][j]
        row[i] = sqrt(mass[i][i] - sum(value**2 for value in row[:i]))
    columns = []
    for j in range(size):
        column = [0.0] * size
        for i in reversed(range(size)):
            column[i] = (int(i == j) - sum(lower[k][i] * column[k] for k in range(i + 1, size))) / lower[i][i]
        columns.append(column)
    return columns


def select_trial(modes, mass, matrix, scales, weights, number):
    columns = mass_orthonormalizer(mass)
    action = [[sum(a * b for a, b in zip(row, column)) for row in matrix] for column in columns]
    form = [[sum(a * b for a, b in zip(left, right)) for right in action] for left in columns]
    vector = approximate_maximizer(form)
    coefficients = [sum(column[i] * value for column, value in zip(columns, vector)) / scale
                    for i, scale in enumerate(scales)]
    maximum = max(map(abs, coefficients))
    exact = [F(round(10**6 * value / maximum), 10**6) for value in coefficients]
    combined = combine_modes(modes, exact)
    norm, core = growth_form(combined, combined, weights, number)
    assert norm.low > 0
    return exact, (F(5, 2) * G - 1) + core / (SCALE_SQUARED * norm)


if __name__ == "__main__":
    number = 19
    potential, swirl = fields(candidate_fit(6))
    weights = strain_weights(potential, swirl)
    for exponent in range(11, 19):
        mode = trial(exponent, number, False)
        mass, core = growth_form(mode, mode, weights, number)
        assert mass.low > 0
        report = core / (SCALE_SQUARED * mass)
        assert report.high < 1 - F(5, 2) * G
    print("the eight single vertical-velocity probes dissipate energy, including the dilation term", flush=True)

    labels = [(vertical, exponent, odd)
              for vertical, exponents in ((True, (10, 12, 15, 19)), (False, (11, 13, 16, 20)))
              for odd in (False, True) for exponent in exponents]
    modes = [trial(exponent, number, vertical, odd) for vertical, exponent, odd in labels]
    size = len(modes)
    matrix = [[0.0] * size for _ in modes]
    mass_matrix = [[0.0] * size for _ in modes]
    scales = []
    for i, mode in enumerate(modes):
        mass, core = growth_form(mode, mode, weights, number)
        assert mass.low > 0
        scales.append(sqrt(midpoint(mass)))
        mass_matrix[i][i] = 1
        matrix[i][i] = midpoint(core) / (scales[i] ** 2)
        for j in range(i):
            cross_mass, off_diagonal = growth_form(mode, modes[j], weights, number)
            normalizer = scales[i] * scales[j]
            mass_matrix[i][j] = mass_matrix[j][i] = midpoint(cross_mass) / normalizer
            matrix[i][j] = matrix[j][i] = midpoint(off_diagonal) / normalizer
    horizontal_size = sum(vertical for vertical, _, _ in labels)
    brackets = ((horizontal_size, F("0.0778705"), F("0.0778706")),
                (size, F("0.1020643"), F("0.1020645")))
    for count, low, high in brackets:
        exact, bound = select_trial(modes[:count], [row[:count] for row in mass_matrix[:count]],
                                    [row[:count] for row in matrix[:count]], scales[:count], weights, number)
        assert low < bound.low <= bound.high < high
        print("combined coefficients, vertical potential / power / odd parity", list(zip(labels, exact)))
        print("normalized instantaneous growth", float(bound.low), float(bound.high), flush=True)
