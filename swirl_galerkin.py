from fractions import Fraction as F
from functools import cache
from math import prod, sqrt

from corrected_axisymmetric_seed import G, SHIFT, SWIRL_POWER, interval, radial_enclosure


# A term (b, j) denotes (1+q)^(-b) z^(2j), with q=|y|^2.
def term(b=0, j=0):
    return {(F(b), j): F(1)}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for key, coefficient in polynomial.items():
            result[key] = result.get(key, F(0)) + coefficient
    return {key: value for key, value in result.items() if value}


def times(coefficient, polynomial):
    return {key: coefficient * value for key, value in polynomial.items() if coefficient and value}


def mul(left, right):
    result = {}
    for (a, i), x in left.items():
        for (b, j), y in right.items():
            key = (a + b, i + j)
            result[key] = result.get(key, F(0)) + x * y
    return {key: value for key, value in result.items() if value}


def dq(polynomial):
    return {(b + 1, j): -b * value for (b, j), value in polynomial.items() if b}


def dz2(polynomial):
    return {(b, j - 1): j * value for (b, j), value in polynomial.items() if j}


Q = add(term(-1), times(-1, term()))
Z2 = term(j=1)
R2 = add(Q, times(-1, Z2))
AMPLITUDE = F(459)
SCALE_SQUARED = F(53)
CORE = F(-27, 10)
POTENTIAL = add(*(times(value, term(n + SHIFT)) for n, value in enumerate((1, 3, CORE), 1)))


def curl_potential(potential):
    return (
        times(-1, add(potential, times(2, mul(Z2, add(dq(potential), dz2(potential)))))),
        times(2, add(potential, mul(R2, dq(potential)))),
    )


def minus_laplacian(field):
    return add(
        times(-4, mul(Q, dq(dq(field)))), times(-8, mul(Z2, dq(dz2(field)))),
        times(-4, mul(Z2, dz2(dz2(field)))), times(-14, dq(field)), times(-6, dz2(field)),
    )


def angular_residual(swirl, potential=POTENTIAL, dilation=G):
    radial, axial = curl_potential(potential)
    drift = times(SCALE_SQUARED, add(
        times(1 + dilation, swirl),
        times(2 * dilation, add(mul(Q, dq(swirl)), mul(Z2, dz2(swirl)))),
    ))
    convection = times(AMPLITUDE, add(
        times(2, mul(radial, add(swirl, mul(R2, dq(swirl))))),
        mul(axial, add(swirl, times(2, mul(Z2, add(dq(swirl), dz2(swirl)))))),
    ))
    return add(drift, minus_laplacian(swirl), convection)


def poloidal_residual(swirl, potential=POTENTIAL):
    radial, axial = curl_potential(potential)
    linear_potential = add(
        times(SCALE_SQUARED, add(potential, times(2 * G, add(mul(Q, dq(potential)), mul(Z2, dz2(potential)))))),
        minus_laplacian(potential),
    )
    linear_radial, linear_axial = curl_potential(linear_potential)
    radial_residual = add(
        linear_radial,
        times(AMPLITUDE, add(
            mul(radial, add(radial, times(2, mul(R2, dq(radial))))),
            times(2, mul(mul(Z2, axial), add(dq(radial), dz2(radial)))),
            times(-1, mul(Z2, mul(swirl, swirl))),
        )),
    )
    axial_residual = add(
        linear_axial,
        times(AMPLITUDE, add(
            times(2, mul(mul(R2, radial), dq(axial))),
            mul(axial, add(axial, times(2, mul(Z2, add(dq(axial), dz2(axial)))))),
        )),
    )
    return radial_residual, axial_residual


def rising(value, count):
    return prod(value + n for n in range(count))


@cache
def radial_ratio(power, denominator, shift):
    # Ratio to the same normalized beta integral at (power=0, exponent=1+shift).
    assert denominator >= power + 1
    return (
        rising(F(1, 2), power) * rising(F(1, 2) + shift, denominator - power - 1)
        / rising(1 + shift, denominator - 1)
    )


def squared_integral(polynomial, component):
    return inner_integral(polynomial, polynomial, component)


def inner_integral(left, right, component):
    grouped = {}
    for (exponent, angular_power), coefficient in mul(left, right).items():
        denominator = round(exponent)
        shift = exponent - denominator
        if component == "radial":
            angular_factor = F(1, 2 * angular_power + 1) - F(1, 2 * angular_power + 3)
            radial_power = 2 + angular_power
        elif component == "axial":
            angular_factor = F(1, 2 * angular_power + 3)
            radial_power = 2 + angular_power
        else:
            angular_factor = F(1, 2 * angular_power + 3) - F(1, 2 * angular_power + 5)
            radial_power = 3 + angular_power
        value = coefficient * angular_factor * radial_ratio(radial_power, denominator, shift)
        grouped[shift] = grouped.get(shift, F(0)) + value
    return sum(value * radial_enclosure(0, 1 + shift) for shift, value in grouped.items())


def midpoint(bound):
    return float((bound.low + bound.high) / 2)


def solve(matrix, values):
    rows = [row[:] + [value] for row, value in zip(matrix, values)]
    size = len(rows)
    for col in range(size):
        pivot = max(range(col, size), key=lambda index: abs(rows[index][col]))
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [entry / scale for entry in rows[col]]
        for index in range(size):
            if index != col:
                factor = rows[index][col]
                rows[index] = [a - factor * b for a, b in zip(rows[index], rows[col])]
    return [row[-1] for row in rows]


def norms(swirl):
    angular = squared_integral(angular_residual(swirl), "angular")
    radial, axial = poloidal_residual(swirl)
    total = angular + squared_integral(radial, "radial") + squared_integral(axial, "axial")
    return angular, total


def poloidal_inner(left, right):
    return inner_integral(left[0], right[0], "radial") + inner_integral(left[1], right[1], "axial")


def combine_poloidal(coefficients, bases):
    return tuple(add(*(times(a, basis[i]) for a, basis in zip(coefficients, bases))) for i in range(2))


def fit_poloidal(target, bases, sign):
    matrix = [[midpoint(poloidal_inner(a, b)) for b in bases] for a in bases]
    values = [sign * midpoint(poloidal_inner(a, target)) for a in bases]
    coefficients = [F(round(x * 10**6), 10**6) for x in solve(matrix, values)]
    return combine_poloidal(coefficients, bases)


def projected_force_bounds(swirl, angular, potential=POTENTIAL):
    target = poloidal_residual(swirl, potential)
    pressure_terms = [term(1 + 2 * SHIFT + n + j, j) for n in range(4) for j in range(4)]
    gradients = [(times(2, dq(p)), times(2, add(dq(p), dz2(p)))) for p in pressure_terms]
    correction = fit_poloidal(target, gradients, -1)
    corrected = tuple(add(component, value) for component, value in zip(target, correction))
    upper = angular.high + poloidal_inner(corrected, corrected).high

    stream_terms = [term(2 + 2 * SHIFT + n + j, j) for n in range(4) for j in range(4)]
    tests = [curl_potential(f) for f in stream_terms]
    test = fit_poloidal(target, tests, 1)
    pairing = poloidal_inner(target, test)
    test_squared = poloidal_inner(test, test)
    assert pairing.low > 0 and test_squared.low > 0
    lower = angular.low + pairing.low**2 / test_squared.high
    return lower, upper


def verify_swirl_sign(correction):
    a0, a1, a2, b0, b1, b2 = correction
    power = (a0 + b0, a1 + b1 - b0, a2 + b2 - b1, -b2)
    # Bernstein coefficients of a(x)+(1-x)b(x) on [0,1].
    bernstein = (power[0], power[0] + power[1] / 3,
                 power[0] + 2 * power[1] / 3 + power[2] / 3, sum(power))
    assert min(b0, b1, b2) >= 0 and max(bernstein) < 0


if __name__ == "__main__":
    original = term(SWIRL_POWER)
    target = angular_residual(original)
    indices = [(n, j) for n in (1, 2) for j in range(3)]
    bases = [term(SWIRL_POWER + n + j, j) for n, j in indices]
    images = [angular_residual(basis) for basis in bases]
    gram = [[midpoint(inner_integral(a, b, "angular")) for b in images] for a in images]
    values = [-midpoint(inner_integral(a, target, "angular")) for a in images]
    correction = [F(round(value * 10**6), 10**6) for value in solve(gram, values)]
    fitted = add(original, *(times(value, basis) for value, basis in zip(correction, bases)))
    balanced = add(original, *(times(-11 * value, basis) for value, basis in zip(correction, bases)))
    verify_swirl_sign(correction)
    before, before_total = norms(original)
    after, after_total = norms(fitted)
    balanced_angular = squared_integral(angular_residual(balanced), "angular")
    print("(radial order, angular order), coefficient", list(zip(indices, correction)))
    for label, bound in (("original toroidal", before), ("fitted toroidal", after),
                         ("original total pressure-free", before_total), ("fitted total pressure-free", after_total)):
        print(f"{label} normalized squared residual: {float(bound.low):.9g} to {float(bound.high):.9g}")
    print("rigorous toroidal norm ratio upper bound", sqrt(float(after.high / before.low)))
    assert after.high < F(2, 5)**2 * before.low
    brackets = {}
    for label, shape, angular in (("original", original, before), ("toroidal fit", fitted, after),
                                   ("full-force fit", balanced, balanced_angular)):
        low, high = projected_force_bounds(shape, angular)
        brackets[label] = low, high
        print(f"{label} projected force normalized squared bounds: {float(low):.9g} to {float(high):.9g}")
    assert brackets["toroidal fit"][0] > brackets["original"][1]
    assert brackets["full-force fit"][1] < F(39, 50)**2 * brackets["original"][0]
    assert (F(157, 50)**2 * AMPLITUDE**2 * brackets["full-force fit"][0])**2 > 24000**4 * SCALE_SQUARED**3
    print("full-force fit preserves the swirl sign, reduces the force norm by over 22%, and still requires L2 force above 24000")
