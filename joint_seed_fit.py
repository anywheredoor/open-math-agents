from fractions import Fraction as F
from math import comb, pi, sqrt, tan

from swirl_galerkin import (
    AMPLITUDE, POTENTIAL, SCALE_SQUARED, SHIFT, SWIRL_POWER, add, angular_residual, curl_potential,
    dq, dz2, minus_laplacian, poloidal_inner, poloidal_residual, projected_force_bounds, solve,
    squared_integral, term, times,
)


DEFAULT_SWIRL = term(SWIRL_POWER)
SWIRL_DIRECTION = tuple(F(v, 10**6) for v in (-975920, -1092770, -1857922, 347091, 320158, 6226731))
MODES = [(n, j) for n in (1, 2, 3) for j in range(3)]
POLOIDAL_BASIS = [term(1 + SHIFT + n + j, j) for n, j in MODES]
SWIRL_BASIS = [term(SWIRL_POWER + n + j, j) for n, j in MODES]


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


class Quadrature:
    def __init__(self, radial_count, angular_count):
        self.points = []
        self.samples = {}
        for i in range(radial_count):
            rho = tan(pi * (i + 0.5) / (2 * radial_count))
            q = rho**2
            measure = rho * sqrt(1 + q)
            for j in range(angular_count):
                angle = (j + 0.5) / angular_count
                z = rho * angle
                r = rho * sqrt(1 - angle**2)
                self.points.append((1 / (1 + q), z**2, (measure * r, measure * z, measure * r * z)))

    def vector(self, components):
        values = []
        for axis, polynomial in enumerate(components):
            component = [0.0] * len(self.points)
            for key, coefficient in polynomial.items():
                lookup = axis, key
                if lookup not in self.samples:
                    exponent, angular = key
                    self.samples[lookup] = [
                        t**float(exponent) * z2**angular * weight[axis] for t, z2, weight in self.points
                    ]
                factor = float(coefficient)
                component = [value + factor * x for value, x in zip(component, self.samples[lookup])]
            values.extend(component)
        return values


def orthogonal_complement(vector, basis):
    for direction in basis:
        component = dot(vector, direction)
        vector = [a - component * b for a, b in zip(vector, direction)]
    return vector


def discrete_pressure_basis(quadrature):
    basis = []
    for n in range(4):
        for j in range(4):
            pressure = term(1 + 2 * SHIFT + n + j, j)
            gradient = times(2, dq(pressure)), times(2, add(dq(pressure), dz2(pressure))), {}
            vector = quadrature.vector(gradient)
            vector = orthogonal_complement(orthogonal_complement(vector, basis), basis)
            norm = sqrt(dot(vector, vector))
            if norm > 1e-10:
                basis.append([value / norm for value in vector])
    return basis


def fields(coefficients):
    count = len(MODES)
    potential = add(POTENTIAL, *(times(c, b) for c, b in zip(coefficients[:count], POLOIDAL_BASIS)))
    swirl = add(DEFAULT_SWIRL, *(times(c, b) for c, b in zip(coefficients[count:], SWIRL_BASIS)))
    return potential, swirl


def residual(potential, swirl):
    return *poloidal_residual(swirl, potential), angular_residual(swirl, potential)


def retains_flow_directions(coefficients):
    # This inexpensive filter is for line search. The final check uses Bernstein bounds.
    count = len(MODES)
    c = tuple(map(float, coefficients[:count]))
    s = tuple(map(float, coefficients[count:]))
    for i in range(21):
        t = i / 20
        for x in (0, 1 - t):
            if 1 + 3 * t - 2.7 * t**2 + sum(a * t**n * x**j for a, (n, j) in zip(c, MODES)) < 0.1:
                return False
        for j in range(7):
            x = (1 - t) * j / 6
            if 1 + sum(a * t**n * x**m for a, (n, m) in zip(s, MODES)) < 0.1:
                return False
    return True


def bernstein_weight(degree, index, low_power, high_power):
    remainder = index - low_power
    remaining_degree = degree - low_power - high_power
    if 0 <= remainder <= remaining_degree:
        return F(comb(remaining_degree, remainder), comb(degree, index))
    return F(0)


def verify_flow_directions(coefficients):
    count = len(MODES)
    polynomial = [(F(1), 0, 0), (F(3), 1, 0), (F(-27, 10), 2, 0)]
    polynomial += [(c, n, j) for c, (n, j) in zip(coefficients[:count], MODES)]
    for axis in (False, True):
        for i in range(65):
            bound = sum(c * bernstein_weight(64, i, n, j) for c, n, j in polynomial if axis or j == 0)
            assert bound > 0
    for i in range(65):
        for k in range(13):
            bound = 1 + sum(
                c * bernstein_weight(64, i, n, j) * bernstein_weight(12, k, j, 0)
                for c, (n, j) in zip(coefficients[count:], MODES)
            )
            assert bound > 0


def candidate_fit(iterations):
    quadrature = Quadrature(32, 14)
    pressures = discrete_pressure_basis(quadrature)
    bases = [(b, {}) for b in POLOIDAL_BASIS] + [({}, b) for b in SWIRL_BASIS]
    count = len(MODES)
    coefficients = [F(0)] * count + [-11 * c for c in SWIRL_DIRECTION] + [F(0)] * (count - len(SWIRL_DIRECTION))

    def evaluate(components):
        return orthogonal_complement(quadrature.vector(components), pressures)

    for _ in range(iterations):
        potential, swirl = fields(coefficients)
        value = evaluate(residual(potential, swirl))
        columns = []
        for field_delta, swirl_delta in bases:
            plus = residual(add(potential, field_delta), add(swirl, swirl_delta))
            minus = residual(add(potential, times(-1, field_delta)), add(swirl, times(-1, swirl_delta)))
            columns.append(evaluate(tuple(times(F(1, 2), add(p, times(-1, m))) for p, m in zip(plus, minus))))
        matrix = [[dot(a, b) for b in columns] for a in columns]
        direction = solve(
            [[entry * (1.0001 if i == j else 1) for j, entry in enumerate(row)] for i, row in enumerate(matrix)],
            [-dot(column, value) for column in columns],
        )
        for backtrack in range(12):
            next_coefficients = [c + F(round(delta * 10**5 / 2**backtrack), 10**5)
                                 for c, delta in zip(coefficients, direction)]
            if retains_flow_directions(next_coefficients):
                trial = evaluate(residual(*fields(next_coefficients)))
                if dot(trial, trial) < dot(value, value):
                    coefficients = next_coefficients
                    break
        else:
            break
    return coefficients


if __name__ == "__main__":
    coefficients = candidate_fit(6)
    print("poloidal and swirl coefficients", coefficients)
    verify_flow_directions(coefficients)
    potential, swirl = fields(coefficients)
    angular = squared_integral(angular_residual(swirl, potential), "angular")
    lower, upper = projected_force_bounds(swirl, angular, potential)
    assert lower > 0
    assert (F(157, 50)**2 * AMPLITUDE**2 * lower)**2 > 4200**4 * SCALE_SQUARED**3
    assert (F(22, 7)**2 * AMPLITUDE**2 * upper)**2 < 4350**4 * SCALE_SQUARED**3
    print(f"normalized squared force lies between {float(lower):.8g} and {float(upper):.8g}")
    factor = float(AMPLITUDE) * pi / float(SCALE_SQUARED)**0.75
    print(f"force L2 norm is approximately between {factor * sqrt(float(lower)):.2f} and {factor * sqrt(float(upper)):.2f}")
    poloidal_curl = curl_potential(swirl)
    dissipation = squared_integral(minus_laplacian(potential), "angular") + poloidal_inner(poloidal_curl, poloidal_curl)
    assert lower > 4 * SCALE_SQUARED * dissipation.high
    print("certified: minimum force L2 lies between 4200 and 4350 and exceeds twice the velocity gradient norm")
