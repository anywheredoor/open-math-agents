"""Enclose phase-averaged enstrophy moments by degree-exact factor quadrature."""

import argparse
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report
from exact_profile_quadrature_nodes import (
    PI,
    UNIT,
    add,
    angular_nodes,
    enclosing,
    mul,
    neg,
    radial_nodes,
    scaled,
)
from full_profile_residual import ZERO as ZERO_MODE
from full_profile_residual import conjugate, curl, divergence
from trace_profile_fit import read_checkpoint

ZERO = (0, 0)
ONE = (UNIT, UNIT)


def reciprocal(a):
    if a[0] <= 0:
        raise ValueError("reciprocal requires a positive interval")
    return UNIT**2 // a[1], -((-(UNIT**2)) // a[0])


def powers(a, top):
    out = [ONE]
    for _ in range(top):
        out.append(mul(out[-1], a))
    return out


def scalar_groups(poly, offset):
    out = defaultdict(list)
    for (b, k, j), value in poly.items():
        exponent = 2 * b - k - j - offset
        if exponent < 0 or exponent.denominator != 1:
            raise ValueError("the compact powers must be nonnegative integers")
        out[k, j].append((int(exponent), enclosing(value)))
    return out


def field_groups(modes, offset):
    return {
        index: tuple(
            tuple(scalar_groups(poly, offset) for poly in pair) for pair in vector
        )
        for index, vector in modes.items()
        if min(index) >= 0
    }


def evaluate_scalar(groups, radial, transverse, angular):
    row = [ZERO] * len(next(iter(angular.values())))
    for (k, j), coefficients in groups.items():
        term = ZERO
        for exponent, value in coefficients:
            term = add(term, mul(radial[exponent], value))
        term = mul(term, transverse[k + j])
        for i, angle_factor in enumerate(angular[k, j]):
            row[i] = add(row[i], mul(term, angle_factor))
    return row


def evaluate_fields(groups, radial, transverse, angular):
    result = {}
    for index, vector in groups.items():
        fields = tuple(
            tuple(evaluate_scalar(poly, radial, transverse, angular) for poly in pair)
            for pair in vector
        )
        result[index] = fields
        if index != (0, 0):
            result[(-index[0], -index[1])] = tuple(
                (real, [neg(x) for x in imaginary]) for real, imaginary in fields
            )
    return result


def complex_product(a, b, i):
    ar, ai = a[0][i], a[1][i]
    br, bi = b[0][i], b[1][i]
    return add(mul(ar, br), neg(mul(ai, bi))), add(mul(ar, bi), mul(ai, br))


def real_conjugate_pair(a, b, i):
    return add(mul(a[0][i], b[0][i]), mul(a[1][i], b[1][i]))


def angular_moments(velocity, vorticity, laplacian, weights, inverse_radial_square):
    gradient, dissipation, production = ZERO, ZERO, ZERO
    for (m, n), test in laplacian.items():
        if m < 0 or n < 0:
            continue
        index = (m, n)
        factor = 1 if index == (0, 0) else 2
        vort = vorticity[index]
        pairs = [
            (w, velocity[(m - l, n - k)])
            for (l, k), w in vorticity.items()
            if (m - l, n - k) in velocity
        ]
        for i, w in enumerate(weights):
            weight = scaled(w, factor)
            for component, (a, b) in enumerate(((1, 2), (2, 0), (0, 1))):
                g = real_conjugate_pair(vort[component], vort[component], i)
                d = real_conjugate_pair(test[component], test[component], i)
                gradient = add(gradient, mul(weight, mul(inverse_radial_square, g)))
                dissipation = add(dissipation, mul(weight, d))
                re, im = ZERO, ZERO
                for v, u in pairs:
                    p, q = complex_product(v[a], u[b], i)
                    r, s = complex_product(v[b], u[a], i)
                    re = add(re, add(p, neg(r)))
                    im = add(im, add(q, neg(s)))
                value = add(
                    mul(test[component][0][i], re), mul(test[component][1][i], im)
                )
                production = add(production, neg(mul(weight, value)))
    return gradient, dissipation, production


def exact_moments(velocity, frequency, radial_count, angular_count):
    if any(m != 7 * n and (m, n) != (0, 0) for m, n in velocity):
        raise ValueError("expected a rigid order-seven checkpoint")
    if any(velocity.get((-m, -n)) != conjugate(v) for (m, n), v in velocity.items()):
        raise ValueError("conjugate pairs must be exact")
    if any(divergence(v, index, frequency) != ZERO_MODE for index, v in velocity.items()):
        raise ValueError("velocity must be exactly solenoidal")
    vorticity = {
        index: curl(vector, index, frequency) for index, vector in velocity.items()
    }
    laplacian = {
        index: curl(vector, index, frequency) for index, vector in vorticity.items()
    }
    fields = (velocity, vorticity, laplacian)
    radial_degrees = []
    angular_degrees = []
    for group, parity in zip(fields, (1, 0, 1)):
        powers_in_group = []
        for (m, _), vector in group.items():
            for i, pair in enumerate(vector):
                for poly in pair:
                    for b, k, j in poly:
                        if (
                            min(k, j) < 0
                            or (2 * b - k - j) % 2 != parity
                            or k % 2 != (m + (i < 2)) % 2
                        ):
                            raise ValueError("incompatible compact or azimuthal parity")
                        powers_in_group.append((int(2 * b), k + j))
        radial_degrees.append(max(a for a, _ in powers_in_group))
        angular_degrees.append(max(b for _, b in powers_in_group))
    radial_degree = max(sum(radial_degrees), 2 * max(radial_degrees)) - 4
    angular_degree = max(sum(angular_degrees), 2 * max(angular_degrees))
    if radial_degree > 2 * radial_count - 1 or angular_degree > angular_count:
        raise ValueError(f"node counts do not cover degrees {radial_degree} and {angular_degree}")
    print("checked polynomial degrees", radial_degree, angular_degree, flush=True)
    groups = tuple(field_groups(g, offset) for g, offset in zip(fields, (1, 1, 2)))
    keys = {
        key
        for g in groups
        for vector in g.values()
        for pair in vector
        for poly in pair
        for key in poly
    }
    radial_exponent = max(
        exponent
        for g in groups
        for vector in g.values()
        for pair in vector
        for poly in pair
        for coefficients in poly.values()
        for exponent, _ in coefficients
    )
    angular = {key: [] for key in keys}
    angular_weights = []
    angular_scale = scaled(reciprocal(PI), 2)
    for mu, sine, weight in angular_nodes(angular_count):
        powers_mu = powers(mu, max(j for _, j in keys))
        powers_sine = powers(sine, max(k for k, _ in keys))
        for k, j in keys:
            angular[k, j].append(mul(powers_mu[j], powers_sine[k]))
        angular_weights.append(mul(weight, angular_scale))
    result = [ZERO, ZERO, ZERO]
    for i, (u, sine, weight) in enumerate(radial_nodes(radial_count), start=1):
        power_u = powers(u, radial_exponent)
        power_transverse = powers(sine, max(k + j for k, j in keys))
        sampled = tuple(
            evaluate_fields(g, power_u, power_transverse, angular) for g in groups
        )
        shell = angular_moments(*sampled, angular_weights, reciprocal(mul(u, u)))
        result = [
            add(neighbor, mul(weight, value)) for neighbor, value in zip(result, shell)
        ]
        if i % 8 == 0:
            print("radial nodes integrated", i, "of", radial_count // 2, flush=True)
    return tuple(Interval(Fraction(x, UNIT), Fraction(y, UNIT)) for x, y in result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkpoint", type=Path)
    ap.add_argument("--frequency", type=Fraction, default=Fraction(6))
    ap.add_argument("--radial", type=int, default=124)
    ap.add_argument("--angular", type=int, default=72)
    args = ap.parse_args()
    result = exact_moments(
        read_checkpoint(args.checkpoint), args.frequency, args.radial, args.angular
    )
    for name, value in zip(("gradient", "dissipation", "nonlinear production"), result):
        report(name + " divided by pi squared", value, 13)


if __name__ == "__main__":
    main()
