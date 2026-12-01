"""Evaluate the best local rigid-rotation pressure-source test at rational points."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import sqrt
from pathlib import Path

from full_profile_residual import derivative
from trace_profile_fit import read_checkpoint


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def times(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def norm_sq(a):
    return a[0]**2 + a[1]**2


def measure(modes, p, q, frequency):
    d = p * p + q * q
    if d >= 1 or p <= 0:
        raise ValueError('choose a stereographic point with positive first coordinate in the open unit disk')
    r, z, u = 2 * p / (1 - d), 2 * q / (1 - d), (1 - d) / (1 + d)

    @cache
    def monomial(b, j, k):
        exponent = 2 * b
        if exponent.denominator != 1:
            raise ValueError('radial exponent requires a nonrational position power')
        return u**int(exponent) * r**j * z**k

    def component(pair):
        return tuple(sum(c * monomial(*power) for power, c in poly.items()) for poly in pair)

    def angular_part(value, other, m, sign):
        return ((-m * value[1] + sign * other[0]) / r, (m * value[0] + sign * other[1]) / r)

    gradient = {}
    for (m, n), mode in modes.items():
        values = [component(pair) for pair in mode]
        radial, vertical = ([component(derivative(pair, n, axis, frequency)) for pair in mode]
                            for axis in ('radial', 'vertical'))
        azimuthal = (angular_part(values[0], values[1], m, -1),
                     angular_part(values[1], values[0], m, 1),
                     angular_part(values[2], (0, 0), m, 0))
        gradient[m, n] = tuple(zip(radial, azimuthal, vertical))
        if add(add(radial[0], azimuthal[1]), vertical[2]) != (0, 0):
            raise ArithmeticError('exact cylindrical divergence is not zero')

    pressure_source = defaultdict(lambda: (0, 0))
    for (m, n), (k, l) in product(gradient, repeat=2):
        left, right = gradient[m, n], gradient[k, l]
        key = m + k, n + l
        for i, j in product(range(3), repeat=2):
            pressure_source[key] = add(pressure_source[key], times(left[i][j], right[j][i]))
    if any(pressure_source.get((-m, -n), (0, 0)) != (a, -b)
           for (m, n), (a, b) in pressure_source.items()):
        raise ArithmeticError('pressure source is not real')
    weights = {key: norm_sq(value) for key, value in pressure_source.items()}
    A = sum(m * m * w for (m, n), w in weights.items())
    B = sum(m * n * w for (m, n), w in weights.items())
    C = sum(n * n * w for (m, n), w in weights.items())
    least = 1 - B * B / (A * C) if A and C else F(1)
    return r, z, -B/A if A else 0, least if C else 0, weights


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--frequency', type=F, default=F('17.45'))
    parser.add_argument('--length', type=F, default=F(40), help='coordinate scale for reporting points')
    parser.add_argument('--point', action='append', type=F, nargs=2, metavar=('P', 'Q'),
                        help='stereographic coordinates of a point, may be repeated')
    args = parser.parse_args()
    modes = read_checkpoint(args.checkpoint)
    points = args.point or [(F(2, 5), F(1, 16)), (F(2, 5), F(1, 13)), (F(2, 5), F(1, 5)),
                            (F(2, 5), F(0)), (F(2, 5), F(-1, 16)), (F(1, 4), F(1, 5))]
    for p, q in points:
        r, z, rotation, least, weights = measure(modes, p, q, args.frequency)
        magnitudes = sorted(((float(w), (m, n)) for (m, n), w in weights.items() if n > 0), reverse=True)
        print('scaled r/z', float(args.length * r), float(args.length * z), 'best a', float(rotation),
              'relative defect', sqrt(float(least)), 'largest phase-varying groups', magnitudes[:4], flush=True)


if __name__ == '__main__':
    main()
