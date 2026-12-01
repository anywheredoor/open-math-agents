"""Enclose the angular energy required by the stationary meridional equation."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report
from exact_profile_quadrature_nodes import PI, UNIT
from full_profile_residual import (
    add,
    add_integer_product,
    conjugate,
    derivative,
    integer_terms,
    shift,
    times,
)
from trace_profile_fit import read_checkpoint


def half_gamma(x):
    if x <= 0 or x.denominator not in (1, 2):
        raise ValueError("closed beta formula needs positive half-integral arguments")
    if x.denominator == 1:
        return F(factorial(int(x) - 1)), 0
    k = int(x)
    return F(factorial(2 * k), 4**k * factorial(k)), 1


def rational_square_root(x):
    p, q = isqrt(x.numerator), isqrt(x.denominator)
    if p * p != x.numerator or q * q != x.denominator:
        raise ValueError("choose a radial coordinate with rational sqrt(1+r^2)")
    return F(p, q)


class Line:
    def __init__(self, radius):
        self.r = radius
        self.a = rational_square_root(1 + radius**2)
        self.pi = Interval(F(PI[0], UNIT), F(PI[1], UNIT))

    def collapse(self, poly):
        result = defaultdict(F)
        for (b, k, j), c in poly.items():
            result[b, j] += c * self.r**k
        return {key: c for key, c in result.items() if c}

    @cache
    def beta(self, b, j):
        x = F(j + 1, 2)
        y = b - x
        c, p = half_gamma(x)
        d, q = half_gamma(y)
        e, s = half_gamma(b)
        remainder = p + q - s
        exponent = j + 1 - 2 * b
        assert remainder in (0, 2) and exponent.denominator == 1
        return c * d / e * self.a ** int(exponent) / 2, remainder // 2

    def integrate(self, *products):
        accum = [F(0), F(0)]
        for factor, left, right in products:
            if not left or not right:
                continue
            left_terms, ld = integer_terms(
                {(b, 0, j): v for (b, j), v in left.items()}, 2
            )
            right_terms, rd = integer_terms(
                {(b, 0, j): v for (b, j), v in right.items()}, 2
            )
            summed = {}
            add_integer_product(summed, left_terms, right_terms)
            for (b, _, j), coefficient in summed.items():
                if coefficient:
                    w, i = self.beta(F(b, 2), j)
                    accum[i] += factor * F(coefficient, ld * rd) * w
        return accum[0] + accum[1] * self.pi

    def one(self, poly):
        return self.integrate((1, self.collapse(poly), {(0, 0): 1}))

    def at_plane(self, poly):
        return sum(
            c * self.r**k * self.a ** int(-2 * b)
            for (b, k, j), c in poly.items()
            if j == 0
        )


def derivatives(poly):
    r, z = tuple(derivative((poly, {}), 0, d)[0] for d in ("radial", "vertical"))
    rr = derivative((r, {}), 0, "radial")[0]
    return poly, r, z, rr


def stress_at_plane(line, left, right, axis):
    a, b = left
    c, d = right
    return sum(
        2
        * (
            line.at_plane(l[axis]) * line.at_plane(m[0])
            + line.at_plane(l[0]) * line.at_plane(m[axis])
        )
        for l, m in ((a, c), (b, d))
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--radius", type=F, default=F(5, 12))
    args = parser.parse_args()
    line = Line(args.radius)
    r = line.r
    modes = read_checkpoint(args.checkpoint)
    if r <= 0 or any(m != 7 * n for m, n in modes):
        raise ValueError(
            "expected a positive radius and a rigid order-seven checkpoint"
        )
    if any(modes.get((-m, -n)) != conjugate(v) for (m, n), v in modes.items()):
        raise ValueError("conjugate pairs must be exact")
    Br, f, Bz = (p[0] for p in modes[0, 0])
    Br, Br_r, Br_z, _ = derivatives(Br)
    Bz, Bz_r, _, _ = derivatives(Bz)
    h = shift(add(Br_z, times(-1, Bz_r)), r_power=-1)
    h, hr, hz, hrr = derivatives(h)
    diffusion = r * r * (line.one(hrr) + 3 / r * line.one(hr) - line.at_plane(hz))
    dilation = -r * r * (line.one(h) + r / 2 * line.one(hr))
    transport = (
        -r
        * r
        * (
            line.integrate(
                (1, line.collapse(add(Br_r, times(1 / r, Br))), line.collapse(h)),
                (1, line.collapse(Br), line.collapse(hr)),
            )
            - line.at_plane(Bz) * line.at_plane(h)
        )
    )
    wave_source = 0
    for (m, _), v in modes.items():
        if m <= 0:
            continue
        b = tuple(derivatives(p) for p in v[0])
        c = tuple(derivatives(p) for p in v[2])
        boundary = (
            stress_at_plane(line, b, b, 1)
            + sum(2 * line.at_plane(p[0]) ** 2 / r for p in b)
            + stress_at_plane(line, b, c, 2)
            - stress_at_plane(line, c, c, 1)
        )
        for v_r, v_z in zip(b, c):
            left = tuple(line.collapse(p) for p in v_r)
            right = tuple(line.collapse(p) for p in v_z)
            wave_source += 2 * line.integrate(
                (1, left[3], right[0]),
                (2, left[1], right[1]),
                (1, left[0], right[3]),
                (1 / r, left[1], right[0]),
                (1 / r, left[0], right[1]),
                (-1 / r**2, left[0], right[0]),
            )
        wave_source += boundary
    transport += r * wave_source
    A = Interval(F("373.6372876181"), F("373.6372876182"))
    L = Interval(F("29.4061483923"), F("29.4061483924"))
    K = (diffusion + L * dilation) / A + transport
    if K.high >= 0:
        raise ArithmeticError("the test does not certify negative angular energy")
    report("radius", Interval(r, r), 9)
    for label, value in [
        ("diffusion", diffusion),
        ("dilation", dilation),
        ("transport", transport),
        ("reconstructed angular energy", K),
        ("variance allowed by the mean equation", K - line.at_plane(f) ** 2),
    ]:
        report(label, value, 12)


if __name__ == "__main__":
    main()
