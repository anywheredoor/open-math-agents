"""Check two incompatible far-axis mean meridional identities for a fixed shape."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report
from full_profile_residual import add, derivative, shift, times
from trace_profile_fit import read_checkpoint


def differentiate(polynomial, direction):
    return derivative((polynomial, {}), 0, direction)[0]


@cache
def binomial_factor(exponent, count, radius):
    factor = Fraction(1)
    for index in range(count):
        factor *= -(exponent + index) * (1 + radius**2) / (index + 1)
    return factor


def axial_coefficients(polynomial, radius, limit):
    result = defaultdict(Fraction)
    for (exponent, r_power, z_power), value in polynomial.items():
        first = 2 * exponent - z_power
        if first.denominator != 1 or first < 1:
            raise ValueError("expected decaying integral axial powers")
        first = int(first)
        for index in range((limit - first) // 2 + 1):
            power = first + 2 * index
            result[power] += (
                value * radius**r_power * binomial_factor(exponent, index, radius)
            )
    return result


def product_coefficient(left, right, order):
    return sum(value * right.get(order - degree, 0) for degree, value in left.items())


def check(modes, radius):
    if radius <= 0:
        raise ValueError("the axial ray must have positive cylindrical radius")
    mean = modes[0, 0]
    if any(part[1] for part in mean):
        raise ValueError("the stationary mean must be real")
    radial, swirl, vertical = (part[0] for part in mean)
    h = shift(
        add(
            differentiate(radial, "vertical"),
            times(-1, differentiate(vertical, "radial")),
        ),
        r_power=-1,
    )
    hr, hz = (differentiate(h, direction) for direction in ("radial", "vertical"))
    viscosity = times(
        -1,
        add(
            differentiate(hr, "radial"),
            times(3 / radius, hr),
            differentiate(hz, "vertical"),
        ),
    )
    drift = add(
        times(Fraction(3, 2), h),
        times(radius / 2, hr),
        times(Fraction(1, 2), shift(hz, z_power=1)),
    )
    expansions = (
        axial_coefficients(p, radius, 7)
        for p in (h, hr, hz, viscosity, drift, radial, swirl, vertical)
    )
    h_tail, hr_tail, hz_tail, linear, scale, r_tail, swirl_tail, z_tail = expansions
    if h_tail[3] == 0 or linear[3] != 0 or scale[3] != 0 or hr_tail[3] != 0:
        raise ArithmeticError(
            "the cubic axial coefficient does not force critical dilation"
        )
    if (
        product_coefficient(r_tail, hr_tail, 3) != 0
        or product_coefficient(z_tail, hz_tail, 3) != 0
        or product_coefficient(swirl_tail, swirl_tail, 2) != 0
    ):
        raise ArithmeticError("the cubic axial equation has a nonlinear contribution")

    rows = []
    for order in (5, 7):
        convection = (
            product_coefficient(r_tail, hr_tail, order)
            + product_coefficient(z_tail, hz_tail, order)
            + (order - 1)
            / radius**2
            * product_coefficient(swirl_tail, swirl_tail, order - 1)
        )
        rows.append((linear[order], scale[order], convection))
    (d5, r5, c5), (d7, r7, c7) = rows
    if not (
        0 < r5 and 0 < c5 and 0 < -d5 / c5 < 1 and r7 < 0 and 0 < c7 and 8 < -d7 / c7
    ):
        raise ArithmeticError("the checked rows do not show contradictory amplitudes")
    for order, row in zip((5, 7), rows):
        for label, value in zip(("viscous", "dilation", "nonlinear"), row):
            report(f"axial power {order} {label}", Interval(value, value), 11)
    print(
        "power five forces amplitude below 1 and power seven forces amplitude above 8"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--radius", type=Fraction, default=Fraction(3, 4))
    args = parser.parse_args()
    check(read_checkpoint(args.checkpoint), args.radius)


if __name__ == "__main__":
    main()
