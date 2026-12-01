"""Check integrated angular variance for a symmetric mean with horizontal waves."""

import argparse
from fractions import Fraction as F
from functools import cache
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report
from exact_profile_quadrature_nodes import PI, UNIT
from full_profile_residual import add, derivative, multiply, shift, times
from trace_profile_fit import read_checkpoint
from verify_meridional_angular_energy import half_gamma, rational_square_root

PI_INTERVAL = Interval(F(PI[0], UNIT), F(PI[1], UNIT))


@cache
def beta(exponent, power):
    first = F(power + 1, 2)
    a, i = half_gamma(first)
    b, j = half_gamma(exponent - first)
    c, k = half_gamma(exponent)
    if i + j - k not in (0, 2):
        raise ArithmeticError("expected a rational or pi beta moment")
    return a * b / (2 * c), (i + j - k) // 2


def differentiate(polynomial, direction):
    return derivative((polynomial, {}), 0, direction)[0]


def arctangent(tangent):
    if not 0 <= tangent < 1:
        raise ValueError("choose an axial height in [0, 1)")
    partial = F(0)
    power = tangent
    for index in range(2048):
        term = (-1) ** index * power / (2 * index + 1)
        if abs(term) < F(1, 1 << 310):
            return Interval(min(partial, partial + term), max(partial, partial + term))
        partial += term
        power *= tangent**2
    raise ArithmeticError("arctangent series failed to enclose the height")


class AxialHeight:
    def __init__(self, height):
        self.height = height
        self.cosine = 1 / rational_square_root(1 + height**2)
        self.sine = height * self.cosine
        self.arc = PI_INTERVAL / 2 - arctangent(height)

    @cache
    def trig_tail(self, sine_power, cosine_power):
        p, q = sine_power, cosine_power
        if p >= 2:
            a, b = self.trig_tail(p - 2, q)
            boundary = self.sine ** (p - 1) * self.cosine ** (q + 1)
            return ((p - 1) * a + boundary) / (p + q), (p - 1) * b / (p + q)
        if p == 1:
            return self.cosine ** (q + 1) / (q + 1), F(0)
        if q >= 2:
            a, b = self.trig_tail(0, q - 2)
            return ((q - 1) * a - self.sine * self.cosine ** (q - 1)) / q, (
                q - 1
            ) * b / q
        if q == 1:
            return 1 - self.sine, F(0)
        return F(0), F(1)

    def axial_tail(self, exponent, power):
        cosine_power = 2 * exponent - power - 2
        if cosine_power.denominator != 1 or cosine_power < 0:
            raise ValueError("expected an integrable trigonometric power")
        return self.trig_tail(power, int(cosine_power))

    def radial_slice(self, polynomial, weight=0):
        coefficients = [F(0), F(0)]
        for (exponent, r_power, z_power), value in polynomial.items():
            coefficient, has_pi = beta(exponent, r_power + weight)
            power = r_power + weight + 1 - 2 * exponent
            if power.denominator != 1:
                raise ValueError("expected an integral radial power at the height")
            coefficients[has_pi] += (
                value
                * self.height**z_power
                * self.cosine ** (-int(power))
                * coefficient
            )
        return coefficients[0] + PI_INTERVAL * coefficients[1]

    def area_above(self, polynomial, weight=0):
        coefficients = [[F(0), F(0)] for _ in range(2)]
        for (exponent, r_power, z_power), value in polynomial.items():
            factor, has_pi = beta(exponent, r_power + weight)
            axial_exponent = exponent - F(r_power + weight + 1, 2)
            a, b = self.axial_tail(axial_exponent, z_power)
            coefficients[has_pi][0] += factor * value * a
            coefficients[has_pi][1] += factor * value * b
        return self.combine(coefficients)

    def omitted_h_layer(self, h):
        coefficients = [[F(0), F(0)] for _ in range(2)]
        for (exponent, r_power, z_power), value in h.items():
            factor, has_pi = beta(exponent, r_power + 2)
            factor *= value
            axial_exponent = exponent - F(r_power + 3, 2)
            if 2 * axial_exponent == z_power:
                whole, axial_pi = beta(axial_exponent + 1, z_power)
                a, b = self.axial_tail(axial_exponent + 1, z_power)
                coefficients[has_pi][0] += factor * (
                    self.height * self.sine**z_power + z_power * a
                )
                coefficients[has_pi][1] += factor * z_power * b
                coefficients[has_pi + axial_pi][0] -= factor * z_power * whole
            else:
                whole, axial_pi = beta(axial_exponent, z_power)
                a, b = self.axial_tail(axial_exponent, z_power)
                coefficients[has_pi + axial_pi][0] += factor * whole
                coefficients[has_pi][0] -= factor * a
                coefficients[has_pi][1] -= factor * b
        return self.combine(coefficients)

    def combine(self, coefficients):
        return (
            coefficients[0][0]
            + coefficients[0][1] * self.arc
            + PI_INTERVAL * (coefficients[1][0] + coefficients[1][1] * self.arc)
        )


def renormalized_h_at_equator(h):
    coefficients = [F(0), F(0), F(0)]
    for (exponent, r_power, z_power), value in h.items():
        leading = 2 * exponent - r_power - z_power
        axial, i = beta(exponent, z_power)
        radial_exponent = exponent - F(z_power + 1, 2)
        if leading == 3:
            radial, j = beta(radial_exponent + 1, r_power + 2)
            radial *= -(r_power + 2)
        elif leading > 4:
            radial, j = beta(radial_exponent, r_power + 2)
        else:
            raise ValueError(
                f"unsupported meridional vorticity tail of degree {leading}"
            )
        coefficients[i + j] += value * axial * radial
    return (
        coefficients[0]
        + coefficients[1] * PI_INTERVAL
        + coefficients[2] * PI_INTERVAL * PI_INTERVAL
    )


def mean_coefficients(mean, heights):
    if any(part[1] for part in mean):
        raise ValueError("the mean must be real")
    radial, swirl, vertical = (part[0] for part in mean)
    h = shift(
        add(
            differentiate(radial, "vertical"),
            times(-1, differentiate(vertical, "radial")),
        ),
        r_power=-1,
    )
    if any(z_power % 2 == 0 for _, _, z_power in h):
        raise ValueError(
            "the lifted meridional vorticity must be odd across the equator"
        )
    hz = differentiate(h, "vertical")
    rh, zh, ff = multiply(radial, h), multiply(vertical, h), multiply(swirl, swirl)
    equatorial_h = renormalized_h_at_equator(h)
    for height in heights:
        line = AxialHeight(height)
        viscous = -line.area_above(h) - line.radial_slice(hz, 2)
        dilation = (
            equatorial_h - line.omitted_h_layer(h) + height * line.radial_slice(h, 2)
        ) / 2
        nonlinear = (
            line.area_above(rh, 1) + line.radial_slice(zh, 2) - line.radial_slice(ff)
        )
        yield viscous, dilation, nonlinear


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--amplitude", type=F, default=F(40))
    parser.add_argument("--squared-length", type=F, default=F("440.6444141"))
    parser.add_argument("--height", type=F, action="append")
    args = parser.parse_args()
    if min(args.amplitude, args.squared_length) <= 0:
        parser.error("amplitude and squared length must be positive")
    mean = read_checkpoint(args.checkpoint)[0, 0]
    heights = args.height or [F(0), F(3, 4)]
    for height, (viscous, dilation, nonlinear) in zip(
        heights, mean_coefficients(mean, heights)
    ):
        variance = (
            viscous + args.squared_length * dilation
        ) / args.amplitude + nonlinear
        for name, value in (
            ("viscous", viscous),
            ("dilation", dilation),
            ("nonlinear", nonlinear),
            ("required integrated angular variance", variance),
        ):
            report(f"height {height} {name}", value, 9)


if __name__ == "__main__":
    main()
