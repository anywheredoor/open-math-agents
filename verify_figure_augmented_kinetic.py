"""Verify a kinetic-energy balance bracket for the four-moment wave augmentation."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache

from corrected_axisymmetric_seed import Interval, interval
from exact_mean_swirl_balance import report
from verify_horizontal_wave_variance import PI_INTERVAL, beta


def I(a, b):
    return Interval(F(a), F(b))


def add(*terms):
    p = defaultdict(F)
    for q in terms:
        for k, c in q.items():
            p[k] += c
    return {k: c for k, c in p.items() if c}


def times(c, p):
    return {k: c * v for k, v in p.items() if c * v}


def shift(p, power):
    return {(k + power, b): v for (k, b), v in p.items()}


def multiply(a, b):
    out = defaultdict(F)
    for (k, d), v in a.items():
        for (l, e), w in b.items():
            out[k + l, d + e] += v * w
    return {k: c for k, c in out.items() if c}


def derivative(p):
    result = defaultdict(F)
    for (k, b), v in p.items():
        if k:
            result[k - 1, b] += k * v
        if b:
            result[k + 1, b + 1] += -2 * b * v
    return {k: c for k, c in result.items() if c}


@cache
def moment(exponent, power):
    c, pi = beta(F(exponent), power)
    return c * (PI_INTERVAL if pi else 1)


def integrate(p, radial_power=0, whole=False):
    val = interval(0)
    for (k, b), c in p.items():
        if whole and k % 2:
            continue
        val += c * moment(b, k + radial_power) * (2 if whole else 1)
    return val


def norm(p, radial_power=0, whole=False):
    return integrate(multiply(p, p), radial_power, whole)


def vertical_envelope(width, upper, power=24):
    center = F(3, 4)
    if upper:
        z = {(0, 0): center, (1, 0): width}
        translated = {(0, 0): 2 * center, (1, 0): width}
        flank = {(0, 0): F(1), (1, 0): -3 * width / center}
        p = times(
            1 / (4 * center**4),
            multiply(multiply(z, z), multiply(multiply(translated, translated), flank)),
        )
    else:
        flank = {(0, 0): F(1), (2, 0): -((width / center) ** 2)}
        p = multiply(flank, flank)
    g = {(k, b + power): c for (k, b), c in p.items()}
    gp = derivative(g)
    return (
        width * norm(g, whole=True),
        norm(gp, whole=True) / width,
        norm(derivative(gp), whole=True) / width**3,
    )


def horizontal_radial(k, b, radius, m=19):
    a = {(k, b): F(2**b)}
    rot = times(m, shift(a, -1))
    ar = derivative(a)
    energy = norm(rot, 1) + norm(ar, 1)
    dissipation = (
        norm(derivative(rot), 1)
        + norm(derivative(ar), 1)
        + norm(add(ar, times(-m, rot)), -1)
        + norm(add(rot, times(-m, ar)), -1)
    ) / radius**2
    return energy, dissipation


broad = horizontal_radial(19, 14, F(1, 2))
narrow = horizontal_radial(801, 801, F(1))
axial_radial = {(20, 26): F(1)}
a = axial_radial
ar = derivative(a)
m = 19
axial_energy = (norm(shift(a, -1), 1) * m * m, norm(a, 1))
axial_dissipation = (
    m * m * norm(derivative(shift(a, -1)), 1) + m**4 * norm(a, -3),
    norm(ar, 1) + (2 * m * m + 1) * norm(a, -1),
    norm(a, 1),
)
base_E = I("10059.7494378535", "10059.7494378536")
base_D = I("328906.9023777518", "328906.9023777519")
x_b = I(".1396906", ".13969061")
x_n = I("87.17527730", "87.17527731")
x_up = I(".89772007", ".89772008")
x_ax = I("1154.38674274", "1154.38674276") / (2 * m * m * moment(52, 38))
L = F("440.6444141")


@cache
def gap_term(width, group):
    z, z1, z2 = vertical_envelope(width, group != "equator")
    if group == "equator":
        re = x_b * broad[0] + x_n * narrow[0]
        rd = x_b * broad[1] + x_n * narrow[1]
        e = re * z
        d = rd * z + re * z1
    elif group == "upper radial":
        e = 2 * x_up * broad[0] * z
        d = 2 * x_up * (broad[1] * z + broad[0] * z1)
    else:
        e = 2 * x_ax * (axial_energy[0] * z + axial_energy[1] * z1)
        d = (
            2
            * x_ax
            * (
                axial_dissipation[0] * z
                + axial_dissipation[1] * z1
                + axial_dissipation[2] * z2
            )
        )
    return interval(4) / PI_INTERVAL * (4 * d - L * e)


def main():
    fixed = (
        4 * base_D
        - L * base_E
        + gap_term(F(1, 5), "upper radial")
        + gap_term(F(9, 20), "upper axial")
    )
    lo, hi = F(1, 32), F(3, 20)
    if (fixed + gap_term(lo, "equator")).low <= 0 or (
        fixed + gap_term(hi, "equator")
    ).high >= 0:
        raise ArithmeticError("the width bracket does not have opposite kinetic signs")
    for _ in range(24):
        mid = (lo + hi) / 2
        value = fixed + gap_term(mid, "equator")
        if value.low > 0:
            lo = mid
        elif value.high < 0:
            hi = mid
        else:
            break
    print("one kinetic-balance width bracket", float(lo), float(hi))
    report("positive lower-end gap", fixed + gap_term(lo, "equator"), 7)
    report("negative upper-end gap", fixed + gap_term(hi, "equator"), 7)


if __name__ == "__main__":
    main()
