"""Check the energy gap for the minimum-action order-seven phase twist."""

from fractions import Fraction as F
from math import comb
from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report

I = lambda a, b: Interval(F(a), F(b))
A = I("373.6372876181", "373.6372876182")
L = I("29.4061483923", "29.4061483924")
D = (I(".2249275125643", ".2249275125644"), I(".0398315993056", ".0398315993057"))
R = (I(".0047378307069", ".0047378307070"), I(".0015276128810", ".0015276128811"))
C = (I("-.0001415465838", "-.0001415465837"), I("-.0000900428364", "-.0000900428363"))
Q = (I("5.03479e-8", "5.03480e-8"), I("7.5808e-9", "7.5809e-9"))
G = (
    I("5.0890217881e-7", "5.0890217882e-7"),
    I("5.054482501e-8", "5.054482502e-8"),
    I("9.45030252e-9", "9.45030253e-9"),
)
W = (
    I("3.4519340317e-7", "3.4519340318e-7"),
    I("2.500496835e-8", "2.500496836e-8"),
    I("3.58350481e-9", "3.58350482e-9"),
)
assert all((a * c - b * b).low > 0 for a, b, c in (G, W))


def bilinear(matrix, v, w):
    a, b, c = matrix
    return (c * v[0] * w[0] - b * (v[0] * w[1] + v[1] * w[0]) + a * v[1] * w[1]) / (
        a * c - b * b
    )


E0 = I(".2341856507", ".2341856508")
q0 = tuple(d / A + c for d, c in zip(D, C))
q1 = tuple(r / A for r in R)
q = tuple(a + L * b for a, b in zip(q0, q1))
Ebase = E0 - bilinear(G, Q, Q)
Ecoef = (Ebase + bilinear(G, q0, q0), 2 * bilinear(G, q0, q1), bilinear(G, q1, q1))
Dcoef = (36 * bilinear(W, q0, q0), 72 * bilinear(W, q0, q1), 36 * bilinear(W, q1, q1))
P = (4 * Dcoef[0], 4 * Dcoef[1] - Ecoef[0], 4 * Dcoef[2] - Ecoef[1], -Ecoef[2])
report("dissipation bound from first moment", 36 * q[0] * q[0] / W[0], 10)
report("dissipation bound from both moments", 36 * bilinear(W, q, q), 10)
report(
    "kinetic energy mismatch lower bound",
    144 * bilinear(W, q, q) - L * (Ebase + bilinear(G, q, q)),
    10,
)
for i, item in enumerate(P):
    report(f"coefficient {i}", item, 12)


def bernstein_bounds(left, right):
    local_power = [
        sum(
            (comb(j, k) * left ** (j - k) * (right - left) ** k) * P[j]
            for j in range(k, 4)
        )
        for k in range(4)
    ]
    return [
        sum(F(comb(i, k), comb(3, k)) * local_power[k] for k in range(i + 1))
        for i in range(4)
    ]


for left, right in ((0, 20), (20, 400), (400, 418)):
    coefficients = bernstein_bounds(left, right)
    if min(x.low for x in coefficients) <= 0:
        raise ArithmeticError(f"energy gap is unverified over [{left}, {right}]")
    report(
        f"lower-bound Bernstein coefficient on [{left}, {right}]",
        Interval(min(x.low for x in coefficients), min(x.high for x in coefficients)),
        8,
    )
