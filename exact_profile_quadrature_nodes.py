"""Rational certificates for Legendre-measure cosine nodes and weighted radial nodes."""

from fractions import Fraction
from functools import cache
from math import factorial, isqrt

BITS = 320
UNIT = 1 << BITS


def enclosing(value):
    q = Fraction(value) * UNIT
    return q.numerator // q.denominator, -((-q.numerator) // q.denominator)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    products = [x * y for x in a for y in b]
    return min(products) // UNIT, -((-max(products)) // UNIT)


def scaled(a, num, den=1):
    products = [x * num for x in a]
    return min(products) // den, -((-max(products)) // den)


def sqrt_interval(a):
    if a[1] < 0:
        raise ValueError("square root of a negative interval")
    endpoint = a[1] * UNIT
    upper = isqrt(endpoint)
    return isqrt(max(0, a[0]) * UNIT), upper + (upper * upper != endpoint)


def power(a, n):
    acc = enclosing(1)
    while n:
        if n % 2:
            acc = mul(acc, a)
        n //= 2
        if n:
            a = mul(a, a)
    return acc


def arctan_inverse(q):
    value = Fraction(0)
    sign = 1
    power = q
    for k in range(BITS):
        term = Fraction(sign, (2 * k + 1) * power)
        if abs(term) * UNIT < Fraction(1, 128):
            return (
                enclosing(min(value, value + term))[0],
                enclosing(max(value, value + term))[1],
            )
        value += term
        sign = -sign
        power *= q * q
    raise ArithmeticError("arctangent tolerance was not attained")


PI = add(scaled(arctan_inverse(5), 16), scaled(arctan_inverse(239), -4))


@cache
def cosine(j, n):
    j %= 2 * n
    if j > n:
        return cosine(2 * n - j, n)
    if j == 0 or j == n or 2 * j == n:
        return enclosing(1 if j == 0 else -1 if j == n else 0)
    angle = scaled(PI, j, n)
    square = mul(angle, angle)
    term = value = enclosing(1)
    for k in range(1, BITS):
        term = scaled(mul(square, term), -1, 2 * k * (2 * k - 1))
        # Beyond this point the exact alternating terms decrease in modulus.
        if k >= 4 and max(abs(x) for x in term) <= 8:
            return value[0] - 8, value[1] + 8
        value = add(value, term)
    raise ArithmeticError("cosine tolerance was not attained")


def angular_nodes(n):
    if n < 2:
        raise ValueError("at least two angular intervals required")
    nodes = []
    for j in range(n + 1):
        raw = enclosing(1)
        for k in range(2, n + 1, 2):
            # Chebyshev moment, with half weights at k=0 and k=n.
            raw = add(raw, scaled(cosine(j * k, n), -1 if k == n else -2, k * k - 1))
        weight = scaled(raw, 1 if j in (0, n) else 2, n)
        node = cosine(j, n)
        nodes.append(
            (node, sqrt_interval(add(enclosing(1), neg(mul(node, node)))), weight)
        )
    return nodes


def radial_nodes(n):
    if n < 2 or n % 2:
        raise ValueError("radial Gauss node count must be positive and even")
    nodes = []
    for j in range(1, n // 2 + 1):
        node = cosine(j, n + 1)
        sine_sq = add(enclosing(1), neg(mul(node, node)))
        nodes.append((node, sqrt_interval(sine_sq), scaled(mul(PI, sine_sq), 1, n + 1)))
    return nodes


def integrate_power(nodes, n):
    total = enclosing(0)
    for node, _, weight in nodes:
        total = add(total, mul(power(node, n), weight))
    return total


def subset(inner, outer):
    return outer[0] <= inner[0] and inner[1] <= outer[1]


if __name__ == "__main__":
    angles = angular_nodes(72)
    radius = radial_nodes(124)
    for n in range(73):
        exact = enclosing(Fraction(2, n + 1) if n % 2 == 0 else 0)
        assert subset(exact, integrate_power(angles, n)), n
    for k in range(35):
        exact = scaled(
            PI, factorial(2 * k), 4 ** (k + 1) * factorial(k) * factorial(k + 1)
        )
        result = integrate_power(radius, 2 * k)
        assert result[0] <= exact[1] and exact[0] <= result[1], k
    largest = max(r[2][1] - r[2][0] for r in radius + angles)
    print(
        "checked cosine quadrature powers and radial beta moments",
        BITS,
        "bits",
        "largest weight enclosure width in units",
        largest,
        flush=True,
    )
