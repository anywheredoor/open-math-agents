"""Directed central-value enclosures for three quadratic twists of 234446.a1."""

from fractions import Fraction
from math import ceil, floor

from mellin_signs_234446 import SCALE, alpha_bounds, ceil_div, exp_bounds, first_coefficients
from ordinary_packet_234446 import fast_trace


CONDUCTORS = (3, 13, 39)


def quadratic_table(p: int) -> tuple[int, ...]:
    return tuple(0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)
                 for x in range(p))


def central_interval(modulus: int, coefficients: list[int]) -> tuple[Fraction, Fraction]:
    """For sign +1 and primitive odd fundamental discriminant of absolute value modulus."""
    a, b = alpha_bounds()
    assert a > Fraction(1, 80)
    qlo = floor(SCALE / exp_bounds(b / modulus)[1])
    qhi = ceil(SCALE / exp_bounds(a / modulus)[0])
    plo = phi = SCALE
    lo = hi = 0
    tables = tuple(quadratic_table(p) for p in (3, 13) if modulus % p == 0)
    for n in range(1, 22 * 80 * modulus + 1):
        plo = plo * qlo // SCALE
        phi = ceil_div(phi * qhi, SCALE)
        c = 2 * coefficients[n]
        for table in tables:
            c *= table[n % len(table)]
        if c >= 0:
            lo += c * plo // n
            hi += ceil_div(c * phi, n)
        else:
            lo += c * phi // n
            hi += ceil_div(c * plo, n)
    # The Hasse bound gives |a_n| <= 2n and e^{-22} < (3/8)^22.
    tail = 4 * (1 + 80 * modulus) * Fraction(3, 8)**22
    return Fraction(lo, SCALE) - tail, Fraction(hi, SCALE) + tail


if __name__ == "__main__":
    coefficients = first_coefficients(22 * 80 * max(CONDUCTORS), fast_trace)
    for modulus in CONDUCTORS:
        lo, hi = central_interval(modulus, coefficients)
        low, high = floor(100_000 * lo), ceil(100_000 * hi)
        print(f"absolute discriminant {modulus}: [{low},{high}]/100000", flush=True)
        assert low > 0 or high < 0
