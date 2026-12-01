"""Recover exact wild-layer masses of 234446.a1 at 3, 11, and 13.

The numerical step uses directed integer or rational enclosures. The period
lattice and ordinary interpolation used to interpret it are in the research note.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, comb, floor, gcd, isqrt, lcm

from mellin_signs_234446 import (
    CONDUCTOR, SCALE, alpha_bounds, arctan_bounds, ceil_div, exp_bounds,
    first_coefficients, prime_coefficient, verify_bad_primes,
)


PRIME_CUTOFFS = ((11, 165_000), (13, 220_000))
SUPERSINGULAR_CUTOFFS = (
    (1, 14_000), (2, 37_000), (3, 106_000), (4, 318_000), (5, 920_000), (6, 2_760_000),
)
CUTOFF = max(cutoff for _, cutoff in PRIME_CUTOFFS + SUPERSINGULAR_CUTOFFS)
SHORT_POINTS = ((15, 40), (19, 4), (23, 16), (31, 88))
SMALL_PRIMES = tuple(
    p for p in range(2, isqrt(CUTOFF + 2 * isqrt(CUTOFF) + 10) + 1)
    if all(p % d for d in range(2, isqrt(p) + 1))
)


def add(left, right, p):
    if left is None or right is None:
        return right if left is None else left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % p == 0:
            return None
        slope = (3 * x * x - 1267) * pow(2 * y % p, -1, p) % p
    else:
        slope = (v - y) * pow((u - x) % p, -1, p) % p
    new_x = (slope * slope - x - u) % p
    return new_x, (slope * (x - new_x) - y) % p


def mul(n, point, p):
    result = None
    while n:
        if n & 1:
            result = add(result, point, p)
        point = add(point, point, p)
        n >>= 1
    return result


def minus(point, p):
    return None if point is None else (point[0], -point[1] % p)


def order_from_interval(point, lo, hi, p):
    width = isqrt(hi - lo) + 1
    babies = {}
    at = None
    for i in range(width):
        if at in babies:
            return i - babies[at]
        babies[at] = i
        at = add(at, point, p)
    step = minus(at, p)
    target = minus(mul(lo, point, p), p)
    for j in range((hi - lo) // width + 1):
        if target in babies:
            multiple = lo + j * width + babies[target]
            if multiple <= hi:
                break
        target = add(target, step, p)
    else:
        raise ArithmeticError(f"no Hasse-interval multiple at {p}")

    order = remaining = multiple
    for ell in SMALL_PRIMES:
        if ell * ell > remaining:
            break
        if remaining % ell == 0:
            while remaining % ell == 0:
                remaining //= ell
            while order % ell == 0 and mul(order // ell, point, p) is None:
                order //= ell
    if remaining > 1 and order % remaining == 0 and mul(order // remaining, point, p) is None:
        order //= remaining
    return order


def fast_trace(p):
    """Use Hasse's interval and exact subgroup orders, with a direct-count fallback."""
    if p < 7 or CONDUCTOR % p == 0:
        return prime_coefficient(p)
    radius = isqrt(4 * p)
    lo, hi = p + 1 - radius, p + 1 + radius
    divisor = 1
    for x, y in SHORT_POINTS:
        point = x % p, y % p
        divisor = lcm(divisor, order_from_interval(point, lo, hi, p))
        first, last = ceil_div(lo, divisor), hi // divisor
        if first == last:
            return p + 1 - first * divisor
        if first > last:
            raise ArithmeticError(f"inconsistent subgroup orders at {p}")
    return prime_coefficient(p)


def pi_bounds():
    a0, a1 = arctan_bounds(5, 24)
    b0, b1 = arctan_bounds(239, 24)
    return 16 * a0 - 4 * b1, 16 * a1 - 4 * b0


def sqrt_bounds(lo, hi):
    return Q(isqrt(floor(lo * SCALE**2)), SCALE), Q(isqrt(floor(hi * SCALE**2)) + 1, SCALE)


def cubic_root_interval(lo, hi):
    def curve(x):
        return x**3 - 1267 * x + 17230

    lo, hi = Q(lo), Q(hi)
    start_positive = curve(lo) > 0
    if start_positive == (curve(hi) > 0):
        raise ArithmeticError("bad cubic-root bracket")
    for _ in range(56):
        midpoint = (lo + hi) / 2
        if (curve(midpoint) > 0) == start_positive:
            lo = midpoint
        else:
            hi = midpoint
    return lo, hi


def real_period_bounds():
    low_root = cubic_root_interval(-42, -40)
    middle_root = cubic_root_interval(18, 20)
    upper_root = cubic_root_interval(20, 24)

    def difference_root(other):
        return sqrt_bounds(upper_root[0] - other[1], upper_root[1] - other[0])

    a, b = difference_root(low_root), difference_root(middle_root)
    for _ in range(16):
        a, b = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2), sqrt_bounds(a[0] * b[0], a[1] * b[1])
    pi0, pi1 = pi_bounds()
    return 2 * pi0 / a[1], 2 * pi1 / b[0]


def cosine_bounds(x):
    """Enclose cos(x) for 0 <= x <= pi by consecutive Taylor partial sums."""
    partial = term = Q(1)
    for k in range(1, 23):
        term *= -x*x / ((2*k - 1) * (2*k))
        partial += term
    next_partial = partial - term*x*x / (45 * 46)
    return min(partial, next_partial), max(partial, next_partial)


def packet_certificate(coefficients, p, depth=1):
    wild_degree = p**depth
    modulus = p * wild_degree
    wild_exponents = {pow(p + 1, (p - 1) * j, modulus): j for j in range(wild_degree)}
    alpha0, alpha1 = alpha_bounds()
    q0 = floor(SCALE / exp_bounds(alpha1 / modulus)[1])
    q1 = ceil(SCALE / exp_bounds(alpha0 / modulus)[0])
    powers = (SCALE, SCALE)
    lows = [0] * modulus
    highs = [0] * modulus
    for n, coefficient in enumerate(coefficients[1:], 1):
        powers = powers[0] * q0 // SCALE, ceil_div(powers[1] * q1, SCALE)
        lo, hi = powers if coefficient >= 0 else powers[::-1]
        r = n % modulus
        lows[r] += coefficient * lo // n
        highs[r] += ceil_div(coefficient * hi, n)

    # |a_n/n| <= d(n)/sqrt(n) <= 2. There are two geometric tails.
    error = ceil_div(4 * powers[1] * q1, SCALE - q1)
    pi0, pi1 = pi_bounds()
    if 2 * (modulus // 2) * pi1 > modulus * pi0:
        raise ArithmeticError("the cosine angles are not enclosed in [0, pi]")
    cosines = []
    for r in range(modulus):
        k = min(r, modulus - r)
        cosines.append((floor(SCALE * cosine_bounds(2 * k * pi1 / modulus)[0]),
                        ceil(SCALE * cosine_bounds(2 * k * pi0 / modulus)[1])))

    period = real_period_bounds()
    masses = [0] * wild_degree
    max_width = Q(0)
    for a in range(1, modulus):
        if gcd(a, modulus) != 1:
            continue
        c = -pow(a * CONDUCTOR, -1, modulus) % modulus
        lo, hi = -error, error
        for r in range(modulus):
            w0, w1 = cosines[a * r % modulus]
            v0, v1 = cosines[c * r % modulus]
            candidates = [value * weight for value in (lows[r], highs[r])
                          for weight in (w0 + v0, w1 + v1)]
            lo += min(candidates) // SCALE
            hi += ceil_div(max(candidates), SCALE)
        normalized = [Q(2 * endpoint, SCALE) / omega for endpoint in (lo, hi) for omega in period]
        lower, upper = min(normalized), max(normalized)
        if ceil(lower) != floor(upper):
            raise ArithmeticError(f"could not isolate the integral period multiple at {a}/{modulus}")
        max_width = max(max_width, upper - lower)
        exponent = wild_exponents[pow(a, p - 1, modulus)]
        masses[exponent] += ceil(lower)
    return masses, max_width


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--supersingular", action="store_true", help="replay the wild layers at 3")
    parser.add_argument("--through-depth", type=int, choices=(4, 5, 6), default=4,
                        help="last layer of the supersingular replay")
    args = parser.parse_args()
    verify_bad_primes()
    if any(y * y != x**3 - 1267 * x + 17230 for x, y in SHORT_POINTS):
        raise ArithmeticError("invalid point in the finite-field order search")
    if first_coefficients(6000, fast_trace) != first_coefficients(6000):
        raise ArithmeticError("independent small-coefficient comparison failed")
    if args.supersingular:
        cutoffs = SUPERSINGULAR_CUTOFFS[:args.through_depth]
        coefficients = first_coefficients(cutoffs[-1][1], fast_trace)
        expected = (None, None, (14, 1), (32, 2), (68, 2), (194, 1))
        for (depth, cutoff), first in zip(cutoffs, expected[:args.through_depth], strict=True):
            masses, width = packet_certificate(coefficients[:cutoff + 1], 3, depth)
            last_order = first[0] if first else 4
            moments = [sum(mass * comb(j, k) for j, mass in enumerate(masses))
                       for k in range(last_order + 1)]
            initial_term = next(((k, value % 3) for k, value in enumerate(moments) if value % 3), None)
            print(f"Projected masses at 3 at depth {depth} in half-period units:", masses)
            print("First nonzero Taylor coefficient modulo 3:", initial_term)
            print("Exact Taylor coefficients through degree 4:", moments[:5])
            print("Maximum normalized interval width, rounded:", float(width))
            if initial_term != first or (first is None and any(masses)):
                raise ArithmeticError(f"unexpected supersingular packet at depth {depth}")
    else:
        coefficients = first_coefficients(PRIME_CUTOFFS[-1][1], fast_trace)
        for p, cutoff in PRIME_CUTOFFS:
            masses, width = packet_certificate(coefficients[:cutoff + 1], p)
            moments = [sum(mass * comb(j, k) for j, mass in enumerate(masses)) for k in range(5)]
            print(f"Projected masses at {p} in half-period units:", masses)
            print(f"Taylor coefficients through degree 4 modulo {p}:", [value % p for value in moments])
            print("Maximum normalized interval width, rounded:", float(width))
            if moments[0] != 0 or any(value % p for value in moments[1:4]) or moments[4] % p == 0:
                raise ArithmeticError(f"the packet at {p} did not certify ordinary lambda invariant four")
