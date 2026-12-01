"""Certify signs of the Mellin kernel for the rational elliptic curve 234446.a1.

The curve has coefficients [1, -1, 0, -79, 289] and conductor 234446.
The Fourier coefficients are exact. All rounding is directed and integer or
rational arithmetic. The proof of the tail bound uses |a_n| <= n².
"""

from fractions import Fraction
from math import ceil, factorial, floor, gcd, isqrt


CONDUCTOR = 234446
CUTOFF = 6000
SCALE = 2**80


def arctan_bounds(inverse, terms):
    """Bound arctan(1/inverse) by two consecutive alternating partial sums."""
    partial = sum(
        Fraction((-1) ** k, (2 * k + 1) * inverse ** (2 * k + 1))
        for k in range(terms)
    )
    next_partial = partial + Fraction((-1) ** terms, (2 * terms + 1) * inverse ** (2 * terms + 1))
    return min(partial, next_partial), max(partial, next_partial)


def alpha_bounds():
    atan5_low, atan5_high = arctan_bounds(5, 24)
    atan239_low, atan239_high = arctan_bounds(239, 24)
    pi_low = 16 * atan5_low - 4 * atan239_high
    pi_high = 16 * atan5_high - 4 * atan239_low
    root = isqrt(CONDUCTOR * SCALE**2)
    return Fraction(2 * SCALE, root + 1) * pi_low, Fraction(2 * SCALE, root) * pi_high


def exp_bounds(value):
    """Bound exp(value) by a positive Taylor sum and a geometric tail."""
    if not 0 <= value <= 1:
        raise ValueError("the geometric Taylor bound requires 0 <= value <= 1")
    partial = sum(value**k / factorial(k) for k in range(30))
    omitted = value**30 / factorial(30)
    return partial, partial + omitted / (1 - value / 31)


def prime_coefficient(p):
    if p == 2:
        affine_count = sum(
            (y * y + x * y - (x**3 - x**2 - 79 * x + 289)) % p == 0
            for x in range(p) for y in range(p)
        )
    else:
        square_counts = [0] * p
        for y in range(p):
            square_counts[y * y % p] += 1
        affine_count = sum(
            square_counts[(4 * (x**3 - x**2 - 79 * x + 289) + x * x) % p]
            for x in range(p)
        )
    return p - affine_count


def verify_bad_primes():
    a1, a2, a3, a4, a6 = 1, -1, 0, -79, 289
    b2 = a1**2 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    delta = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    c4 = b2**2 - 24 * b4
    p = CONDUCTOR // 2
    if any(p % divisor == 0 for divisor in range(2, isqrt(p) + 1)):
        raise ArithmeticError("the second bad prime is not prime")
    if delta != 4 * p or gcd(c4, delta) != 1:
        raise ArithmeticError("unexpected discriminant or nonmultiplicative reduction")
    # The model is minimal since its discriminant valuations are below 12.
    # Both bad places are multiplicative, so the conductor is their product.
    a2_bad, ap_bad = prime_coefficient(2), prime_coefficient(p)
    if (a2_bad, ap_bad) != (-1, 1):
        raise ArithmeticError("unexpected multiplicative coefficients")
    print(f"discriminant {delta}, conductor {CONDUCTOR}, root number {-a2_bad * ap_bad:+}")


def first_coefficients(limit, count_trace=prime_coefficient):
    smallest_prime = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if smallest_prime[p] == p:
            for n in range(p * p, limit + 1, p):
                if smallest_prime[n] == n:
                    smallest_prime[n] = p

    coefficients = [0] * (limit + 1)
    coefficients[1] = 1
    for n in range(2, limit + 1):
        p = smallest_prime[n]
        if n == p:
            coefficients[p] = count_trace(p)
        else:
            m = n // p
            coefficients[n] = coefficients[p] * coefficients[m]
            if CONDUCTOR % p != 0 and m % p == 0:
                coefficients[n] -= p * coefficients[m // p]
    return coefficients


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def polynomial_bounds(coefficients, q_lower, q_upper, scale=SCALE):
    """Outward-rounded Horner enclosure on [q_lower/scale, q_upper/scale]."""
    lower = upper = 0
    for coefficient in reversed(coefficients):
        lower_product = lower * (q_lower if lower >= 0 else q_upper)
        upper_product = upper * (q_upper if upper >= 0 else q_lower)
        lower = coefficient * scale + lower_product // scale
        upper = coefficient * scale + ceil_div(upper_product, scale)
    return lower, upper


def kernel_bounds(t, coefficients, upper_t=None):
    """Enclose the modular kernel on the specified interval, or at one point."""
    if upper_t is None:
        upper_t = t
    if not 0 < t <= upper_t:
        raise ValueError("invalid positive interval for the modular kernel")
    alpha_low, alpha_high = alpha_bounds()
    q_low = 1 / exp_bounds(alpha_high * upper_t)[1]
    q_high = 1 / exp_bounds(alpha_low * t)[0]
    q_lower_fixed = floor(q_low * SCALE)
    q_upper_fixed = ceil(q_high * SCALE)

    lower, upper = polynomial_bounds(coefficients, q_lower_fixed, q_upper_fixed)
    q = Fraction(q_upper_fixed, SCALE)
    start = len(coefficients)
    ratio = q * Fraction((start + 1) ** 2, start**2)
    if not ratio < 1:
        raise ValueError("the tail majorant is not decreasing at this cutoff")
    tail = start**2 * q**start / (1 - ratio)
    tail_fixed = ceil(tail * SCALE)
    return Fraction(lower - tail_fixed, SCALE), Fraction(upper + tail_fixed, SCALE)


def uniform_tail(q, power, first, exponent):
    """Bound sum_{n>=first} n^power q^(n-first+exponent)."""
    ratio = q * Fraction(first + 1, first)**power
    if not ratio < 1:
        raise ValueError("the tail majorant is not decreasing at this cutoff")
    return ceil(SCALE * first**power * q**exponent / (1 - ratio))


def certify_sign(coefficients, lower, upper, error, sign):
    intervals = [(lower, upper)]
    count = 0
    while intervals:
        left, right = intervals.pop()
        value_low, value_high = polynomial_bounds(coefficients, left, right)
        if (value_low > error if sign == 1 else value_high < -error):
            count += 1
            continue
        middle = (left + right) // 2
        if middle == left:
            raise ArithmeticError("the sign cannot be certified at fixed-point resolution")
        intervals.extend([(left, middle), (middle, right)])
    return count


def certify_exactly_two_zeros(coefficients):
    """Cover the real q-interval with signed values or signed derivatives."""
    # F(q) = q H(q), so their positive real zeros agree. A signed derivative
    # gives at most one zero in each transition interval. The adjacent value
    # enclosures have opposite signs and give existence by continuity.
    polynomial = coefficients[1:]
    derivative = [degree * coefficient for degree, coefficient in enumerate(polynomial) if degree]
    first = len(coefficients)
    alpha_low, alpha_high = alpha_bounds()
    q_at_one_low = floor(SCALE / exp_bounds(alpha_high)[1])
    q_at_one_high = ceil(SCALE / exp_bounds(alpha_low)[0])
    borders = [0] + [numerator * SCALE // 256 for numerator in (103, 111, 240, 244)]
    if borders[-1] >= q_at_one_low:
        raise ArithmeticError("a transition lies outside the Mellin integration interval")
    borders.append(q_at_one_high)
    q = Fraction(q_at_one_high, SCALE)
    tail = uniform_tail(q, 2, first, first - 1)
    derivative_tail = uniform_tail(q, 3, first, first - 2)
    for index, (left, right) in enumerate(zip(borders, borders[1:])):
        use_derivative = index in (1, 3)
        sign = -1 if index in (1, 2) else 1
        count = certify_sign(derivative if use_derivative else polynomial, left, right,
                             derivative_tail if use_derivative else tail, sign)
        print(f"q region {index + 1}: {count} enclosures for {'H derivative' if use_derivative else 'H'}, sign {sign:+}")


def main():
    verify_bad_primes()
    coefficients = first_coefficients(CUTOFF)
    for t, sign in ((4, 1), (5, -1), (65, -1), (70, 1)):
        lower, upper = kernel_bounds(t, coefficients)
        if not (lower > 0 if sign == 1 else upper < 0):
            raise ArithmeticError(f"the enclosure does not establish the expected sign at t={t}")
        units = 10**9
        lo = floor(lower * units)
        hi = ceil(upper * units)
        print(f"t={t:2}  F(t) in [{lo}/{units}, {hi}/{units}]")
    certify_exactly_two_zeros(coefficients)


if __name__ == "__main__":
    main()
