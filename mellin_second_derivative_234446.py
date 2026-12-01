"""Enclose the second completed derivative of 234446.a1 by strip quadrature.

The analytic error bounds are derived in .oma/mellin-independent-quadrature.md.
All retained nodes are evaluated with directed integer or rational arithmetic.
"""

from argparse import ArgumentParser
from fractions import Fraction
from math import ceil, factorial, floor, isqrt

from mellin_signs_234446 import CONDUCTOR, arctan_bounds, ceil_div, first_coefficients, polynomial_bounds


SCALE = 2**192
STEPS_PER_UNIT = 20
LAST_NODE = 180
CUTOFF = 8000


def fixed_interval(lower, upper, scale=SCALE):
    return floor(lower * scale), ceil(upper * scale)


def product_nonnegative(a, b, scale=SCALE):
    return a[0] * b[0] // scale, ceil_div(a[1] * b[1], scale)


def inverse_positive(a, scale=SCALE):
    return scale**2 // a[1], ceil_div(scale**2, a[0])


def alpha_interval(scale=SCALE, terms=50):
    low5, high5 = arctan_bounds(5, terms)
    low239, high239 = arctan_bounds(239, terms)
    pi_low, pi_high = 16 * low5 - 4 * high239, 16 * high5 - 4 * low239
    root = isqrt(CONDUCTOR * scale**2)
    lower = pi_low * Fraction(2 * scale, root + 1)
    upper = pi_high * Fraction(2 * scale, root)
    if not Fraction(1, 80) < lower <= upper < Fraction(1, 70):
        raise ArithmeticError("alpha fell outside the bounds used in the analytic estimates")
    return fixed_interval(lower, upper, scale)


def small_exp(x, scale=SCALE, terms=64):
    """Enclose exp(x) where x is enclosed by fixed integers in [0, scale]."""
    if not 0 <= x[0] <= x[1] <= scale:
        raise ValueError("Taylor enclosure requires 0 <= x <= 1")
    term_low = term_high = sum_low = sum_high = scale
    for k in range(1, terms):
        term_low = term_low * x[0] // (k * scale)
        term_high = ceil_div(term_high * x[1], k * scale)
        sum_low += term_low
        sum_high += term_high
    tail = ceil_div((terms + 1) * scale, terms * factorial(terms))
    return sum_low, sum_high + tail


def negative_exp(x, scale=SCALE, terms=64):
    """Enclose exp(-x) for nonnegative x by halving and squaring."""
    halvings = 0
    while x[1] > scale:
        x = x[0] // 2, ceil_div(x[1], 2)
        halvings += 1
    result = inverse_positive(small_exp(x, scale, terms), scale)
    for _ in range(halvings):
        result = product_nonnegative(result, result, scale)
    return result


def second_derivative_interval():
    coefficients = first_coefficients(CUTOFF)
    alpha = alpha_interval()
    h = Fraction(1, STEPS_PER_UNIT)
    step = small_exp(fixed_interval(h, h))
    t = SCALE, SCALE
    sum_low = sum_high = 0
    for k in range(1, LAST_NODE + 1):
        t = product_nonnegative(t, step)
        q_low, q_high = negative_exp(product_nonnegative(alpha, t))
        f_low, f_high = polynomial_bounds(coefficients, q_low, q_high, scale=SCALE)
        product_low = t[1 if f_low < 0 else 0] * f_low // SCALE
        product_high = ceil_div(t[0 if f_high < 0 else 1] * f_high, SCALE)
        sum_low += k * k * product_low
        sum_high += k * k * product_high

    # Evenness doubles the positive nodes. Each summand is weighted by h³ k².
    weight = 2 * h**3 / SCALE
    error = Fraction(4, 10**34) + Fraction(8, 10**34) + Fraction(3, 10**29)
    return weight * sum_low - error, weight * sum_high + error


def block_polynomial_bounds(coefficients, count, q, scale):
    block_size = max(1, isqrt(count))
    powers = [(scale, scale)]
    for _ in range(block_size):
        powers.append(product_nonnegative(powers[-1], q, scale))
    base_low, base_high = powers[-1]
    lower = upper = 0
    last_block = (count - 1) // block_size * block_size
    for start in range(last_block, -1, -block_size):
        lower = lower * (base_low if lower >= 0 else base_high) // scale
        upper = ceil_div(upper * (base_high if upper >= 0 else base_low), scale)
        for coefficient, (a, b) in zip(coefficients[start:min(count, start + block_size)], powers):
            if coefficient >= 0:
                lower += coefficient * a
                upper += coefficient * b
            else:
                lower += coefficient * b
                upper += coefficient * a
    return lower, upper


def scaled_second_derivative_interval(digits):
    """Enclose the derivative in a rational interval narrower than 10**-digits."""
    from ordinary_packet_234446 import CUTOFF as FAST_TRACE_LIMIT, fast_trace

    if digits < 1:
        raise ValueError("precision must be positive")
    bits = ceil_div(10 * digits, 3)
    steps_per_unit = ceil_div(bits + 55, 8)
    threshold = 3 * ceil_div(bits + 30, 4)
    while 4 * (threshold // 3) < bits + 30 + 2 * threshold.bit_length():
        threshold += 3
    cutoff = 80 * threshold
    coefficients = (first_coefficients(cutoff, fast_trace) if cutoff <= FAST_TRACE_LIMIT
                    else first_coefficients(cutoff))
    analytical_error = Fraction(1, 2**(bits + 5))
    precision = bits + 128
    while True:
        scale = 2**precision
        terms = 2
        denominator = 2
        while denominator < 4 * scale:
            terms += 1
            denominator *= terms
        alpha = alpha_interval(scale, ceil_div(precision, 4) + 4)
        h = Fraction(1, steps_per_unit)
        step = small_exp(fixed_interval(h, h, scale), scale, terms)
        t = (scale, scale)
        sum_lower = sum_upper = 0
        node = 0
        while True:
            node += 1
            t = product_nonnegative(t, step, scale)
            if t[0] >= cutoff * scale:
                break
            w = product_nonnegative(alpha, t, scale)
            if not (80 * w[0] >= scale and 2 * w[0] >= w[1] and w[1] <= 2 * threshold * scale):
                break
            first_omitted = ceil_div(threshold * scale, w[0])
            q = negative_exp(w, scale, terms)
            lower, upper = block_polynomial_bounds(coefficients, first_omitted, q, scale)
            sum_lower += node**2 * (t[1 if lower < 0 else 0] * lower // scale)
            sum_upper += node**2 * ceil_div(t[0 if upper < 0 else 1] * upper, scale)

        if t[0] < cutoff * scale:
            precision *= 2
            continue
        weight = 2 * h**3 / scale
        lower = weight * sum_lower - analytical_error
        upper = weight * sum_upper + analytical_error
        if upper - lower < Fraction(1, 2**bits):
            return lower, upper
        precision *= 2


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, help="target decimal precision of the enclosure")
    args = parser.parse_args()
    if args.digits is not None:
        lower, upper = scaled_second_derivative_interval(args.digits)
        if lower > 0 or upper < 0:
            sign = "positive" if lower > 0 else "negative"
            print(f"Certified Lambda''(1) is {sign}.")
        else:
            print(f"Certified |Lambda''(1)| < 10^-{args.digits}.")
        raise SystemExit(0)
    lower, upper = second_derivative_interval()
    if not -Fraction(1, 10**28) < lower <= upper < Fraction(1, 10**28):
        raise ArithmeticError("the independently computed interval missed the target")
    print(f"Interval endpoints (rounded): [{float(lower):.6e}, {float(upper):.6e}]")
    print("Exact enclosure: |Lambda''(1)| < 10^-28")
