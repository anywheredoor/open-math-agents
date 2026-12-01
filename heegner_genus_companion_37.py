"""Directed positivity proof for the companion central derivative L'(E_37, 1)."""

from fractions import Fraction

from mellin_congruent_57715 import gaussian_twist_coefficients
from mellin_second_derivative_234446 import fixed_interval, negative_exp, product_nonnegative
from mellin_signs_234446 import ceil_div


SCALE = 2**64
ALPHA_LOWER = Fraction(3, 100)
ALPHA_UPPER = Fraction(301, 10000)
CUTOFF = 512


def node_sums(coefficients, node):
    q = negative_exp(fixed_interval(ALPHA_LOWER * node, ALPHA_UPPER * node, SCALE), SCALE)
    power = (SCALE, SCALE)
    lo_pos = hi_pos = lo_neg = hi_neg = 0
    for n, coefficient in enumerate(coefficients[1:], 1):
        power = product_nonnegative(power, q, SCALE)
        if coefficient > 0:
            lo_pos += coefficient * power[0] // n
            hi_pos += ceil_div(coefficient * power[1], n)
        elif coefficient < 0:
            lo_neg += -coefficient * power[0] // n
            hi_neg += ceil_div(-coefficient * power[1], n)
    return lo_pos, hi_pos, lo_neg, hi_neg


def companion_derivative_interval():
    coefficients = gaussian_twist_coefficients(CUTOFF, (37,))
    node, lower, upper = Fraction(1), 0, 0
    previous = node_sums(coefficients, node)
    while ALPHA_LOWER * node < 20:
        node *= Fraction(65, 64)
        current = node_sums(coefficients, node)
        lower += 64 * current[0] - 65 * previous[3]
        upper += 65 * previous[1] - 64 * current[2]
        previous = current

    n_bound = ALPHA_LOWER * (CUTOFF + 1)
    tail_n_exp = Fraction(negative_exp(fixed_interval(n_bound, n_bound, SCALE), SCALE)[1], SCALE)
    tail_n = 2 * tail_n_exp * (1 + ALPHA_LOWER) / (n_bound * ALPHA_LOWER)
    # e^-20 < (3/8)^20 and (1-e^-20)^-1 < 2.
    tail_time = Fraction(1, 5) * Fraction(3, 8)**20
    error = tail_n + tail_time
    denominator = 64 * 65 * SCALE
    return 2 * (Fraction(lower, denominator) - error), 2 * (Fraction(upper, denominator) + error)


if __name__ == "__main__":
    lower, upper = companion_derivative_interval()
    assert Fraction(57, 10) < lower <= upper < 6
    print("Directed analytic enclosure: 5.7 < L'(E_37, 1) < 6.")
