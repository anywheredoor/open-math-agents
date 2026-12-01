"""Certify the fourth and sixth coefficients and a real Mellin value."""

from fractions import Fraction
from math import factorial, isqrt

from mellin_second_derivative_234446 import (
    CUTOFF,
    LAST_NODE,
    SCALE,
    STEPS_PER_UNIT,
    alpha_interval,
    fixed_interval,
    inverse_positive,
    negative_exp,
    product_nonnegative,
    small_exp,
)
from mellin_signs_234446 import ceil_div, first_coefficients, polynomial_bounds


RADIUS = Fraction(4, 5)


def scale_by_nonnegative(interval, factor):
    """Multiply a signed fixed-point interval by a nonnegative interval."""
    lower, upper = interval
    low_factor = factor[1] if lower < 0 else factor[0]
    high_factor = factor[0] if upper < 0 else factor[1]
    return lower * low_factor // SCALE, ceil_div(upper * high_factor, SCALE)


def integrated_data():
    coefficients = first_coefficients(CUTOFF)
    alpha = alpha_interval()
    step = Fraction(1, STEPS_PER_UNIT)
    t_step = small_exp(fixed_interval(step, step))
    sqrt_radius = isqrt(RADIUS.numerator * SCALE**2 // RADIUS.denominator)
    root = (sqrt_radius, sqrt_radius + 1)
    t = SCALE, SCALE
    totals = [[0, 0] for _ in range(3)]
    for k in range(1, LAST_NODE + 1):
        t = product_nonnegative(t, t_step)
        q = negative_exp(product_nonnegative(alpha, t))
        f = polynomial_bounds(coefficients, *q, scale=SCALE)
        density = scale_by_nonnegative(f, t)
        for index, power in enumerate((4, 6)):
            for side in (0, 1):
                totals[index][side] += k**power * density[side]
        u = fixed_interval(k * step, k * step)
        decaying = negative_exp(product_nonnegative(root, u))
        growing = inverse_positive(decaying)
        cosh_minus_one = (
            max(0, (decaying[0] + growing[0]) // 2 - SCALE),
            ceil_div(decaying[1] + growing[1], 2) - SCALE,
        )
        weighted = scale_by_nonnegative(density, cosh_minus_one)
        for side in (0, 1):
            totals[2][side] += weighted[side]

    # A unit of absolute error covers each integral before its final scaling.
    # The strip, Fourier and discrete-tail bounds are in the research note.
    unit = 2 * step / SCALE
    weights = (unit * step**4, unit * step**6, unit)
    return tuple(
        (weight * lower - 1, weight * upper + 1)
        for weight, (lower, upper) in zip(weights, totals)
    )


def main():
    fourth, sixth, value = integrated_data()
    b = tuple(endpoint / factorial(4) for endpoint in fourth)
    c2 = tuple(endpoint / factorial(6) for endpoint in sixth)
    a_error = Fraction(5, 10**29)
    p = (value[0] / RADIUS**2 - a_error / RADIUS,
         value[1] / RADIUS**2 + a_error / RADIUS)

    checks = (("B", b, 680, 700), ("c2", c2, 850, 870), ("P(4/5)", p, 1770, 1800))
    for label, (lower, upper), expected_lower, expected_upper in checks:
        if not expected_lower < lower <= upper < expected_upper:
            raise ArithmeticError(f"the enclosure missed its target for {label}")
        print(f"{label}: exact interval inside ({expected_lower}, {expected_upper})")
    lower_bound = 2 * checks[0][2] + (RADIUS - Fraction(1, 4)) * checks[1][2] - checks[2][3]
    if lower_bound <= 25:
        raise ArithmeticError("the real part lower bound must exceed 25")
    print(f"Real part lower bound for P on the required sector: {lower_bound}")


if __name__ == "__main__":
    main()
