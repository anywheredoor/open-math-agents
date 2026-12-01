"""Certify a wider disk for the two central squared zeros of 234446.a1."""

from fractions import Fraction
from math import factorial, gcd

from mellin_euler_disc_234446 import scale_by_nonnegative
from mellin_second_derivative_234446 import (
    CUTOFF,
    LAST_NODE,
    SCALE,
    STEPS_PER_UNIT,
    alpha_interval,
    fixed_interval,
    negative_exp,
    product_nonnegative,
    small_exp,
)
from mellin_signs_234446 import first_coefficients, polynomial_bounds


DEGREE = 20
RADIUS = Fraction(11, 4)
ROUNDING_DENOMINATOR = 10**12


def enclosed_coefficients():
    """Bound the first coefficients of P(RADIUS*v) by strip quadrature."""
    fourier = first_coefficients(CUTOFF)
    alpha = alpha_interval()
    step = Fraction(1, STEPS_PER_UNIT)
    t_step = small_exp(fixed_interval(step, step))
    t = SCALE, SCALE
    powers = range(4, 2 * DEGREE + 5, 2)
    totals = [[0, 0] for _ in powers]
    for k in range(1, LAST_NODE + 1):
        t = product_nonnegative(t, t_step)
        q = negative_exp(product_nonnegative(alpha, t))
        density = scale_by_nonnegative(polynomial_bounds(fourier, *q, scale=SCALE), t)
        for index, exponent in enumerate(powers):
            totals[index][0] += k**exponent * density[0]
            totals[index][1] += k**exponent * density[1]

    for index, exponent in enumerate(powers):
        weight = 2 * step**(exponent + 1) * RADIUS**index / (factorial(exponent) * SCALE)
        # Apply the uniform quadrature error to the coefficient weighted by 9^k.
        error = RADIUS**index / (9 ** (index + 2) * 10**24)
        lo, hi = totals[index]
        yield weight * lo - error, weight * hi + error


def schur_boundary_lower(coefficients):
    """Prove disk nonvanishing and bound the modulus on the unit circle."""
    factors = []
    while len(coefficients) > 1:
        constant, leading = coefficients[0], coefficients[-1]
        if abs(leading) >= abs(constant):
            raise ArithmeticError("Schur reduction does not apply")
        # The highest term cancels in constant*Q(v)-leading*v^deg(Q)*Q(1/v).
        reduced = [
            constant * a - leading * b
            for a, b in zip(coefficients, reversed(coefficients))
        ][:-1]
        content = gcd(*reduced)
        coefficients = [value // content for value in reduced]
        factors.append(Fraction(content, abs(constant) + abs(leading)))

    bound = Fraction(abs(coefficients[0]))
    for factor in reversed(factors):
        bound *= factor
    return bound


def main():
    polynomial = []
    coefficient_error = Fraction(0)
    for lo, hi in enclosed_coefficients():
        rounded = round((lo + hi) * ROUNDING_DENOMINATOR / 2)
        midpoint = Fraction(rounded, ROUNDING_DENOMINATOR)
        polynomial.append(rounded)
        coefficient_error += max(abs(midpoint - lo), abs(midpoint - hi))

    boundary_lower = schur_boundary_lower(polynomial) / ROUNDING_DENOMINATOR
    # The positive coefficients and the completed L-value bound give P(9)<13e6.
    tail = 13_000_000 * (RADIUS / 9) ** (DEGREE + 1)
    if not boundary_lower > coefficient_error + tail + Fraction(1, 10**28) / RADIUS:
        raise ArithmeticError("the Mellin tail would invalidate Rouché's inequality")
    if not boundary_lower > Fraction(1, 100) or not coefficient_error + tail < Fraction(1, 1000):
        raise ArithmeticError("the stated rational margins were not certified")
    print("Schur reductions certify |Q(v)| > 1/100 on |v|=1 and no zeros inside.")
    print("Coefficient and Mellin tail errors sum to less than 1/1000.")
    print("Rouché certifies that the only squared zeros in |u| <= 11/4 are 0 and u_*.")


if __name__ == "__main__":
    main()
