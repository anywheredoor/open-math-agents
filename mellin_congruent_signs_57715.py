"""Prove exactly two sign changes of the folded Mellin kernel for E_57715."""

from fractions import Fraction
from math import ceil, factorial

from mellin_congruent_57715 import SCALE, alpha_interval, gaussian_twist_coefficients
from mellin_second_derivative_234446 import block_polynomial_bounds, fixed_interval, negative_exp
from mellin_signs_234446 import ceil_div


FIRST_W = Fraction(1, 60000)
LAST_W = Fraction(2)
FOURIER_CUTOFF = 64
DEGREE = 11
SIGN_MARGIN = Fraction(1, 10**6)


def taylor_intervals(coefficients, center):
    """Enclose the Taylor coefficients of center*f(center*(1+x)) below the cutoff."""
    first_omitted = ceil(FOURIER_CUTOFF / center)
    count = ceil_div(first_omitted - 1, 4)
    powers = coefficients[:count]
    q_low, q_high = negative_exp(fixed_interval(center, center, SCALE), SCALE)
    q4 = negative_exp(fixed_interval(4 * center, 4 * center, SCALE), SCALE)
    taylor = []
    for k in range(DEGREE + 1):
        lo, hi = block_polynomial_bounds(powers, count, q4, SCALE)
        lo = lo * (q_high if lo < 0 else q_low) // SCALE
        hi = ceil_div(hi * (q_low if hi < 0 else q_high), SCALE)
        weight = center ** (k + 1) / (factorial(k) * SCALE)
        taylor.append((weight * lo, weight * hi) if k % 2 == 0 else (-weight * hi, -weight * lo))
        if k < DEGREE:
            powers = [n * coefficient for n, coefficient in zip(range(1, first_omitted, 4), powers)]
    return taylor


def enclosure(coefficients, left, right, derivative):
    center = (left + right) / 2
    radius = (right - left) / (left + right)
    assert 0 < radius < Fraction(1, 2)
    taylor = taylor_intervals(coefficients, center)
    # Cauchy's estimate on |x| = 1/2 bounds both the Taylor remainder
    # of the retained polynomial and the contribution of omitted Fourier terms.
    decay = Fraction(3, 8) ** (FOURIER_CUTOFF // 2)
    omitted = 8 * (FOURIER_CUTOFF + center + 4) * decay / center
    ratio = 2 * radius
    if derivative:
        lo, hi = taylor[1]
        variation = sum(k * max(abs(a), abs(b)) * radius ** (k - 1)
                        for k, (a, b) in enumerate(taylor) if k >= 2)
        remainder = (16 / center * ratio**DEGREE * (DEGREE + 1 - DEGREE * ratio)
                     + 2 * omitted) / (1 - ratio)**2
    else:
        lo, hi = taylor[0]
        variation = sum(max(abs(a), abs(b)) * radius**k for k, (a, b) in enumerate(taylor) if k)
        remainder = 8 / center * ratio ** (DEGREE + 1) / (1 - ratio) + omitted
    return lo - variation - remainder, hi + variation + remainder


def certify_region(coefficients, left, right, sign, derivative):
    count = 0
    while left < right:
        end = min(Fraction(6, 5) * left, right)
        while True:
            lo, hi = enclosure(coefficients, left, end, derivative)
            margin = lo if sign == 1 else -hi
            if margin > SIGN_MARGIN:
                break
            if end - left < left / 10000:
                raise ArithmeticError(f"Could not certify the requested sign near w={float(left)}")
            end = (left + end) / 2
        left = end
        count += 1
    return count


def main():
    alpha_lo, alpha_hi = alpha_interval()
    bounds = (FIRST_W, Fraction(1, 1000), Fraction(3, 2500), Fraction(1, 5), Fraction(1, 4), LAST_W)
    assert bounds[0] < Fraction(alpha_lo, SCALE) <= Fraction(alpha_hi, SCALE) < bounds[1]
    coefficients = gaussian_twist_coefficients(ceil(FOURIER_CUTOFF / FIRST_W))[1::4]
    for index, (left, right) in enumerate(zip(bounds, bounds[1:])):
        derivative = index in (1, 3)
        sign = -1 if index in (1, 2) else 1
        count = certify_region(coefficients, left, right, sign, derivative)
        target = "derivative" if derivative else "value"
        print(f"w in [{left}, {right}]: {count} certified intervals for {target} sign {sign:+d}", flush=True)
    print("For w >= 2, the first Fourier term dominates the Euler coefficient bound.")


if __name__ == "__main__":
    main()
