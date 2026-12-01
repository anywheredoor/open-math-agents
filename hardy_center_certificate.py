import argparse
from fractions import Fraction as F
from math import gcd
from pathlib import Path

from angular_sector_bound import sqrt_upper
from full_profile_residual import conjugate, reflected
from gaussian_core_certificate import radial_weighted_velocity_squared, shifted_chebyshev_polynomial
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint
from verify_profile_checkpoint import decimal_root_bound


def hardy_weight_polynomial(scale_squared, degree):
    if scale_squared == 1:
        return [F(1)], F(0)
    denominator = 10**12
    root_low = 1 / sqrt_upper(1 / scale_squared, denominator)
    root_high = sqrt_upper(scale_squared, denominator)
    if scale_squared > 1:
        sign = 1
        q_low = max(F(0), (root_low - 1) / (root_low + 1))
        q_high = (root_high - 1) / (root_high + 1)
    else:
        sign = -1
        q_low = max(F(0), (1 - root_high) / (root_high + 1))
        q_high = (1 - root_low) / (root_low + 1)
    error = 2 * q_high**(degree + 1) / (root_low * (1 - q_high))
    coefficients = []
    rounding = 10**16
    for n in range(degree + 1):
        factor = 1 if n == 0 else 2
        low = factor * q_low**n / root_high
        high = factor * q_high**n / root_low
        coefficient = F(round(rounding * (low + high) / 2), rounding)
        error += max(abs(low - coefficient), abs(high - coefficient))
        coefficients.append(sign**n * coefficient)
    return shifted_chebyshev_polynomial(coefficients), error


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--degree", type=int, default=24)
    parser.add_argument("--rotating-branch", action="store_true")
    args = parser.parse_args()
    if args.scale_squared <= 0 or args.degree < 0 or not args.amplitude:
        parser.error("squared length must be positive, degree nonnegative and amplitude nonzero")
    modes = read_checkpoint(args.checkpoint)
    assert all(modes.get((-m, -n)) == conjugate(vector) for (m, n), vector in modes.items())
    if args.rotating_branch:
        order = gcd(*(m for m, _ in modes))
        assert order and all(m == order * n for m, n in modes)
    else:
        assert all(modes.get((-m, n)) == reflected(vector) for (m, n), vector in modes.items())
    polynomial, error = hardy_weight_polynomial(args.scale_squared, args.degree)
    print("uniform Hardy weight approximation error", float(error), flush=True)
    squared = radial_weighted_velocity_squared(modes, args.scale_squared, args.amplitude, polynomial, error,
                                              rotating_branch=args.rotating_branch, include_axisymmetric=True)
    print("certified physical Hardy velocity norm interval",
          decimal_root_bound(squared.low, 6, strict_upper=False), decimal_root_bound(squared.high, 6, strict_upper=True),
          flush=True)
