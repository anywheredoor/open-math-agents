import argparse
from fractions import Fraction as F
from math import comb, cos, exp, gcd, lcm, pi
from pathlib import Path

from angular_sector_bound import sqrt_upper
from core_profile_fit import conjugate_multiplicity, multiplicity
from corrected_axisymmetric_seed import Interval, interval, radial_enclosure
from full_profile_residual import (add_integer_product, conjugate, integer_square, integer_vector, integrate_integer_density,
                                   reflected)
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint
from verify_profile_checkpoint import decimal_root_bound
from vertical_wave_probe import PI, half_radial_anchor


def gaussian_weight_polynomial(mu, degree):
    count = degree + 1
    angles = [pi * (j + 0.5) / count for j in range(count)]
    nodes = [(1 + cos(angle)) / 2 for angle in angles]
    samples = [exp(-float(mu) * (1 / node - 1)) / node for node in nodes]
    coefficients = [F(round(10**14 * sum(value * cos(k * angle) for value, angle in zip(samples, angles))
                             * (1 if k == 0 else 2) / count), 10**14) for k in range(count)]
    return shifted_chebyshev_polynomial(coefficients)


def shifted_chebyshev_polynomial(coefficients):
    polynomial = [F(0)] * len(coefficients)
    previous, basis = [], [1]
    for coefficient in coefficients:
        for k, value in enumerate(basis):
            polynomial[k] += coefficient * value
        next_basis = [0] * (len(basis) + 1)
        for j, value in enumerate(basis):
            next_basis[j] -= 2 * value
            next_basis[j + 1] += 4 * value
        for j, value in enumerate(previous):
            next_basis[j] -= value
        previous, basis = basis, next_basis if len(basis) > 1 else [-1, 2]
    return polynomial


def exp_negative_enclosure(x):
    if x > 64:
        return Interval(F(0), F(1, 2**64))
    term = upper = F(1)
    for k in range(1, 17):
        term *= -x / (64 * k)
        upper += term
    lower = upper - term * x / (64 * 17)
    denominator = 2**60
    lo = lower * denominator
    hi = upper * denominator
    lower = F(lo.numerator // lo.denominator, denominator)
    upper = F(-(-hi.numerator // hi.denominator), denominator)
    return Interval(lower**64, upper**64)


def gaussian_weight_error(mu, polynomial, cells):
    grid_error = F(0)
    for j in range(cells + 1):
        t = F(j, cells)
        value = F(0)
        for coefficient in reversed(polynomial):
            value = value * t + coefficient
        target = exp_negative_enclosure(mu * (1 / t - 1)) / t if t else interval(0)
        error = target - value
        grid_error = max(grid_error, abs(error.low), abs(error.high))
    second = [j * (j - 1) * coefficient for j, coefficient in enumerate(polynomial) if j >= 2]
    degree = len(second) - 1
    polynomial_derivative = max((abs(sum(second[i] * F(comb(j, i), comb(degree, i)) for i in range(j + 1)))
                                 for j in range(degree + 1)), default=F(0))
    maximum = lambda k: max(F(1), (F(k) / mu)**k)
    gaussian_derivative = mu**2 * maximum(5) + 4 * mu * maximum(4) + 2 * maximum(3)
    return grid_error + (polynomial_derivative + gaussian_derivative) / (8 * cells**2)


def density_integral(terms, denominator):
    whole, half = integrate_integer_density(terms, denominator)
    return whole * radial_enclosure(0, F(1)) + half * half_radial_anchor(F(0))


def gaussian_core_squared(modes, scale_squared, amplitude, *, rotating_branch=False, degree=24, cells=1024):
    mu = scale_squared / 8
    polynomial = gaussian_weight_polynomial(mu, degree)
    error = gaussian_weight_error(mu, polynomial, cells)
    print("uniform Gaussian weight approximation error", float(error), flush=True)
    return radial_weighted_velocity_squared(modes, scale_squared, amplitude, polynomial, error,
                                             rotating_branch=rotating_branch)


def radial_weighted_velocity_squared(modes, scale_squared, amplitude, polynomial, error, *,
                                     rotating_branch=False, include_axisymmetric=False):
    denominator = lcm(*(coefficient.denominator for coefficient in polynomial))
    weight = [(2 * (j + 1), 0, 0, int(denominator * coefficient))
              for j, coefficient in enumerate(polynomial) if coefficient]
    count = conjugate_multiplicity if rotating_branch else multiplicity
    center, envelope = interval(0), interval(0)
    for index, vector in modes.items():
        if min(index) < 0 or (index[0] == 0 and not include_axisymmetric):
            continue
        if any(b.denominator not in (1, 2) for pair in vector for part in pair for b, _, _ in part):
            raise ValueError("the radial weight certificate requires integer or half-integer radial powers")
        entries, scale = integer_vector(vector, 2)
        density = {}
        for pair in entries:
            for part in pair:
                for key, value in integer_square(part).items():
                    density[key] = density.get(key, 0) + value
        base = [(b, k, j, value) for (b, k, j), value in density.items() if value and j % 2 == 0]
        weighted = {}
        add_integer_product(weighted, base, weight)
        center += count(index) * density_integral(weighted, scale**2 * denominator)
        envelope += count(index) * density_integral({(b + 2, k, j): value for b, k, j, value in base}, scale**2)
        print("exact radial weighted moments completed", index, flush=True)
    support_error = error * envelope.high
    radius = Interval(1 / sqrt_upper(1 / scale_squared, 10**10), sqrt_upper(scale_squared, 10**10))
    return Interval(max(F(0), center.low - support_error), center.high + support_error) * radius * PI * PI * amplitude**2


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--degree", type=int, default=24)
    parser.add_argument("--cells", type=int, default=1024)
    parser.add_argument("--rotating-branch", action="store_true")
    args = parser.parse_args()
    if min(args.scale_squared, args.degree, args.cells) <= 0:
        parser.error("the squared length, polynomial degree and comparison-cell count must be positive")
    modes = read_checkpoint(args.checkpoint)
    order = gcd(*(m for m, _ in modes))
    assert all(modes.get((-m, -n)) == conjugate(vector) for (m, n), vector in modes.items())
    if args.rotating_branch:
        assert order and all(m == order * n for m, n in modes)
    else:
        assert all(modes.get((-m, n)) == reflected(vector) for (m, n), vector in modes.items())
    squared = gaussian_core_squared(modes, args.scale_squared, args.amplitude, rotating_branch=args.rotating_branch,
                                    degree=args.degree, cells=args.cells)
    print("certified physical Gaussian nonaxisymmetric core interval",
          decimal_root_bound(squared.low, 6, strict_upper=False), decimal_root_bound(squared.high, 6, strict_upper=True),
          flush=True)
