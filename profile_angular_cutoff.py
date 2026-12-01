import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path

from angular_sector_bound import sqrt_upper
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, curl, derivative, divergence, norm_squared, over_r, times_i
from pulsating_swirl_probe import scaled
from second_tail_correction import tail_refit
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI, combination


def gradient_tensor(vector, index, frequency=FREQUENCY):
    m, n = index
    rotation = scaled(-1, vector[1]), vector[0], ZERO
    gradient = tuple(
        (derivative(part, n, "radial", frequency), over_r(combination(times_i(m, part), frame)),
         derivative(part, n, "vertical", frequency))
        for part, frame in zip(vector, rotation)
    )
    assert combination(*(gradient[i][i] for i in range(3))) == divergence(vector, index, frequency)
    assert tuple(combination(gradient[c][b], scaled(-1, gradient[b][c]))
                 for b, c in ((1, 2), (2, 0), (0, 1))) == curl(vector, index, frequency)
    return gradient


def hessian_tensor(gradient, index, frequency=FREQUENCY):
    m, n = index
    hessian = []
    for i, row in enumerate(gradient):
        derivatives = []
        for j, part in enumerate(row):
            rotate_row = (scaled(-1, gradient[1][j]), gradient[0][j], ZERO)[i]
            rotate_column = (scaled(-1, row[1]), row[0], ZERO)[j]
            angular = over_r(combination(times_i(m, part), rotate_row, rotate_column))
            derivatives.append((derivative(part, n, "radial", frequency), angular,
                                derivative(part, n, "vertical", frequency)))
        hessian.append(derivatives)
    assert all(hessian[i][j][k] == hessian[i][k][j] for i in range(3) for j in range(3) for k in range(3))
    return hessian


@cache
def angular_weight(k, j):
    total = k + j
    squared = F(k**k * j**j, total**total)
    return min(F(1), sqrt_upper(squared, denominator=10**14))


def radial_bernstein_upper(polynomial, trailing_power):
    # Bound (1-t)^trailing_power times a polynomial in t on [0,1].
    degree = max(polynomial)
    total = degree + trailing_power
    elevated = (
        sum(value * F(comb(i, power), comb(degree, power))
            for power, value in polynomial.items() if power <= i)
        * F(comb(degree, i), comb(total, i))
        for i in range(degree + 1)
    )
    return max(map(abs, elevated))


def weighted_squared_upper(pair, weight, *, spherical=False):
    spherical_power = weight if spherical else 0
    squares = []
    for polynomial in pair:
        groups = defaultdict(dict)
        for (exponent, k, j), value in polynomial.items():
            if not spherical:
                k += weight
            t_power = exponent - F(k + j + spherical_power, 2)
            assert k >= 0 and j >= 0 and t_power >= 0 and t_power.denominator in (1, 2)
            integer = int(t_power)
            groups[k, j, t_power - integer][integer] = value
        bound = sum(angular_weight(k, j) * radial_bernstein_upper(radial, (k + j + spherical_power) // 2)
                    for (k, j, _), radial in groups.items())
        squares.append(bound**2)
    return sum(squares)


def derivative_bounds(modes, frequency=FREQUENCY):
    weighted_strain, weighted_hessian = F(0), F(0)
    for index, vector in modes.items():
        gradient = gradient_tensor(vector, index, frequency)
        hessian = hessian_tensor(gradient, index, frequency)
        assert divergence(vector, index, frequency) == ZERO
        strain_square, hessian_square = F(0), F(0)
        for i, row in enumerate(gradient):
            for j, part in enumerate(row):
                strain_square += weighted_squared_upper(scaled(F(1, 2), combination(part, gradient[j][i])), 2)
                hessian_square += sum(weighted_squared_upper(entry, 3) for entry in hessian[i][j])
        weighted_strain += sqrt_upper(F(2, 3) * strain_square, denominator=10**10)
        weighted_hessian += sqrt_upper(hessian_square, denominator=10**10)
    return weighted_strain, weighted_hessian


def convective_moment_bounds(modes, frequency=FREQUENCY):
    velocity = [F(0), F(0)]
    gradient = [F(0), F(0)]
    for index, vector in modes.items():
        entries = [part for row in gradient_tensor(vector, index, frequency) for part in row]
        for i in range(2):
            v_square = sum(weighted_squared_upper(part, i, spherical=True) for part in vector)
            g_square = sum(weighted_squared_upper(part, i + 1, spherical=True) for part in entries)
            velocity[i] += sqrt_upper(v_square, denominator=10**10)
            gradient[i] += sqrt_upper(g_square, denominator=10**10)
    lambda_lower = F("7.2801")
    assert lambda_lower**2 < SCALE_SQUARED
    return (AMPLITUDE / lambda_lower * (velocity[0] + 2 * gradient[0]),
            AMPLITUDE * (velocity[1] + 2 * gradient[1]))


def velocity_envelope_bound(modes, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE):
    inverse_length = sqrt_upper(1 / scale_squared, denominator=10**10)
    velocity = [F(0), F(0)]
    for vector in modes.values():
        for power in range(2):
            square = sum(weighted_squared_upper(part, power, spherical=True) for part in vector)
            velocity[power] += sqrt_upper(square, denominator=10**10)
    return abs(amplitude) * (inverse_length * velocity[0] + velocity[1])


def convective_sobolev_bound(modes, frequency=FREQUENCY):
    gradient, laplacian = defaultdict(F), defaultdict(F)
    for index, vector in modes.items():
        assert divergence(vector, index, frequency) == ZERO
        vorticity = curl(vector, index, frequency)
        n = index[1]
        gradient[n] += norm_squared(vorticity).high
        laplacian[n] += norm_squared(curl(vorticity, index, frequency)).high
    lambda_lower = F("7.2801")
    assert lambda_lower**2 < SCALE_SQUARED
    scale_squared = AMPLITUDE**2 * PI.high**2 / lambda_lower
    gradient_upper = sum(sqrt_upper(scale_squared * value) for value in gradient.values())
    laplacian_upper = sum(sqrt_upper(scale_squared * value / SCALE_SQUARED) for value in laplacian.values())
    assert PI.low > F(25, 8) and 128**2 < 3 * 75**2
    return gradient_upper, laplacian_upper, F(33, 20) * sqrt_upper(gradient_upper * laplacian_upper)


def cutoff(modes, reserve=F(1, 2), frequency=FREQUENCY):
    strain, hessian = derivative_bounds(modes, frequency)
    support = max(abs(m) for m, _ in modes)

    def holds(n):
        return AMPLITUDE * (2 * strain + hessian / (n - 1)) <= (1 - reserve) * (n - 2)**2

    low = max(3, 2 * support + 1)
    high = low
    while not holds(high):
        high *= 2
    while low < high:
        middle = (low + high) // 2
        if holds(middle):
            high = middle
        else:
            low = middle + 1
    return low, strain, hessian


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", nargs="?", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY, help="phase frequency of the saved coefficients")
    bounds = parser.add_mutually_exclusive_group()
    bounds.add_argument("--moments", action="store_true")
    bounds.add_argument("--sobolev", action="store_true")
    bounds.add_argument("--envelope", action="store_true")
    args = parser.parse_args()
    if args.frequency <= 0 or (args.checkpoint is None and args.frequency != FREQUENCY):
        parser.error("a different positive frequency requires a checkpoint built at that frequency")
    modes = read_checkpoint(args.checkpoint) if args.checkpoint else tail_refit()
    if args.moments:
        unweighted, first = convective_moment_bounds(modes, args.frequency)
        print("unprojected convective bound and first spatial moment bound", float(unweighted), float(first), flush=True)
    elif args.sobolev:
        gradient, laplacian, convective = convective_sobolev_bound(modes, args.frequency)
        print("gradient and Laplacian uniform norms", float(gradient), float(laplacian), flush=True)
        print("unprojected convective bound from Sobolev interpolation", float(convective), flush=True)
    elif args.envelope:
        upper = velocity_envelope_bound(modes)
        print("certified upper bound for the Type I pointwise velocity envelope", 1 + upper.numerator // upper.denominator,
              flush=True)
    else:
        n, strain, hessian = cutoff(modes, frequency=args.frequency)
        print("dimensionless weighted strain and Hessian upper bounds", float(strain), float(hessian), flush=True)
        print("azimuthal cutoff with half the viscosity reserved and decay rate 1/4", n, flush=True)
