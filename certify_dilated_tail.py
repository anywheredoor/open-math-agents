import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from core_profile_fit import multiplicity
from corrected_axisymmetric_seed import Interval, interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import curl, norm_squared, similarity_drift
from fundamental_wave_fit import MeridionalQuadrature
from helicity_profile_probe import helicity_moments, rounded_enclosure
from swirl_galerkin import SCALE_SQUARED
from tail_helicity_swap import odd_tail_increment
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI


def dilated_coefficient(trace, bulk, base_gradient_squared, tail_laplacian_squared, length_squared, radius):
    target = interval(length_squared * trace) / PI
    cross = 2 * sqrt_upper(base_gradient_squared.high * tail_laplacian_squared.high / radius**3)
    denominator = target - Interval(-cross, cross)
    if denominator.low <= 0 <= denominator.high:
        return None
    return (bulk - target) / denominator


def norm_enclosure(squared, denominator=10**6):
    lower = max(F(0), squared.low)
    lower = F(isqrt(lower.numerator * denominator**2 // lower.denominator), denominator)
    upper = sqrt_upper(squared.high, denominator=denominator)
    return Interval(lower, upper)


def absolute_bounds(value):
    return Interval(max(F(0), value.low, -value.high), max(abs(value.low), abs(value.high)))


def certify_dilation(modes, frequency, length_squared, power, radii):
    trace, bulk = helicity_moments(modes, frequency, MeridionalQuadrature(1, 1), True)
    base_gradient = sum((multiplicity(index) * norm_squared(curl(v, index, frequency))
                         for index, v in modes.items() if min(index) >= 0), start=interval(0))
    tail = odd_tail_increment(modes, frequency, power)
    gradient, laplacian, drift = interval(0), interval(0), interval(0)
    for index, v in tail.items():
        if min(index) < 0:
            continue
        count = multiplicity(index)
        omega = curl(v, index, frequency)
        gradient += count * norm_squared(omega)
        laplacian += count * norm_squared(curl(omega, index, frequency))
        drift += count * norm_squared(tuple(similarity_drift(part, index[1], frequency) for part in v))
        print("exact dilation moments completed", index, flush=True)
    for radius in radii:
        coefficient = dilated_coefficient(trace, bulk, base_gradient, laplacian, length_squared, radius)
        if coefficient is None:
            print("radius", radius, "balance denominator could not be separated from zero", flush=True)
            continue
        size = absolute_bounds(coefficient)
        correction_gradient = size * norm_enclosure(gradient / radius)
        source = length_squared**2 * radius * drift + laplacian / radius**3 + length_squared * gradient / (2 * radius)
        linear_residual = size * norm_enclosure(source)
        print("radius", radius, "certified balance coefficient", *rounded_enclosure(coefficient),
              "gradient change divided by pi", *rounded_enclosure(correction_gradient),
              "linear residual change divided by pi", *rounded_enclosure(linear_residual), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--power", type=int, default=4)
    parser.add_argument("--radii", type=F, nargs="+", default=(F(4), F(16), F(64)))
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, args.power, *args.radii) <= 0:
        parser.error("the frequency, squared length, cutoff power, and dilations must be positive")
    certify_dilation(read_checkpoint(args.checkpoint), args.frequency, args.scale_squared, args.power, args.radii)
