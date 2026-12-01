import argparse
from fractions import Fraction as F
from math import comb, exp, gcd, sqrt
from pathlib import Path

from core_profile_fit import multiplicity, symmetric_modes
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (ZERO, add_vectors, combination, derivative, divergence, multiply, over_r, real_scale,
                                   shift, times_i)
from fundamental_wave_fit import MeridionalQuadrature
from phase_core_probe import report_core
from second_tail_correction import homogeneous
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, add, times
from trace_profile_fit import read_checkpoint, write_checkpoint
from wave_energy_probe import spherical_weight


def remap_positive_mode(vector, old_m, new_index, frequency, window_power):
    m, n = new_index
    difference = m - old_m
    radial, _, vertical = vector

    def adjust(pair):
        return tuple(add(*(times((-1)**j * comb(window_power, j),
                                 shift(part, exponent=F(difference, 2) + j, r_power=difference))
                           for j in range(window_power + 1))) for part in pair)

    radial, vertical = map(adjust, (radial, vertical))
    meridional_divergence = combination(derivative(radial, n, "radial", frequency), over_r(radial),
                                        derivative(vertical, n, "vertical", frequency))
    azimuthal = times_i(F(1, m), tuple(shift(part, r_power=1) for part in meridional_divergence))
    result = radial, azimuthal, vertical
    assert divergence(result, new_index, frequency) == ZERO
    # In Cartesian complex components the azimuthal indices are m+1 and m-1.
    for order, pair in ((m+1, combination(radial, times_i(1, azimuthal))),
                        (m-1, combination(radial, times_i(-1, azimuthal))), (m, vertical)):
        assert all(k >= order and (k - order) % 2 == 0 for part in pair for _, k, _ in part)
    return result


def remap_order(modes, order, frequency, window_power=0):
    old_order = gcd(*(m for m, _ in modes))
    if not 2 <= order < old_order:
        raise ValueError("the new order must lie between two and the old order")
    converted = {index: vector for index, vector in modes.items() if index[0] == 0}
    for (old_m, n), vector in modes.items():
        if old_m <= 0 or n < 0:
            continue
        index = old_m // old_order * order, n
        converted.update(symmetric_modes(remap_positive_mode(vector, old_m, index, frequency, window_power), index))
    return converted


def gaussian_pairing(left, right, samples, scale_squared):
    weight = [exp(-float(scale_squared) * (1 / t - 1) / 8) for t, *_ in samples.points] * 6
    return sum(multiplicity(index) * sum(w * x * y for w, x, y in
                                        zip(weight, samples.vector(vector), samples.vector(right[index])))
               for index, vector in left.items() if index[0] > 0 and index[1] >= 0)


def trace_square(modes):
    result = F(0)
    for index, vector in modes.items():
        if index[0] <= 0 or index[1] < 0:
            continue
        for pair in homogeneous(vector, 1):
            for part in pair:
                for (_, k, j), value in multiply(part, part).items():
                    if j % 2 == 0:
                        assert k % 2 == 0
                        result += multiplicity(index) * value * spherical_weight(j // 2, k // 2)
    return result


def match_gaussian_at_fixed_trace(modes, converted, order, frequency, samples, scale_squared, scale):
    target = gaussian_pairing(modes, modes, samples, scale_squared) / float(scale**2)
    lower_window = converted
    lower_power = gaussian_pairing(lower_window, lower_window, samples, scale_squared)
    if lower_power < target:
        raise ValueError("the unwindowed remap is already below the target core at the matched trace")
    target_trace = trace_square(converted)
    for power in range(1, 13):
        upper_window = remap_order(modes, order, frequency, power)
        assert trace_square(upper_window) == target_trace
        upper_power = gaussian_pairing(upper_window, upper_window, samples, scale_squared)
        if upper_power <= target:
            break
        lower_window, lower_power = upper_window, upper_power
    else:
        raise ValueError("the tested radial windows did not bracket the core normalization")
    cross = gaussian_pairing(lower_window, upper_window, samples, scale_squared)
    low, high = 0.0, 1.0
    for _ in range(42):
        midpoint = (low + high) / 2
        position = ((1 - midpoint)**2 * lower_power + 2 * midpoint * (1 - midpoint) * cross
                    + midpoint**2 * upper_power)
        if position > target:
            low = midpoint
        else:
            high = midpoint
    fraction = F(round((low + high) / 2 * 10**12), 10**12)
    print("radial window powers", power-1, power, "fraction of higher power", fraction, flush=True)
    return {index: add_vectors(real_scale(1-fraction, vector), real_scale(fraction, upper_window[index]))
            if index[0] else vector for index, vector in lower_window.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("order", type=int)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--normalization", choices=("gaussian", "trace", "both"), default="gaussian")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared) <= 0:
        parser.error("the frequency and squared length must be positive")
    modes = read_checkpoint(args.checkpoint)
    try:
        converted = remap_order(modes, args.order, args.frequency)
    except ValueError as error:
        parser.error(str(error))
    samples = MeridionalQuadrature(40, 16)
    if args.normalization in ("trace", "both"):
        old_square, new_square = map(trace_square, (modes, converted))
    else:
        old_square = gaussian_pairing(modes, modes, samples, args.scale_squared)
        new_square = gaussian_pairing(converted, converted, samples, args.scale_squared)
    if min(old_square, new_square) <= 0:
        parser.error("the source and remapped fields must have nonzero nonaxisymmetric velocity")
    scale = F(format(sqrt(old_square / new_square), ".12g"))
    if args.normalization == "both":
        try:
            converted = match_gaussian_at_fixed_trace(modes, converted, args.order, args.frequency, samples,
                                                     args.scale_squared, scale)
        except ValueError as error:
            parser.error(str(error))
    for index, vector in converted.items():
        if index[0]:
            converted[index] = real_scale(scale, vector)
    print(args.normalization, "normalization factor", scale, flush=True)
    old_trace, new_trace = map(trace_square, (modes, converted))
    if old_trace:
        print("nonaxisymmetric trace norm ratio", sqrt(float(new_trace / old_trace)), flush=True)
    report_core(converted, samples, args.frequency, AMPLITUDE, [args.scale_squared])
    write_checkpoint(args.output, converted)


if __name__ == "__main__":
    main()
