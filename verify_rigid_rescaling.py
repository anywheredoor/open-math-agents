"""Test a fixed rigid profile shape with common or independent wave multipliers."""

import argparse
from fractions import Fraction
from itertools import permutations
from math import prod
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import decomposed_pairing_coefficients, pairing_coefficients, report
from full_profile_residual import conjugate, norm_squared
from trace_profile_fit import read_checkpoint


def verify(modes):
    if any(modes.get((-m, -n)) != conjugate(vector) for (m, n), vector in modes.items()):
        raise ValueError('the checkpoint must have conjugate Fourier pairs')
    mean_energy = norm_squared(modes[0, 0], subtract_tail=True)
    wave_energy = sum(2 * norm_squared(vector, subtract_tail=True)
                      for (m, _), vector in modes.items() if m > 0)
    if mean_energy.low <= 0 or wave_energy.high >= 0:
        raise ArithmeticError('these energy signs do not bound the wave multiplier')
    admissible = Interval(Fraction(0), (mean_energy / -wave_energy).high)
    report('squared wave multiplier upper endpoint', mean_energy / -wave_energy, 7)

    d3, r3, c3, q3 = pairing_coefficients(modes, Fraction(1, 2), weight_power=3)
    d8, r8, c8, q8 = pairing_coefficients(modes, Fraction(1, 2), weight_power=8)
    if min((-c3).low, q3.low, (-c8).low, q8.low) <= 0:
        raise ArithmeticError('the denominators of the required amplitudes need positive bounds')
    constant = d8*c3 - d3*c8 + admissible * (d3*q8 - d8*q3)
    slope = r8*c3 - r3*c8 + admissible * (r3*q8 - r8*q3)
    if min(constant.low, slope.low) <= 0:
        raise ArithmeticError('crossed amplitude lines are not excluded by these intervals')
    report('constant crossed amplitude difference', constant, 14)
    report('slope crossed amplitude difference', slope, 14)


def determinant(rows):
    size = len(rows)
    result = Interval(Fraction(0), Fraction(0))
    for order in permutations(range(size)):
        inversions = sum(order[i] > order[j] for i in range(size) for j in range(i + 1, size))
        result += (-1)**inversions * prod(rows[i][column] for i, column in enumerate(order))
    return result


def verify_independent(modes):
    positive = {(7, 1), (14, 2)}
    if set(modes) != {(0, 0)} | positive | {(-m, -n) for m, n in positive}:
        raise ValueError('expected a mean and two rigid harmonics')
    if any(modes.get((-m, -n)) != conjugate(vector) for (m, n), vector in modes.items()):
        raise ValueError('the checkpoint must have conjugate Fourier pairs')

    constant_rows, slope_rows = [], []
    for weight_power in (3, 6, 8, 12):
        diffusion, reaction, convection, waves = decomposed_pairing_coefficients(
            modes, Fraction(1, 2), weight_power)
        fixed = (convection, waves[7, 1], waves[14, 2])
        constant_rows.append((diffusion, *fixed))
        slope_rows.append((reaction, *fixed))

    constant, slope = determinant(constant_rows), determinant(slope_rows)
    report('determinant constant', constant, 34)
    report('determinant linear coefficient', slope, 34)
    if min(constant.low, slope.low) <= 0 <= max(constant.high, slope.high):
        raise ArithmeticError('intervals do not show a common strict determinant sign')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--independent', action='store_true', help='allow each harmonic its own multiplier')
    args = parser.parse_args()
    verify_family = verify_independent if args.independent else verify
    verify_family(read_checkpoint(args.checkpoint))


if __name__ == '__main__':
    main()
