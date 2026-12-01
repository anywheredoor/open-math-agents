"""Exclude independent wave rescalings by two integrated meridional identities."""

import argparse
from fractions import Fraction
from pathlib import Path

from exact_mean_swirl_balance import report
from full_profile_residual import add, conjugate, curl, norm_squared, reflected, square
from trace_profile_fit import read_checkpoint
from verify_horizontal_wave_variance import AxialHeight, mean_coefficients


def check(modes, frequency):
    mean = modes[0, 0]
    if mean != reflected(mean):
        raise ValueError("expected a half-turn-symmetric mean")
    if any(
        (m == 0 and n != 0) or (m != 0 and any(mode[2]))
        for (m, n), mode in modes.items()
    ):
        raise ValueError("expected only horizontal waves outside the stationary mean")
    if any(
        modes.get((-m, -n)) != conjugate(mode) or modes.get((-m, n)) != reflected(mode)
        for (m, n), mode in modes.items()
    ):
        raise ValueError(
            "the input wave shapes must have the exact conjugate and half-turn pairs"
        )

    heights = (Fraction(0), Fraction(3, 4))
    (d0, r0, c0), (d1, r1, c1) = mean_coefficients(mean, heights)
    length_floor = 112
    if (
        min(
            (r0 - r1).low,
            (d0 - d1 + length_floor * (r0 - r1)).low,
            (d1 + length_floor * r1).low,
            r1.low,
            (-c0).low,
            (c0 - c1).low,
        )
        <= 0
    ):
        raise ArithmeticError(
            "the necessary amplitude numerators and denominators are not ordered"
        )

    low, high = map(AxialHeight, heights)
    for (m, n), mode in sorted(modes.items()):
        if m < 0:
            continue
        energy = norm_squared(mode, subtract_tail=True)
        dissipation = norm_squared(curl(mode, (m, n), frequency))
        if min(energy.low, (4 * dissipation - length_floor * energy).low) <= 0:
            raise ArithmeticError(
                "kinetic balance does not give the required common length floor"
            )
        if m == 0:
            continue
        swirl_sq = add(*(square(part) for part in mode[1]))
        partner_sq = add(*(square(part) for part in modes[m, -n][1]))
        variance_gap = high.radial_slice(
            add(swirl_sq, partner_sq)
        ) - 2 * low.radial_slice(swirl_sq)
        if variance_gap.low <= 0:
            raise ArithmeticError(
                "the averaged height variance must exceed the equatorial variance"
            )
        report(f"height variance gap for harmonic {(m,n)}", variance_gap, 9)
    print(
        f"kinetic balance forces squared length above {length_floor} and the two required amplitudes are strictly ordered"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=Fraction, default=Fraction("17.45"))
    args = parser.parse_args()
    check(read_checkpoint(args.checkpoint), args.frequency)


if __name__ == "__main__":
    main()
