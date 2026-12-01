#!/usr/bin/env python3
"""Compute exact minima for short alternating period lists under a local time cap."""

import argparse
import sys
import time
from functools import cache
from typing import NamedTuple

from check_lean import thermal_state


class AffinePrefix(NamedTuple):
    gain: int
    divisor: int
    offset: int


@cache
def period_coefficients(period):
    divisor = 1 << (11 * period + 3)
    return 3 ** (7 * period + 2), divisor, 3 * (divisor // 2)


def append_period(prefix, period):
    gain, divisor, offset = period_coefficients(period)
    return AffinePrefix(gain * prefix.gain, divisor * prefix.divisor,
                        gain * prefix.offset + prefix.divisor * offset)


@cache
def inverse(gain, modulus):
    return pow(gain, -1, modulus)


def first_shifted_start(prefix):
    modulus = 16 * prefix.divisor
    return (inverse(prefix.gain, modulus) * prefix.offset) % modulus


def check_trace(shifted, schedule):
    for period in schedule:
        gain, divisor, _ = period_coefficients(period)
        cofactor, remainder = divmod(shifted, divisor // 2)
        if shifted < 17 or remainder or cofactor % 2 != 1:
            raise ArithmeticError("entry does not have the prescribed binary valuation")
        shifted = (gain * cofactor - 3) // 2
        if shifted < 17 or shifted % 16:
            raise ArithmeticError("exit does not have the restoration residue")


def least_start(depth, deadline):
    root = AffinePrefix(1, 1, 0)
    reference = root
    for _ in range(depth):
        reference = append_period(reference, 1)
    best = first_shifted_start(reference)
    best_schedule = (1,) * depth
    check_trace(best, best_schedule)
    tested = 0

    def visit(prefix, schedule):
        nonlocal best, best_schedule, tested
        period = 1
        # A shifted value at the next entry is at least 2^(11*period+2).
        # The affine equation bounds it from above by gain * best / divisor.
        while (prefix.divisor << (11 * period + 2)) <= prefix.gain * best:
            tested += 1
            if tested % 256 == 0 and time.monotonic() >= deadline:
                raise TimeoutError
            extended = append_period(prefix, period)
            shifted = first_shifted_start(extended)
            if shifted <= best:
                candidate = (*schedule, period)
                if len(candidate) < depth:
                    visit(extended, candidate)
                elif shifted < best:
                    best, best_schedule = shifted, candidate
            period += 1

    visit(root, ())
    check_trace(best, best_schedule)
    return best - 17, best_schedule, tested


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", nargs="?", type=int, default=10)
    args = parser.parse_args()
    if not 1 <= args.depth <= 16:
        parser.error("depth must be between 1 and 16")
    deadline = time.monotonic() + 3
    for depth in range(1, args.depth + 1):
        state = thermal_state()
        if state != "nominal":
            print(f"Search deferred at depth {depth}. macOS thermal state is {state}.", file=sys.stderr)
            return 75
        try:
            minimum, periods, tested = least_start(depth, deadline)
        except TimeoutError:
            print(f"Time cap reached at depth {depth}. No minimum reported for this depth.", file=sys.stderr)
            return 124
        print(f"{depth:2d}  {minimum}  {','.join(map(str, periods))}  {tested}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
