#!/usr/bin/env python3
"""Count residue classes excluded by recursive affine tripling comparisons."""

from fractions import Fraction
from pathlib import Path
import re
import signal

from check_lean import thermal_state
from check_weighted_routes import charge_branches, quit_on_timeout


def verify():
    source = Path(__file__).with_name("SmallerUnitRoutes.lean").read_text()
    words = source.split("private def smallerUnitRoutes", 1)[0]
    rows = {}
    for raw_m, raw_r, word in re.findall(r'⟨([0-9]+), ([0-9]+), "([HODIC]+)"⟩', words):
        modulus, residue = int(raw_m), int(raw_r)
        rows[modulus, residue] = charge_branches(modulus, residue, word)
    assert len(rows) == 70
    moduli = sorted({modulus for modulus, _ in rows})

    def descends(ratio, clock, source, node):
        root_slope, root_offset = source
        slope, offset = node
        for _ in range(clock + 1):
            if offset > 0 and slope <= ratio * root_slope and offset + 3 <= ratio * (root_offset + 1):
                return True
            if slope % 2:
                return False
            if offset % 2:
                slope, offset = 3 * (slope // 2), (3 * offset + 1) // 2
            else:
                slope, offset = slope // 2, offset // 2
        return False

    def covered(ratio, depth, clock, source, node):
        slope, offset = node
        if descends(ratio, clock, source, (3 * slope, 3 * offset)):
            return True
        if depth == 0:
            return False
        for modulus in moduli:
            if slope % modulus == 0 and (charges := rows.get((modulus, offset % modulus))) is not None:
                return all(covered(ratio, depth - 1, clock, source,
                                   (a * (slope // modulus), a * (offset // modulus) + b))
                           for a, b in charges)
        return False

    def fixed_dropping_crest(slope, offset):
        shifted = offset + 1
        power_of_two = shifted & -shifted
        if slope % (4 * power_of_two):
            return False
        run_length = power_of_two.bit_length() - 1
        odd_part = shifted // power_of_two
        return pow(3, run_length - 1, 4) * odd_part % 4 == 3

    expected = {
        1024: (190, 214, 124, 146),
        2048: (380, 437, 249, 308),
        4096: (760, 898, 499, 652),
        8192: (1520, 1809, 999, 1353),
    }
    for period, counts in expected.items():
        for ratio, (direct_count, extended_count) in zip((2, 1), (counts[:2], counts[2:])):
            direct = {r for r in range(1, period, 2) if covered(ratio, 1, 0, (period, r), (period, r))}
            extended = {r for r in range(1, period, 2) if covered(ratio, 8, 0, (period, r), (period, r))}
            assert direct <= extended
            assert (len(direct), len(extended)) == (direct_count, extended_count)
            print(f"mod {period}, ratio {ratio}/3: {len(direct)} to {len(extended)} odd classes"
                  f" ({Fraction(len(extended), period // 2)}).")
            if ratio == 1:
                upper_band = sum(r % 4 == 1 for r in extended)
                print(f"  Upper source band q = 1 mod 4: {upper_band} of {period // 4} classes.")

    for period, expected_counts in (
        (1024, (405, 194, 23, 12)), (8192, (3433, 1702, 137, 64)), (32768, (14435, 6978, 386, 219)),
    ):
        lower = upper = 0
        lower_crest = upper_crest = 0
        clock = 16
        for residue in range(1, period, 2):
            source = (period, residue)
            lower_passed = covered(2, 8, clock, source, source)
            lower += lower_passed
            lower_crest += not lower_passed and fixed_dropping_crest(3 * period, 3 * residue)
            if residue % 4 == 1:
                upper_source = (3 * period // 2, (3 * residue - 1) // 2)
                upper_passed = covered(1, 8, clock, source, source) or descends(1, clock, source, upper_source)
                upper += upper_passed
                upper_crest += not upper_passed and fixed_dropping_crest(*upper_source)
        assert (lower, upper, lower_crest, upper_crest) == expected_counts
        print(f"mod {period}, with forward shortcuts: {lower} of {period // 2} lower-band classes and"
              f" {upper} of {period // 4} upper-band classes.")
        print(f"  The crest restriction adds {lower_crest} lower-band and {upper_crest} upper-band exclusions.")


if __name__ == "__main__":
    state = thermal_state()
    if state != "nominal":
        raise SystemExit(f"First-band route check deferred. macOS thermal state is {state}.")
    signal.signal(signal.SIGALRM, quit_on_timeout)
    signal.alarm(3)
    verify()
    signal.alarm(0)
    state = thermal_state()
    if state != "nominal":
        raise SystemExit(f"First-band route check ended with macOS thermal state {state}.")
    print(f"macOS thermal state is {state}.")
