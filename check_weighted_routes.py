#!/usr/bin/env python3
"""Reproduce an exact reciprocal-charge bound for selected Collatz routes."""

from fractions import Fraction
from math import ceil, lcm
from pathlib import Path
import re
import signal

from check_lean import thermal_state


SELECTED = {
    32: (23,),
    64: (15, 25, 51),
    128: (45, 59, 65, 67, 81, 93, 95, 97, 105),
    256: (33, 35, 63, 73, 125, 129, 147, 177, 219, 235),
    512: (13, 41, 83, 99, 137, 257, 269, 317, 333, 363, 383, 401, 411, 497),
    1024: (131, 141, 145, 169, 205, 211, 229, 255, 267, 273, 369, 419, 427, 483,
           513, 521, 539, 541, 651, 765, 785, 817, 957),
}
STEPS = 28
EXPECTED_POWER_BOUND = Fraction(
    11174745308634262677282350646469409249035755231,
    11417981541647679048466287755595961091061972992,
)


def charge_branches(modulus, residue, word):
    slope, offset = modulus, residue
    charges = set()
    for move in word:
        if move == "H":
            assert slope % 2 == offset % 2 == 0
            slope, offset = slope // 2, offset // 2
        elif move == "D":
            slope, offset = 2 * slope, 2 * offset
        elif move == "O":
            assert slope % 2 == 0 and offset % 2 == 1
            slope, offset = 3 * slope // 2, (3 * offset + 1) // 2
        elif move == "I":
            assert slope % 3 == 0 and offset % 3 == 2
            slope, offset = 2 * slope // 3, (2 * offset - 1) // 3
        elif move == "C":
            assert 0 < slope <= modulus and 0 < offset < residue
            assert slope % 6 == 0 and offset % 2 == 1 and offset % 3 != 0
            charges.add((slope, offset))
            slope, offset = 3 * slope, 3 * offset
        else:
            raise ValueError(f"Unknown comparison move {move!r}")
    assert (slope, offset) == (3 * modulus, 3 * residue)
    return charges


def configurations(words, binary_period):
    packets = [[] for _ in range(binary_period)]
    for (modulus, residue), word in words.items():
        for slope, offset in charge_branches(modulus, residue, word):
            power_two = slope & -slope
            power_three = slope // power_two
            assert modulus % power_two == 0
            inverse = pow(power_three, -1, binary_period)
            ternary_period = 3 * power_three
            valid_residues = [(offset + slope * t) % ternary_period
                              for t in range(3) if (modulus * t + residue) % 3]
            load = slope * (binary_period // modulus)
            for target in range(offset % power_two, binary_period, power_two):
                t = ((target - offset) // power_two) * inverse
                source = (residue + modulus * t) % binary_period
                # The tag distinguishes different maps with the same projected source.
                term = (source, load, (modulus, residue, slope, offset))
                for ternary_residue in valid_residues:
                    packets[target].append((ternary_period, ternary_residue, term))

    result = []
    for packet in packets:
        period = lcm(*(part for part, _, _ in packet))
        active = [set() for _ in range(period)]
        for part, residue, term in packet:
            for target in range(residue, period, part):
                active[target].add(term)
        distinct = set(map(frozenset, active))
        # Nonnegative weights allow us to discard subsets of other configurations.
        maximal = []
        for candidate in sorted(distinct, key=len, reverse=True):
            if not any(candidate <= prior for prior in maximal):
                maximal.append(candidate)
        result.append([tuple((source, load) for source, load, _ in candidate)
                       for candidate in maximal])
    return result


def apply_load(options, weight):
    return [max(sum(load * weight[source] for source, load in candidate)
                for candidate in target_options) for target_options in options]


def direct_load(words, binary_period, potential):
    maps = [(modulus, residue, slope, offset) for (modulus, residue), word in words.items()
            for slope, offset in charge_branches(modulus, residue, word)]
    period = lcm(binary_period, *(3 * slope for _, _, slope, _ in maps))
    assert period <= 1_000_000
    totals = [0] * period
    for modulus, residue, slope, offset in maps:
        assert modulus * (period // slope) % binary_period == 0
        weight = slope * (binary_period // modulus)
        for target in range(offset % slope, period, slope):
            source = modulus * ((target - offset) // slope) + residue
            if source % 3:
                totals[target] += weight * potential[source % binary_period]
    return [max(totals[target::binary_period]) for target in range(binary_period)]


def verify():
    path = Path(__file__).with_name("SmallerUnitRoutes.lean")
    source = path.read_text().split("private def smallerUnitRoutes", 1)[0]
    catalogue = {(int(modulus), int(residue)): word for modulus, residue, word in
                 re.findall(r'⟨([0-9]+), ([0-9]+), "([HODIC]+)"⟩', source)}
    selected = {(modulus, residue) for modulus, residues in SELECTED.items() for residue in residues}
    assert len(catalogue) == 70 and len(selected) == 60
    assert selected <= catalogue.keys()
    binary_period = lcm(*SELECTED)
    assert binary_period == 1024
    covered = set()
    for modulus, residue in selected:
        assert residue % 2 == 1 and 0 < residue < modulus
        residues = set(range(residue, binary_period, modulus))
        assert covered.isdisjoint(residues)
        covered.update(residues)
    coverage = Fraction(len(covered), binary_period // 2)
    assert coverage == Fraction(243, 512)

    words = {key: catalogue[key] for key in selected}
    options = configurations(words, binary_period)
    ones = [1] * binary_period
    value = ones
    potential = [0] * binary_period
    for step in range(STEPS):
        factor = binary_period ** (STEPS - 1 - step)
        potential = [acc + factor * item for acc, item in zip(potential, value)]
        value = apply_load(options, value)
    first_power = Fraction(max(apply_load(options, ones)), binary_period)
    power_bound = Fraction(max(value), binary_period ** STEPS)
    assert power_bound == EXPECTED_POWER_BOUND < 1
    one_step = apply_load(options, potential)
    assert one_step == direct_load(words, binary_period, potential)
    potential_ratio = max(Fraction(load, binary_period * weight)
                          for load, weight in zip(one_step, potential))
    assert potential_ratio < 1
    offset_excess = max(Fraction(0), *(
        Fraction(modulus * (offset + 1) - slope * (residue + 1), slope)
        for (modulus, residue), word in words.items()
        for slope, offset in charge_branches(modulus, residue, word)
    ))
    # Every failed cofactor q satisfies 3*q >= the least nonconvergent start.
    # This threshold absorbs the affine intercept into half the contraction margin.
    threshold = ceil(6 * offset_excess * potential_ratio / (1 - potential_ratio))
    print(f"{len(selected)} checked route rows cover {coverage} of the odd units.")
    print(f"Unweighted load is at most {first_power}.")
    print(f"The {STEPS}-step load is at most {power_bound} < 1.")
    print(f"The integer potential gives a strict one-step contraction ({float(potential_ratio):.8f}).")
    print(f"Affine intercept correction uses at most half the margin for a least failure of {threshold} or larger.")


def quit_on_timeout(*_):
    raise SystemExit("Bounded route check stopped at the time limit.")


if __name__ == "__main__":
    if thermal_state() != "nominal":
        raise SystemExit("Route check deferred because macOS thermals were above nominal or unavailable.")
    signal.signal(signal.SIGALRM, quit_on_timeout)
    signal.alarm(3)
    verify()
    signal.alarm(0)
    final_state = thermal_state()
    if final_state != "nominal":
        raise SystemExit(f"Route check ended with macOS thermal state {final_state}.")
    print(f"macOS thermal state is {final_state}.")
