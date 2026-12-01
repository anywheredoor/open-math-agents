#!/usr/bin/env python3
"""Find candidate smaller-unit comparison words for a single Collatz progression."""

import argparse
from collections import deque
import time

from check_lean import thermal_state


def normalize(branch):
    slope, constant = branch
    word = []
    while slope % 2 == 0:
        if constant % 2:
            slope, constant = 3 * slope // 2, (3 * constant + 1) // 2
            word.append("O")
        else:
            slope, constant = slope // 2, constant // 2
            word.append("H")
    return (slope, constant), "".join(word)


def triple(branch):
    return 3 * branch[0], 3 * branch[1]


def inverse_constants(shifted, odd_steps, half_steps, upper, check_limits):
    check_limits()
    if odd_steps == 0:
        if half_steps == 0 and 1 < shifted <= upper and shifted % 2 == 0 and shifted % 3 != 1:
            yield shifted - 1
        return
    if shifted % 3 == 0:
        yield from inverse_constants(2 * shifted // 3, odd_steps - 1, half_steps, upper, check_limits)
    if half_steps:
        yield from inverse_constants(2 * shifted - 1, odd_steps, half_steps - 1, upper, check_limits)


def unit_predecessors(node, source, first_parameter, check_limits):
    # Undo at least one odd shortcut and leave a factor of three in the slope.
    all_odd_slope, constant = node
    odd_steps = 0
    while all_odd_slope % 9 == 0:
        all_odd_slope = 2 * (all_odd_slope // 3)
        odd_steps += 1
        slope = all_odd_slope
        half_steps = 0
        while slope <= source[0]:
            upper = source[1] + (source[0] - slope) * first_parameter
            for before in inverse_constants(constant + 1, odd_steps, half_steps, upper, check_limits):
                yield slope, before
            slope *= 2
            half_steps += 1


def route(source, first_parameter):
    start, _ = normalize(source)
    finish, _ = normalize(triple(source))
    deadline = time.monotonic() + 2
    thermal_check = deadline - 1

    def check_limits():
        nonlocal thermal_check
        now = time.monotonic()
        if now >= deadline:
            raise TimeoutError("Candidate search reached its time limit.")
        if now >= thermal_check:
            if thermal_state(timeout=deadline - now) != "nominal":
                raise RuntimeError("Candidate search stopped because macOS thermals were above nominal or unavailable.")
            thermal_check = deadline

    visited = {start: []}
    queue = deque([start])
    while queue:
        check_limits()
        node = queue.popleft()
        if node == finish:
            return visited[node]
        for charge in unit_predecessors(node, source, first_parameter, check_limits):
            head, _ = normalize(triple(charge))
            if head not in visited:
                visited[head] = visited[node] + [charge]
                queue.append(head)
    return None


def ordinary_word(source, target):
    first, forward = normalize(source)
    last, backward = normalize(target)
    if first != last:
        raise ValueError("The branches have different normal forms.")
    return forward + backward.translate(str.maketrans("OH", "ID"))[::-1]


def comparison_word(source, charges):
    current = source
    words = []
    for charge in charges:
        words.extend((ordinary_word(current, charge), "C"))
        current = triple(charge)
    return "".join(words) + ordinary_word(current, triple(source))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("residue", type=int)
    parser.add_argument("--first-parameter", type=int, default=0)
    args = parser.parse_args()
    if args.modulus not in range(2, 20001, 2) or not 0 < args.residue < args.modulus or not args.residue % 2:
        parser.error("Use an even modulus up to 20000 and an odd positive residue below it.")
    odd_part = args.modulus // (args.modulus & -args.modulus)
    while odd_part % 3 == 0:
        odd_part //= 3
    if odd_part != 1 or args.first_parameter not in range(9):
        parser.error("The modulus must have only prime factors 2 and 3, and the first parameter must be 0 to 8.")
    if thermal_state() != "nominal":
        raise SystemExit("Candidate search deferred because macOS thermals are above nominal or unavailable.")
    source = args.modulus, args.residue
    try:
        charges = route(source, args.first_parameter)
    except (TimeoutError, RuntimeError) as error:
        raise SystemExit(str(error)) from error
    if thermal_state() != "nominal":
        raise SystemExit("Candidate search finished with non-nominal or unavailable macOS thermals.")
    if charges is None:
        print("No route under these slope and constant bounds.")
    else:
        print(comparison_word(source, charges), charges)


if __name__ == "__main__":
    main()
