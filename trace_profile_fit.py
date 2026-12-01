import argparse
import json
from fractions import Fraction as F
from pathlib import Path

from core_profile_fit import (
    MeridionalProjection, add_modes, fit_profile, pressure_gradients, radial_envelope,
    report_verified_profile, residual, symmetric_modes,
)
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, ZERO_VECTOR, curl, multiply
from fundamental_wave_fit import MeridionalQuadrature
from second_tail_correction import correct_profile, homogeneous
from wave_energy_probe import spherical_weight


FUNDAMENTAL = (19, 1)


def read_checkpoint(path):
    return {
        tuple(index): tuple(tuple({(F(b), k, j): F(value) for b, k, j, value in polynomial}
                                  for polynomial in part) for part in vector)
        for index, vector in json.loads(path.read_text())
    }


def write_checkpoint(path, modes):
    payload = [
        (index, [[[(str(b), k, j, str(value)) for (b, k, j), value in sorted(polynomial.items())]
                  for polynomial in part] for part in vector])
        for index, vector in sorted(modes.items())
    ]
    path.write_text(json.dumps(payload))


def trace_overlap(left, right):
    left = homogeneous(left.get(FUNDAMENTAL, ZERO_VECTOR), 1)
    right = homogeneous(right.get(FUNDAMENTAL, ZERO_VECTOR), 1)
    result = F(0)
    for a, b in zip(left, right):
        for left_component, right_component in zip(a, b):
            for (_, k, j), coefficient in multiply(left_component, right_component).items():
                if j % 2 == 0:
                    assert k % 2 == 0
                    result += coefficient * spherical_weight(j // 2, k // 2)
    return result


def trace_directions():
    for b, window in ((1, 0), (2, 5), (3, 18)):
        envelope = radial_envelope(b, 1, 1, window)
        yield {(0, 0): curl((ZERO, (envelope, {}), ZERO), (0, 0))}
        swirl = radial_envelope(F(b) + F(1, 2), 1, 1, window)
        yield {(0, 0): (ZERO, (swirl, {}), ZERO)}
    for b, window in ((1, 0), (2, 8), (3, 18)):
        envelope = radial_envelope(b, 1, 1, window)
        yield symmetric_modes(curl((ZERO, (envelope, {}), ZERO), (0, 2)), (0, 2))
        swirl = radial_envelope(F(b) + F(1, 2), 1, 1, window)
        yield symmetric_modes((ZERO, ({}, swirl), ZERO), (0, 2))
    for right in (True, False):
        radial_power = 19 if right else 20
        for offset, window in ((0, 0), (1, 4), (2, 24)):
            for parity in (0, 1):
                b = F(radial_power + parity, 2) + offset
                envelope = radial_envelope(b, radial_power, parity, window)
                for pair in ((envelope, {}), ({}, envelope)):
                    potential = (ZERO, ZERO, pair) if right else (ZERO, pair, ZERO)
                    yield symmetric_modes(curl(potential, FUNDAMENTAL), FUNDAMENTAL)
    for n in (0, 2):
        for right in (True, False):
            radial_power = 38 if right else 39
            parity = int(n == 0)
            b = F(radial_power + parity, 2) + 1
            pair = radial_envelope(b, radial_power, parity, 4), {}
            potential = (ZERO, ZERO, pair) if right else (ZERO, pair, ZERO)
            yield symmetric_modes(curl(potential, (38, n)), (38, n))


def constrained_directions(reference):
    directions = list(trace_directions())
    overlaps = [trace_overlap(reference, direction) for direction in directions]
    pivot = max(range(len(overlaps)), key=lambda i: abs(overlaps[i]))
    assert overlaps[pivot]
    result = []
    for i, (overlap, direction) in enumerate(zip(overlaps, directions)):
        if i == pivot:
            continue
        if overlap:
            direction = add_modes(direction, directions[pivot], -overlap / overlaps[pivot])
        assert trace_overlap(reference, direction) == 0
        result.append(direction)
    return result


def trace_pressure_basis(index, frequency=FREQUENCY):
    if index == (0, 2):
        return pressure_gradients(index, offsets=(0, 1, 2, 3, 5, 8, 12), parities=(0, 2, 4), frequency=frequency)
    return pressure_gradients(index, frequency=frequency)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--iterations", type=int, default=2)
    parser.add_argument("--verify-only", action="store_true", help="read the saved selection and verify it without refitting")
    args = parser.parse_args()
    reference = read_checkpoint(args.checkpoint)
    overlap = trace_overlap(reference, reference)
    assert overlap > 0
    def save_selection(modes):
        assert trace_overlap(reference, modes) == overlap
        write_checkpoint(args.output, modes)
        print("rational selection saved before exact residual evaluation", flush=True)

    if args.verify_only:
        fitted = read_checkpoint(args.output)
        assert trace_overlap(reference, fitted) == overlap
        samples = MeridionalQuadrature(40, 16)
        force = residual(fitted)
        pressure = {index: MeridionalProjection(trace_pressure_basis(index), samples)
                    for index in force if min(index) >= 0}
        report_verified_profile(fitted, force, pressure, samples)
    else:
        directions = constrained_directions(reference)
        print("normalized trace squared", float(overlap), "directions", len(directions), flush=True)
        fitted = fit_profile(reference, directions, args.iterations, minimum_decay=1, verify_initial=False,
                             save_selection=save_selection, pressure_basis=trace_pressure_basis)
    repaired = correct_profile(fitted, cutoff_power=0)
    for index, vector in fitted.items():
        assert homogeneous(repaired[index], 1) == homogeneous(vector, 1)


if __name__ == "__main__":
    main()
