import argparse
from fractions import Fraction as F
from math import sqrt
from pathlib import Path

from core_profile_fit import (
    MeridionalProjection, add_modes, complex_parts, gram_fit, projected_samples,
    sampled_linearization, sampled_residual,
)
from counterrotating_mean_probe import FREQUENCY
from frequency_profile import profile_at_frequency
from full_profile_residual import curl
from fundamental_wave_fit import MeridionalQuadrature, inner
from trace_profile_fit import (
    constrained_directions, read_checkpoint, trace_overlap, trace_pressure_basis, write_checkpoint,
)
from verify_profile_checkpoint import verify_checkpoint


def sampled_projection(modes, frequency, keys, samples):
    pressure = {index: MeridionalProjection(trace_pressure_basis(index, frequency), samples) for index in keys}
    force = sampled_residual(modes, samples, frequency)
    return projected_samples(force, keys, pressure, samples), pressure


def fit_joint_step(modes, reference):
    assert trace_overlap(reference, modes) == trace_overlap(reference, reference) > 0
    directions = constrained_directions(reference)
    velocity_keys = set(modes).union(*(direction.keys() for direction in directions))
    force_keys = velocity_keys | {(a + b, n + k) for a, n in velocity_keys for b, k in velocity_keys}
    keys = sorted(key for key in force_keys if min(key) >= 0)
    samples = MeridionalQuadrature(40, 16)

    values, pressure = sampled_projection(modes, FREQUENCY, keys, samples)
    squared = inner(values, values)
    print("starting sampled projected residual score", sqrt(squared), flush=True)
    size = len(samples.points)
    background = {index: (complex_parts(samples.vector(vector), size),
                          complex_parts(samples.vector(curl(vector, index)), size))
                  for index, vector in modes.items()}
    columns = [projected_samples(sampled_linearization(background, direction, samples), keys, pressure, samples)
               for direction in directions]

    # Both end-point evaluations include the pressure projection at their own frequency.
    radius = F(1, 100)
    detuned_samples = []
    for frequency in (FREQUENCY - radius, FREQUENCY + radius):
        detuned = profile_at_frequency(modes, frequency, trace_reference=reference)
        projected, _ = sampled_projection(detuned, frequency, keys, samples)
        detuned_samples.append(projected)
    lower, upper = detuned_samples
    columns.append([(b - a) / float(2 * radius) for a, b in zip(lower, upper)])
    fit = gram_fit(columns, values)
    # Keep the first joint step inside the frequency range already surveyed.
    scale = 1 / max(1.0, abs(fit[-1]))
    denominator = 10**10
    for trial in range(7):
        step = [F(round(value * scale * denominator / 2**trial), denominator) for value in fit]
        frequency = FREQUENCY + step[-1]
        candidate = modes
        for amount, direction in zip(step[:-1], directions):
            if amount:
                candidate = add_modes(candidate, direction, amount)
        candidate = profile_at_frequency(candidate, frequency, trace_reference=reference)
        projected, _ = sampled_projection(candidate, frequency, keys, samples)
        new_squared = inner(projected, projected)
        if new_squared < squared:
            print("accepted frequency", frequency, "sampled projected residual score", sqrt(new_squared),
                  "sampled norm fraction", sqrt(new_squared / squared), flush=True)
            return candidate, frequency
    print("joint step had no sampled decrease", flush=True)
    return modes, FREQUENCY


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reference = read_checkpoint(args.reference)
    modes = read_checkpoint(args.checkpoint)
    fitted, frequency = fit_joint_step(modes, reference)
    write_checkpoint(args.output, fitted)
    print("saved rational joint selection at frequency", frequency, flush=True)
    if args.verify:
        verify_checkpoint(fitted, frequency)
