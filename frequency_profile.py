import argparse
from fractions import Fraction as F
from math import isqrt, sqrt
from pathlib import Path

from core_profile_fit import MeridionalProjection, projected_samples, residual, sampled_residual, verified_raw_upper
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, add_vectors, conjugate, curl, derivative, divergence, real_scale, reflected, shift, times_i
from fundamental_wave_fit import MeridionalQuadrature, inner
from pulsating_swirl_probe import scaled
from trace_profile_fit import read_checkpoint, trace_overlap, trace_pressure_basis, write_checkpoint
from vertical_wave_probe import apply, combination


def axisymmetric_potential(radial, n, frequency):
    remaining = scaled(-1, radial)
    azimuthal = ZERO
    vertical_degree = max((j for part in radial for _, _, j in part), default=0)
    for degree in range(0, vertical_degree, 2):
        # The derivative of z^(j+1)P(t_0) contributes only at degrees j and j+2.
        term = apply(lambda p: {(b, k, j + 1): value / (j + 1) for (b, k, j), value in p.items()
                                if j == degree}, remaining)
        remaining = combination(remaining, scaled(-1, derivative(term, n, "vertical", frequency)))
        azimuthal = combination(azimuthal, term)
    assert remaining == ZERO
    return azimuthal


def potential_and_swirl(vector, index, reference):
    m, n = index
    radial, angular, vertical = vector
    if m:
        radial_potential = times_i(F(1, m), apply(lambda p: shift(p, r_power=1), vertical))
        axial_potential = times_i(F(-1, m), apply(lambda p: shift(p, r_power=1), radial))
        potential, swirl = (radial_potential, ZERO, axial_potential), (ZERO, ZERO, ZERO)
    else:
        potential = ZERO, axisymmetric_potential(radial, n, reference), ZERO
        swirl = ZERO, angular, ZERO
    assert add_vectors(curl(potential, index, reference), swirl) == vector
    return potential, swirl


def profile_at_frequency(modes, frequency, reference=FREQUENCY, trace_reference=None):
    result = {}
    for index, vector in modes.items():
        if index[1]:
            potential, swirl = potential_and_swirl(vector, index, reference)
            vector = add_vectors(curl(potential, index, frequency), swirl)
        assert divergence(vector, index, frequency) == ZERO
        assert all(2*b-k-j >= 1 and (2*b-k-j-1) % 2 == 0
                   for part in vector for polynomial in part for b, k, j in polynomial)
        result[index] = vector
    for (m, n), vector in result.items():
        assert result[-m, n] == reflected(vector)
        assert result[-m, -n] == conjugate(vector)
    if trace_reference is not None:
        target = trace_overlap(trace_reference, trace_reference)
        actual = trace_overlap(trace_reference, result)
        assert target > 0 and actual > 0
        result = {index: real_scale(target / actual, vector) for index, vector in result.items()}
        assert trace_overlap(trace_reference, result) == target
    return result


def sampled_frequency_score(modes, frequency, samples, trace_reference=None):
    candidate = profile_at_frequency(modes, frequency, trace_reference=trace_reference)
    force = sampled_residual(candidate, samples, frequency)
    keys = sorted(index for index in force if min(index) >= 0)
    pressure = {index: MeridionalProjection(trace_pressure_basis(index, frequency), samples) for index in keys}
    values = projected_samples(force, keys, pressure, samples)
    return sqrt(inner(values, values))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("frequency", nargs="*", type=F, default=(F(17), FREQUENCY, F(18)))
    parser.add_argument("--trace-reference", type=Path, help="preserve the fundamental angular pairing with this checkpoint")
    parser.add_argument("--output", type=Path, help="save the rational selection at the best sampled frequency")
    parser.add_argument("--verify-best", action="store_true")
    args = parser.parse_args()
    if any(frequency <= 0 for frequency in args.frequency):
        parser.error("frequencies must be positive")
    modes = read_checkpoint(args.checkpoint)
    assert profile_at_frequency(modes, FREQUENCY) == modes
    trace_reference = read_checkpoint(args.trace_reference) if args.trace_reference else None
    samples = MeridionalQuadrature(40, 16)
    scores = []
    for frequency in args.frequency:
        score = sampled_frequency_score(modes, frequency, samples, trace_reference)
        scores.append((score, frequency))
        print("frequency", frequency, "sampled projected residual score", score, flush=True)
    if args.output or args.verify_best:
        _, frequency = min(scores)
        chosen = profile_at_frequency(modes, frequency, trace_reference=trace_reference)
    if args.output:
        write_checkpoint(args.output, chosen)
        print("rational selection saved at frequency", frequency, flush=True)
    if args.verify_best:
        force = residual(chosen, frequency)
        pressure = {index: MeridionalProjection(trace_pressure_basis(index, frequency), samples)
                    for index in force if min(index) >= 0}
        squared = verified_raw_upper(force, pressure, samples, frequency)
        print("frequency", frequency, "certified projected residual upper bound",
              1 + isqrt(squared.numerator // squared.denominator), flush=True)
