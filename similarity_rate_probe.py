import argparse
from fractions import Fraction as F
from math import pi, sqrt
from pathlib import Path

from core_profile_fit import complex_parts, sampled_residual
from frequency_profile import potential_and_swirl
from full_profile_residual import ZERO, add_vectors, conjugate, curl, derivative, divergence, shift, times_i
from fundamental_wave_fit import MeridionalQuadrature, inner
from pulsating_swirl_probe import scaled
from rotating_frame_probe import rotating_count, rotating_projection, rotating_projector
from swirl_galerkin import add
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import apply, combination


def mean_potential(vector):
    remaining = scaled(-1, vector[0])
    potential = ZERO
    degree = max((j for part in remaining for _, _, j in part), default=0)
    for j in range(degree, 0, -1):
        # The derivative of t^b z^(j-1) has a term at z^j and one two degrees lower.
        correction = apply(lambda p: {(b - 1, k, j - 1): value / (-2 * (b - 1))
                                     for (b, k, power), value in p.items() if power == j}, remaining)
        potential = combination(potential, correction)
        remaining = combination(remaining, scaled(-1, derivative(correction, 0, "vertical")))
    assert remaining == ZERO
    return (ZERO, potential, ZERO), (ZERO, vector[1], ZERO)


def at_rate(potentials, frequency, rate):
    shift_power = (1 - 2 * rate) / (2 * rate)
    chirp = frequency / (2 * rate)
    fields = {}
    for index, (potential, swirl) in potentials.items():
        scaled_potential = tuple(apply(lambda p: shift(p, exponent=shift_power), part) for part in potential)
        scaled_swirl = tuple(apply(lambda p: shift(p, exponent=shift_power), part) for part in swirl)
        fields[index] = add_vectors(curl(scaled_potential, index, chirp), scaled_swirl)
        assert divergence(fields[index], index, chirp) == ZERO
    return fields, chirp


def generalized_drift(pair, temporal_index, frequency, rate):
    def differentiate(polynomial):
        leading = {(b, k, j): (1 - rate + rate * (k + j - 2 * b)) * value
                   for (b, k, j), value in polynomial.items()}
        lower = {(b + 1, k, j): 2 * rate * b * value for (b, k, j), value in polynomial.items()}
        return add(leading, lower)

    return combination(apply(differentiate, pair),
                       times_i(temporal_index * frequency, apply(lambda p: shift(p, exponent=1), pair)))


def phase_ratio(force, free, test, count):
    def pairing(left):
        return sum(a * b.conjugate() for row, probe in zip(complex_parts(left, count), complex_parts(test, count))
                   for a, b in zip(row, probe))

    denominator = pairing(free)
    return (denominator - pairing(force)) / denominator


def report_rate(fields, chirp, frequency, rate, amplitude, order, radial, angular):
    samples = MeridionalQuadrature(radial, angular, gauss=True)
    zero_length = sampled_residual(fields, samples, chirp, F(0), amplitude)
    vorticity = {index: curl(vector, index, chirp) for index, vector in fields.items() if min(index) >= 0}
    curl_values = {index: samples.vector(vector) for index, vector in vorticity.items()}
    laplace = {index: samples.vector(curl(vector, index, chirp)) for index, vector in vorticity.items()}
    slope = float(1 - 3 * rate / 2) * sum(rotating_count(i) * inner(value, value)
                                           for i, value in curl_values.items())
    intercept = sum(rotating_count(i) * inner(value, zero_length[i]) for i, value in laplace.items())
    length = -intercept / slope
    if length <= 0:
        print("rate", rate, "nonpositive enstrophy length", length, flush=True)
        return

    drift = {index: samples.vector(tuple(generalized_drift(part, index[1], frequency, rate) for part in vector))
             for index, vector in fields.items() if min(index) >= 0}
    entries = {index: ([a + length * b for a, b in zip(values, drift[index])] if index in drift else values)
               for index, values in zero_length.items() if min(index) >= 0}
    projectors = {index: rotating_projector(index, chirp, samples) for index in entries}
    projected = rotating_projection(entries, projectors, samples)
    conversion = pi * sqrt(2 / len(samples.points)) * abs(float(amplitude)) * length**(-0.75)
    value = conversion * sqrt(inner(projected, projected))
    index = order, 1
    free = [a + length * b for a, b in zip(laplace[index], drift[index])]
    phases = []
    for power in (1, 2):
        weighted = tuple(apply(lambda p: shift(p, exponent=power), part) for part in vorticity[index])
        test = samples.vector(curl(weighted, index, chirp))
        phases.append(phase_ratio(entries[index], free, test, len(samples.points)))
    print("rate", rate, "enstrophy length", length, "projected momentum", value, "phase ratios", phases, flush=True)


def main():
    parser = argparse.ArgumentParser(description="Sample a solenoidal continuation in the similarity rate.")
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("rate", type=F, nargs="+")
    parser.add_argument("--frequency", type=F, default=F(6))
    parser.add_argument("--reference-frequency", type=F, default=F(6))
    parser.add_argument("--amplitude", type=F, default=F("323.273286"))
    parser.add_argument("--order", type=int, default=7)
    parser.add_argument("--grid", type=int, nargs=2, default=(36, 14))
    args = parser.parse_args()
    if any(not 0 < rate < F(2, 3) for rate in args.rate):
        parser.error("expected similarity rates between zero and 2/3")
    if not args.amplitude or min(args.grid) < 2:
        parser.error("expected nonzero amplitude and at least two nodes per grid direction")
    base = read_checkpoint(args.checkpoint)
    if any(m != args.order * n or base.get((-m, -n)) != conjugate(vector)
           for (m, n), vector in base.items()) or (args.order, 1) not in base:
        parser.error("expected a conjugate-symmetric single rotating branch")
    potentials = {index: (mean_potential(vector) if index == (0, 0)
                          else potential_and_swirl(vector, index, args.reference_frequency))
                  for index, vector in base.items()}
    assert at_rate(potentials, args.reference_frequency, F(1, 2))[0] == base
    for rate in args.rate:
        fields, chirp = at_rate(potentials, args.frequency, rate)
        report_rate(fields, chirp, args.frequency, rate, args.amplitude, args.order, *args.grid)


if __name__ == "__main__":
    main()
