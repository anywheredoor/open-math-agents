import argparse
from fractions import Fraction as F
from math import pi, sqrt
from pathlib import Path

from core_profile_fit import MeridionalProjection, positive_residual_keys, projected_samples, sampled_modes, sampled_residual
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import similarity_drift
from fundamental_wave_fit import MeridionalQuadrature, inner
from helicity_profile_probe import helicity_moments
from length_scale_fit import sampled_enstrophy_scales
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis


def balance_parameters(trace, bulk, gradient_squared, laplacian_squared, production):
    if not trace or not production:
        return None
    length_squared = pi * bulk / float(trace)
    if length_squared <= 0:
        return None
    amplitude = float(AMPLITUDE) * (length_squared * gradient_squared / 4 + laplacian_squared) / production
    return length_squared, amplitude


def probe(modes, frequency, samples):
    trace, bulk = helicity_moments(modes, frequency, samples)
    if not trace or pi * bulk / float(trace) <= 0:
        print("the sampled helicity equation gives no positive squared length", flush=True)
        return None
    force = sampled_residual(modes, samples, frequency)
    drift = {index: tuple(similarity_drift(part, index[1], frequency) for part in vector)
             for index, vector in modes.items()}
    drift = sampled_modes(drift, samples)
    y_squared, z_squared, production, laplacian = sampled_enstrophy_scales(modes, frequency, force, drift, samples)
    fit = balance_parameters(trace, bulk, y_squared, z_squared, production)
    if fit is None:
        print("sampled nonlinear production vanishes", flush=True)
        return None
    length_squared, amplitude = fit
    print("jointly balanced squared length", length_squared, "signed amplitude", amplitude,
          "sampled production/viscosity at input amplitude", production / z_squared, flush=True)

    keys = positive_residual_keys(modes)
    pressure = {index: MeridionalProjection(trace_pressure_basis(index, frequency), samples) for index in keys}
    dimensions = 6 * len(samples.points)
    zero = [0.0] * dimensions
    factor = amplitude / float(AMPLITUDE)
    balanced = {}
    for index in keys:
        balanced[index] = [length_squared*d + l + factor*(r - float(SCALE_SQUARED)*d - l)
                           for r, d, l in zip(force.get(index, zero), drift.get(index, zero), laplacian.get(index, zero))]
    original = projected_samples(force, keys, pressure, samples)
    values = projected_samples(balanced, keys, pressure, samples)
    scale = pi * sqrt(2 / len(samples.points))
    physical_score = scale * abs(amplitude) * sqrt(inner(values, values)) / length_squared**0.75
    original_score = scale * float(AMPLITUDE) * sqrt(inner(original, original)) / float(SCALE_SQUARED)**0.75
    print("sampled physical residual", physical_score, "starting physical residual", original_score, flush=True)
    return fit


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    args = parser.parse_args()
    if args.frequency <= 0:
        parser.error("the frequency must be positive")
    shape = read_checkpoint(args.checkpoint)
    probe(shape, args.frequency, MeridionalQuadrature(40, 16))
