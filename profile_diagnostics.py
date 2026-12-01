import argparse
from fractions import Fraction as F
from math import gcd, pi, sqrt
from pathlib import Path

from core_profile_fit import MeridionalProjection, multiplicity, sampled_residual
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import curl
from fundamental_wave_fit import MeridionalQuadrature, inner
from modal_response_fit import VELOCITY_DUAL_SECTORS, enstrophy_inner, sampled_minus_laplacian
from phase_core_probe import report_core
from preconditioned_profile_residual import SampledWeightedVelocityDual
from rotation_order_probe import trace_square
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis


def report_diagnostics(modes, samples, frequency, scale_squared, amplitude, momentum_projectors, dual_projectors,
                       dual_pressure):
    force = sampled_residual(modes, samples, frequency, scale_squared, amplitude)
    momentum = 0.0
    for index, values in force.items():
        if min(index) >= 0:
            if index not in momentum_projectors:
                momentum_projectors[index] = MeridionalProjection(trace_pressure_basis(index, frequency), samples)
            projected = momentum_projectors[index].complement(values)
            momentum += multiplicity(index) * inner(projected, projected)

    laplacian = sampled_minus_laplacian(modes, samples, frequency)
    enstrophy = enstrophy_inner(laplacian, force)
    viscous = sum(multiplicity(index) * inner(values, values) for index, values in laplacian.items())
    gradient = 0.0
    for index, vector in modes.items():
        if min(index) >= 0:
            vorticity = samples.vector(curl(vector, index, frequency))
            gradient += multiplicity(index) * inner(vorticity, vorticity)
    production = viscous + float(scale_squared) * gradient / 4 - enstrophy

    order = gcd(*(m for m, _ in modes)) or 1
    dual_indices = sorted({(m // 19 * order, n) for m, n in VELOCITY_DUAL_SECTORS}.intersection(force))
    mild = 0.0
    for index in dual_indices:
        if index not in dual_projectors:
            dual_projectors[index] = SampledWeightedVelocityDual(index, samples, frequency, scale_squared, dual_pressure)
        projected = dual_projectors[index].complement(force[index])
        mild += multiplicity(index) * inner(projected, projected)

    amplitude_size = abs(float(amplitude))
    length = sqrt(float(scale_squared))
    volume_factor = pi * sqrt(2 / len(samples.points))
    print("sampled momentum score", sqrt(momentum), "physical estimate",
          volume_factor * amplitude_size * sqrt(momentum) / length**1.5, flush=True)
    print("sampled enstrophy defect", enstrophy, "physical estimate",
          (volume_factor * amplitude_size)**2 * enstrophy / length**3, flush=True)
    if viscous:
        print("sampled nonlinear production divided by viscous dissipation", production / viscous, flush=True)
    print("sampled weighted velocity dual score", sqrt(mild), "physical estimate",
          volume_factor * amplitude_size * sqrt(length * mild), flush=True)
    report_core(modes, samples, frequency, amplitude, [scale_squared])
    print("nonaxisymmetric trace norm divided by common amplitude and sphere factor",
          sqrt(float(trace_square(modes))), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoints", nargs="+", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--radial-points", type=int, default=40)
    parser.add_argument("--angular-points", type=int, default=16)
    parser.add_argument("--dual-pressure", action="store_true", help="include gradients in the weighted dual tests")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, args.radial_points, args.angular_points) <= 0:
        parser.error("the frequency, scale and counts must be positive")
    samples = MeridionalQuadrature(args.radial_points, args.angular_points)
    momentum_projectors, dual_projectors = {}, {}
    for checkpoint in args.checkpoints:
        print(checkpoint, flush=True)
        report_diagnostics(read_checkpoint(checkpoint), samples, args.frequency, args.scale_squared, args.amplitude,
                           momentum_projectors, dual_projectors, args.dual_pressure)
