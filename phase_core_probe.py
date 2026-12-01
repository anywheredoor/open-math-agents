import argparse
from fractions import Fraction as F
from math import exp, pi, sqrt
from pathlib import Path

from core_profile_fit import multiplicity
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import conjugate, reflected
from fundamental_wave_fit import MeridionalQuadrature
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint


def report_core(modes, samples, frequency, amplitude, lengths):
    assert all(modes.get((-m, n)) == reflected(v) and modes.get((-m, -n)) == conjugate(v)
               for (m, n), v in modes.items())
    velocities = {index: samples.vector(vector) for index, vector in modes.items() if min(index) >= 0}
    for length in lengths:
        weights = [exp(-float(length) * (1 / t - 1) / 8) for t, *_ in samples.points] * 6
        squares = {index: multiplicity(index) * sum(weight * value**2 for weight, value in zip(weights, vector))
                   for index, vector in velocities.items()}
        rates = {index: float(frequency * index[1])**2 * norm for index, norm in squares.items()}
        total = sum(rates.values())
        axis = sum(value for (m, _), value in rates.items() if m == 0)
        nonaxis = sum(value for (m, _), value in squares.items() if m != 0)
        scale = 2 * pi**2 / len(samples.points) * float(amplitude**2) * sqrt(float(length))
        print("squared length", length, "sampled Gaussian phase derivative rms", sqrt(scale * total),
              "axisymmetric fraction of derivative square", axis / total if total else 0.0,
              "Gaussian nonaxisymmetric velocity rms", sqrt(scale * nonaxis), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--scale-squared", type=F, nargs="+", default=[SCALE_SQUARED])
    parser.add_argument("--radial-points", type=int, default=64)
    parser.add_argument("--angular-points", type=int, default=24)
    args = parser.parse_args()
    if min(args.frequency, args.radial_points, args.angular_points, *args.scale_squared) <= 0:
        parser.error("frequency, squared lengths, and quadrature sizes must be positive")
    report_core(read_checkpoint(args.checkpoint), MeridionalQuadrature(args.radial_points, args.angular_points),
                args.frequency, args.amplitude, args.scale_squared)
