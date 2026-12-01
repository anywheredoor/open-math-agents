import argparse
from fractions import Fraction as F
from pathlib import Path

from core_profile_fit import complex_parts, multiplicity
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (
    add_vectors, combination, curl, derivative, over_r, real_scale, scaled, times_i,
)
from fundamental_wave_fit import MeridionalQuadrature
from swirl_galerkin import AMPLITUDE
from trace_profile_fit import read_checkpoint


def derivatives(vector, index, frequency):
    m, n = index
    radial, azimuthal, vertical = vector
    r = tuple(derivative(part, n, "radial", frequency) for part in vector)
    z = tuple(derivative(part, n, "vertical", frequency) for part in vector)
    theta = (combination(times_i(m, over_r(radial)), scaled(-1, over_r(azimuthal))),
             combination(times_i(m, over_r(azimuthal)), over_r(radial)), times_i(m, over_r(vertical)))
    return r, theta, z


def advection(index, fields, gradient, weights):
    target = [[0j] * len(weights) for _ in range(3)]
    for (m, n), velocity in fields.items():
        other = index[0] - m, index[1] - n
        if other not in gradient:
            continue
        for part, derivative in zip(velocity, gradient[other]):
            for result, column in zip(target, derivative):
                for j, (a, b, weight) in enumerate(zip(part, column, weights)):
                    result[j] += a * b / weight
    return target


def real_inner(left, right):
    return sum((a.conjugate() * b).real for a, b in zip(left, right))


def sampled_moments(modes, frequency, samples):
    weights = [point[3] for point in samples.points]

    def evaluate(vector):
        return complex_parts(samples.vector(vector), len(weights))

    fields = {index: evaluate(vector) for index, vector in modes.items()}
    gradient = {index: tuple(map(evaluate, derivatives(vector, index, frequency)))
                for index, vector in modes.items()}
    moments = [[0.0] * 7 for _ in range(2)]
    for index, vector in modes.items():
        if min(index) < 0:
            continue
        total_laplacian = real_scale(-1, curl(curl(vector, index, frequency), index, frequency))
        vertical_laplacian = tuple(derivative(derivative(part, index[1], "vertical", frequency),
                                               index[1], "vertical", frequency) for part in vector)
        horizontal = evaluate(add_vectors(total_laplacian, real_scale(-1, vertical_laplacian)))
        vertical = evaluate(vertical_laplacian)
        nonlinear = advection(index, fields, gradient, weights)
        count = multiplicity(index)
        for axis, (v, h, z, n) in enumerate(zip(fields[index], horizontal, vertical, nonlinear)):
            entries = (-real_inner(v, h), -real_inner(v, z), real_inner(h, h), real_inner(h, z),
                       real_inner(z, z), real_inner(h, n), real_inner(z, n))
            row = moments[int(axis == 2)]
            for j, entry in enumerate(entries):
                row[j] += count * entry
    return moments


def enstrophy_balance(moments, squared_aspect, amplitude=AMPLITUDE):
    y_squared, z_squared, production = 0.0, 0.0, 0.0
    for weight, row in zip((1.0, squared_aspect), moments):
        grad_h, grad_z, lap_h, lap_mixed, lap_z, nonlinear_h, nonlinear_z = row
        y_squared += weight * (grad_h + grad_z / squared_aspect)
        z_squared += weight * (lap_h + 2*lap_mixed / squared_aspect + lap_z / squared_aspect**2)
        production += weight * (nonlinear_h + nonlinear_z / squared_aspect)
    return float(amplitude) * production / z_squared, 4 * (float(amplitude) * production - z_squared) / y_squared


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("squared_aspects", type=float, nargs="+")
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    args = parser.parse_args()
    if min(args.frequency, *args.squared_aspects) <= 0:
        parser.error("frequency and squared aspect ratios must be positive")
    shape = read_checkpoint(args.checkpoint)
    moments = sampled_moments(shape, args.frequency, MeridionalQuadrature(40, 16))
    horizontal, vertical = moments
    production_polynomial = horizontal[6], horizontal[5] + vertical[6], vertical[5]
    print("sampled production quadratic coefficients in increasing order", production_polynomial, flush=True)
    for aspect in args.squared_aspects:
        ratio, scale = enstrophy_balance(moments, aspect)
        print("squared aspect", aspect, "production/viscosity", ratio, "enstrophy length squared", scale, flush=True)
