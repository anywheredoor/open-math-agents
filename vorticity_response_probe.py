import argparse
from fractions import Fraction as F
from math import comb, copysign, pi, sqrt
from pathlib import Path

from core_profile_fit import (
    MeridionalProjection, add_modes, complex_parts, multiplicity, positive_residual_keys, projected_samples,
    sampled_linearization, sampled_residual,
)
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO_VECTOR, add_vectors, curl, real_scale, shift
from fundamental_wave_fit import MeridionalQuadrature, inner
from helicity_profile_probe import helicity_moments
from modal_response_fit import enstrophy_inner, sampled_minus_laplacian
from second_tail_correction import homogeneous
from swirl_galerkin import SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis, write_checkpoint
from vertical_wave_probe import apply


def localized_vorticity(vector, index, frequency, power):
    pieces = (real_scale((-1)**(degree+1) * comb(power, degree),
                         tuple(apply(lambda p: shift(p, exponent=degree), part) for part in vector))
              for degree in range(1, power+1))
    result = curl(add_vectors(*pieces), index, frequency)
    assert homogeneous(result, 1) == homogeneous(result, 3) == ZERO_VECTOR
    return result


def real_roots(constant, linear, quadratic):
    if not quadratic:
        return [-constant / linear] if linear else []
    discriminant = linear*linear - 4*quadratic*constant
    if discriminant < 0:
        return []
    numerator = -0.5 * (linear + copysign(sqrt(discriminant), linear))
    return [numerator / quadratic, constant / numerator] if numerator else [0.0]


def fit_response(modes, frequency, scale_squared, powers, fundamental_only):
    samples = MeridionalQuadrature(40, 16)
    size = len(samples.points)
    trace, bulk = helicity_moments(modes, frequency, samples)
    target = float(scale_squared * trace) / pi
    base_laplacian = sampled_minus_laplacian(modes, samples, frequency)
    vorticity = {index: samples.vector(curl(v, index, frequency)) for index, v in modes.items()}
    options = []
    for power in powers:
        direction = {index: localized_vorticity(v, index, frequency, power) for index, v in modes.items()
                     if not fundamental_only or tuple(map(abs, index)) == (19, 1)}
        laplacian = sampled_minus_laplacian(direction, samples, frequency)
        omega = {index: samples.vector(curl(direction[index], index, frequency)) for index in laplacian}
        weight = 2 / size
        slope = -weight * sum(multiplicity(index) * (inner(base_laplacian[index], omega[index])
                             + inner(lap, vorticity[index])) for index, lap in laplacian.items())
        curved = -weight * enstrophy_inner(laplacian, omega)
        roots = real_roots(bulk - target, slope, curved)
        minimum = float("-inf")
        if curved > 0:
            minimum = bulk - slope*slope / (4*curved)
        elif slope == curved == 0:
            minimum = bulk
        print("vorticity cutoff power", power, "sampled helicity slope", slope,
              "minimum signed bulk helicity", minimum, "real balance factors", roots, flush=True)
        if roots:
            options.append((power, roots, direction))
    if not options:
        print("no sampled helicity balance at the requested squared length", flush=True)
        return modes

    initial_force = sampled_residual(modes, samples, frequency, scale_squared)
    keys = positive_residual_keys(modes)
    pressure = {index: MeridionalProjection(trace_pressure_basis(index, frequency), samples) for index in keys}
    initial = projected_samples(initial_force, keys, pressure, samples)
    initial_squared = inner(initial, initial)
    if not initial_squared:
        return modes
    background = {index: (complex_parts(samples.vector(v), size), complex_parts(vorticity[index], size))
                  for index, v in modes.items()}
    trials = []
    for power, roots, direction in options:
        linearized = sampled_linearization(background, direction, samples, frequency, scale_squared)
        column = projected_samples(linearized, keys, pressure, samples)
        for factor in roots:
            predicted = initial_squared + 2*factor*inner(initial, column) + factor*factor*inner(column, column)
            trials.append((predicted, power, factor, direction))

    _, power, factor, direction = min(trials, key=lambda option: option[0])
    amount = F(round(factor * 10**10), 10**10)
    candidate = add_modes(modes, direction, amount)
    force = sampled_residual(candidate, samples, frequency, scale_squared)
    selected = projected_samples(force, keys, pressure, samples)
    new_trace, new_bulk = helicity_moments(candidate, frequency, samples)
    assert new_trace == trace
    print("selected vorticity cutoff power", power, "coefficient", amount,
          "sampled projected ratio", sqrt(inner(selected, selected) / initial_squared), flush=True)
    print("sampled enstrophy before and after", enstrophy_inner(base_laplacian, initial_force),
          enstrophy_inner(sampled_minus_laplacian(candidate, samples, frequency), force), flush=True)
    print("direct sampled bulk helicity", new_bulk, "target", target, flush=True)
    return candidate


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--powers", type=int, nargs="+", default=(2, 5, 10))
    parser.add_argument("--fundamental-only", action="store_true")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, *args.powers) <= 0:
        parser.error("frequency, length, and cutoff powers must be positive")
    modes = read_checkpoint(args.checkpoint)
    response = fit_response(modes, args.frequency, args.scale_squared, args.powers, args.fundamental_only)
    write_checkpoint(args.output, response)
