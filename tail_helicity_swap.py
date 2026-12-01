import argparse
from fractions import Fraction as F
from math import pi, sqrt
from pathlib import Path

from core_profile_fit import add_modes, multiplicity
from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO_VECTOR, curl, norm_squared, spatial_inner
from fundamental_wave_fit import MeridionalQuadrature, inner
from helicity_core_fit import vertical_parity
from helicity_profile_probe import helicity_moments, rounded_enclosure
from preconditioned_profile_residual import free_action
from second_tail_correction import canonical_vector, homogeneous, regularized_correction
from swirl_galerkin import SCALE_SQUARED
from trace_profile_fit import read_checkpoint, write_checkpoint
from vertical_wave_probe import PI


def odd_tail_increment(modes, frequency, power):
    increment = {}
    for index, velocity in modes.items():
        leading = vertical_parity(homogeneous(velocity, 1), 1)
        if leading != ZERO_VECTOR:
            leading = canonical_vector(leading, index[0], 1)
            correction = regularized_correction(leading, index, power, frequency, degree=1)
            assert vertical_parity(correction, 1) == correction
            increment[index] = correction
    return increment


def tail_moments(modes, increment, frequency, length_squared, samples, exact):
    zero = interval(0) if exact else 0.0
    slope, gradient_squared, laplacian_squared, force_squared = [zero] * 4
    weight = 2 / len(samples.points)
    for index, correction in increment.items():
        if min(index) < 0:
            continue
        count = multiplicity(index)
        vorticity = curl(correction, index, frequency)
        minus_laplacian = curl(vorticity, index, frequency)
        base_vorticity = curl(modes[index], index, frequency)
        free_residual = free_action(correction, index, 1, frequency, length_squared)
        if exact:
            slope -= 2 * count * spatial_inner(minus_laplacian, base_vorticity)
            gradient_squared += count * norm_squared(vorticity)
            laplacian_squared += count * norm_squared(minus_laplacian)
            force_squared += count * norm_squared(free_residual)
        else:
            omega, lap, base_omega, source = map(samples.vector, (vorticity, minus_laplacian, base_vorticity, free_residual))
            base_lap = samples.vector(curl(base_vorticity, index, frequency))
            slope -= weight * count * (inner(lap, base_omega) + inner(base_lap, omega))
            gradient_squared += weight * count * inner(omega, omega)
            laplacian_squared += weight * count * inner(lap, lap)
            force_squared += weight * count * inner(source, source)
    return slope, gradient_squared, laplacian_squared, force_squared


def balanced_tail_coefficient(trace, bulk, slope, length_squared, exact):
    target = interval(length_squared * trace) / PI if exact else float(length_squared * trace) / pi
    denominator = target - slope
    if exact:
        if denominator.low <= 0 <= denominator.high:
            return None
        bounds = (bulk - target) / denominator
        choice = ((bounds.low + bounds.high) / 2).limit_denominator(10**9)
        print("exact interval for tail coefficient", *rounded_enclosure(bounds), flush=True)
        return choice
    return F(str((bulk - target) / denominator)).limit_denominator(10**9) if denominator else None


def fit_tail(modes, frequency, length_squared, powers, exact):
    samples = MeridionalQuadrature(40, 16)
    trace, bulk = helicity_moments(modes, frequency, samples, exact)
    if not trace:
        print("the tail helicity is zero", flush=True)
        return modes
    best = None
    for power in powers:
        increment = odd_tail_increment(modes, frequency, power)
        slope, gradient, laplacian, force = tail_moments(modes, increment, frequency, length_squared, samples, exact)
        coefficient = balanced_tail_coefficient(trace, bulk, slope, length_squared, exact)
        if coefficient is None:
            print("cutoff power", power, "no nonzero balance denominator verified", flush=True)
            continue
        gradient, laplacian, force = (bound.high if exact else bound for bound in (gradient, laplacian, force))
        change = abs(float(coefficient)) * sqrt(gradient)
        print("cutoff power", power, "odd-tail factor", 1+coefficient, "gradient change divided by pi", change,
              "Laplacian change divided by pi", abs(float(coefficient))*sqrt(laplacian),
              "free residual change divided by pi", abs(float(coefficient))*sqrt(force), flush=True)
        if best is None or change < best[0]:
            best = change, power, coefficient, increment
    if best is None:
        return modes
    _, power, coefficient, increment = best
    result = add_modes(modes, increment, coefficient)
    new_trace, new_bulk = helicity_moments(result, frequency, samples, exact)
    assert new_trace == (1 + coefficient) * trace
    if exact:
        defect = interval(length_squared * new_trace) / PI - new_bulk
        print("selected cutoff", power, "exact helicity defect divided by pi squared", *rounded_enclosure(defect), flush=True)
    else:
        print("selected cutoff", power, "sampled helicity defect divided by pi squared",
              float(length_squared * new_trace)/pi-new_bulk, flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--powers", type=int, nargs="+", default=(4, 12, 24))
    parser.add_argument("--exact", action="store_true")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, *args.powers) <= 0:
        parser.error("frequency, length, and cutoff powers must be positive")
    modes = read_checkpoint(args.checkpoint)
    result = fit_tail(modes, args.frequency, args.scale_squared, args.powers, args.exact)
    write_checkpoint(args.output, result)
