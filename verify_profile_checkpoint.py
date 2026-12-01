import argparse
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from core_profile_fit import (MeridionalProjection, multiplicity, positive_residual_keys, pressure_gradients, residual,
                              sampled_residual, symmetric_modes, verified_raw_upper)
from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (ZERO, ZERO_VECTOR, conjugate, divergence, norm_squared, reflected,
                                   residual_coefficient, similarity_drift, spatial_inner)
from fundamental_wave_fit import MeridionalQuadrature
from preconditioned_profile_residual import dual_basis
from second_tail_correction import correct_profile, homogeneous
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis
from vertical_wave_probe import PI


def decimal_root_bound(squared, digits, *, strict_upper):
    denominator = 10**digits
    rounded = isqrt((squared.numerator * denominator**2) // squared.denominator) + int(strict_upper)
    integer, fractional = divmod(rounded, denominator)
    return f"{integer}.{fractional:0{digits}d}" if digits else str(integer)


def tested_projection_lower(force, force_samples, samples, frequency, scale_squared, amplitude, *, rotating_branch):
    lower = F(0)
    for index, vector in force.items():
        if min(index) < 0:
            continue
        tests = MeridionalProjection(dual_basis(index, frequency, True, unrestricted_mean=rotating_branch), samples)
        values = samples.vector(vector) if force_samples is None else force_samples[index]
        test = tests.rational_projection(values)
        if test == ZERO_VECTOR:
            continue
        assert divergence(test, index, frequency) == ZERO
        pairing = spatial_inner(vector, test)
        absolute = max(F(0), pairing.low, -pairing.high)
        if absolute:
            count = (1 if index == (0, 0) else 2) if rotating_branch else multiplicity(index)
            lower += count * absolute**2 / norm_squared(test).high
        print("exact solenoidal test pairing completed", index, flush=True)
    return lower * amplitude**2 * PI.low**2 / (scale_squared * sqrt_upper(scale_squared, 10**10))


def length_upper_bounds(modes, force, squared_upper, lengths, frequency, scale_squared, amplitude, indices, *,
                        reflecting=True):
    assert all(modes.get((-m, -n)) == conjugate(v) and (not reflecting or modes.get((-m, n)) == reflected(v))
               for (m, n), v in modes.items())
    drift_squared, cross = interval(0), interval(0)
    for index, velocity in modes.items():
        if min(index) < 0 or (indices is not None and index not in indices):
            continue
        drift = tuple(similarity_drift(part, index[1], frequency) for part in velocity)
        assert divergence(drift, index, frequency) == ZERO
        count = multiplicity(index) if reflecting else (1 if index == (0, 0) else 2)
        drift_squared += count * norm_squared(drift)
        if index in force:
            cross += count * spatial_inner(force[index], drift)
        print("exact length pairing completed", index, flush=True)
    center = squared_upper * scale_squared * sqrt_upper(scale_squared, 10**10) / (amplitude**2 * PI.low**2)
    for length in lengths:
        delta = length - scale_squared
        dimensionless = center + (2 * delta * cross + delta**2 * drift_squared).high
        assert dimensionless >= 0
        yield length, dimensionless * amplitude**2 * PI.high**2 * sqrt_upper(1 / length, 10**10) / length


def verify_checkpoint(modes, frequency, indices=None, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE, *,
                      additional_lengths=(), sample_unexpanded_force=False, rotating_branch=False, bound_digits=0,
                      test_lower=False, gauss=False):
    assert all(divergence(vector, index, frequency) == ZERO for index, vector in modes.items())
    if rotating_branch:
        order = gcd(*(m for m, _ in modes))
        assert order and all(m == order * n and modes.get((-m, -n)) == conjugate(vector)
                             for (m, n), vector in modes.items())
        force = {}
        for index in positive_residual_keys(modes) if indices is None else indices:
            if index[0] != order * index[1]:
                raise ValueError("a selected mode is outside the rotating Fourier branch")
            vector = residual_coefficient(modes, index, frequency, scale_squared=scale_squared, amplitude=amplitude)
            if index == (0, 0):
                assert vector == conjugate(vector)
            force[index] = vector
            force[-index[0], -index[1]] = conjugate(vector)
    elif indices is None:
        force = residual(modes, frequency, scale_squared, amplitude)
    else:
        for (m, n), vector in modes.items():
            assert modes[-m, n] == reflected(vector) and modes[-m, -n] == conjugate(vector)
        force = {}
        for index in indices:
            vector = residual_coefficient(modes, index, frequency, scale_squared=scale_squared, amplitude=amplitude)
            force.update(symmetric_modes(vector, index))
    print("exact residual coefficients assembled", flush=True)
    samples = MeridionalQuadrature(40, 16, gauss=gauss)
    pressure = {}
    for index in force:
        if min(index) < 0:
            continue
        basis = (pressure_gradients(index, offsets=(0, 1, 3, 6), parities=(0, 1, 2, 3, 4), unrestricted_mean=True)
                 if rotating_branch and index == (0, 0) else trace_pressure_basis(index, frequency))
        pressure[index] = MeridionalProjection(basis, samples)
    print("pressure bases assembled", len(pressure), flush=True)
    force_samples = sampled_residual(modes, samples, frequency, scale_squared, amplitude) if sample_unexpanded_force else None
    squared = verified_raw_upper(force, pressure, samples, frequency, scale_squared,
                                 report=lambda index: print("exact pressure norm completed", index, flush=True),
                                 amplitude=amplitude, force_samples=force_samples, reflecting=not rotating_branch)
    scope = "full" if indices is None else "selected-mode"
    print("certified", scope, "projected residual upper bound", decimal_root_bound(squared, bound_digits, strict_upper=True),
          flush=True)
    if test_lower:
        lower = tested_projection_lower(force, force_samples, samples, frequency, scale_squared, amplitude,
                                        rotating_branch=rotating_branch)
        assert 0 <= lower <= squared
        print("certified", scope, "projected residual lower bound", decimal_root_bound(lower, bound_digits, strict_upper=False),
              flush=True)
    if additional_lengths:
        for length, upper in length_upper_bounds(modes, force, squared, additional_lengths, frequency,
                                                scale_squared, amplitude, indices, reflecting=not rotating_branch):
            print("certified", scope, "projected residual upper bound at squared length", length,
                  1 + isqrt(upper.numerator // upper.denominator), flush=True)
    if indices is None:
        repaired = correct_profile(modes, cutoff_power=0, frequency=frequency, scale_squared=scale_squared, amplitude=amplitude)
        assert all(homogeneous(vector, 1) == homogeneous(modes.get(index, ZERO_VECTOR), 1)
                   for index, vector in repaired.items())
    return force


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--additional-lengths", type=F, nargs="+", default=())
    parser.add_argument("--sample-unexpanded-force", action="store_true",
                        help="select pressure from sampled velocity products, then integrate the exact residual")
    parser.add_argument("--rotating-branch", action="store_true",
                        help="check a single rigidly rotating Fourier branch with conjugation symmetry")
    parser.add_argument("--bound-digits", type=int, default=0, help="print this many digits after the decimal for the main bound")
    parser.add_argument("--test-lower", action="store_true", help="also pair the residual against exact solenoidal tests")
    parser.add_argument("--gauss", action="store_true", help="choose pressure and tests using Gauss–Legendre quadrature")
    parser.add_argument("--mode", nargs=2, type=int, action="append", metavar=("M", "N"))
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, *args.additional_lengths) <= 0 or not args.amplitude:
        parser.error("frequency and squared length must be positive and amplitude must be nonzero")
    if args.bound_digits < 0:
        parser.error("bound digits must be nonnegative")
    indices = None if args.mode is None else sorted({tuple(index) for index in args.mode})
    if indices is not None and any(min(index) < 0 for index in indices):
        parser.error("select nonnegative Fourier pairs")
    verify_checkpoint(read_checkpoint(args.checkpoint), args.frequency, indices, args.scale_squared, args.amplitude,
                      additional_lengths=args.additional_lengths, sample_unexpanded_force=args.sample_unexpanded_force,
                      rotating_branch=args.rotating_branch, bound_digits=args.bound_digits, test_lower=args.test_lower,
                      gauss=args.gauss)
