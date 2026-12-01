import argparse
from fractions import Fraction as F
from math import ceil, floor, isqrt, pi
from pathlib import Path

from core_profile_fit import multiplicity
from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, conjugate, curl, divergence, multiply, norm_squared, reflected, spatial_inner
from fundamental_wave_fit import MeridionalQuadrature, inner
from second_tail_correction import homogeneous
from swirl_galerkin import AMPLITUDE
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI
from wave_energy_probe import spherical_weight


def spherical_inner(left, right):
    result = F(0)
    for a, b in zip(left, right):
        for lhs, rhs in zip(a, b):
            for (_, k, j), value in multiply(lhs, rhs).items():
                if j % 2 == 0:
                    assert k >= 0 and k % 2 == 0
                    result += value * spherical_weight(j // 2, k // 2)
    return result


def helicity_moments(modes, frequency, samples, exact=False):
    for (m, n), velocity in modes.items():
        assert modes.get((-m, n)) == reflected(velocity) and modes.get((-m, -n)) == conjugate(velocity)
    trace = F(0)
    bulk = interval(0) if exact else 0.0
    for index, velocity in sorted(modes.items()):
        if min(index) < 0:
            continue
        count = multiplicity(index)
        assert divergence(velocity, index, frequency) == ZERO
        leading = homogeneous(velocity, 1)
        trace += count * spherical_inner(leading, curl(leading, index, frequency))
        vorticity = curl(velocity, index, frequency)
        minus_laplacian = curl(vorticity, index, frequency)
        if exact:
            bulk -= count * spatial_inner(minus_laplacian, vorticity)
            print("exact bulk helicity pairing completed", index, flush=True)
        else:
            bulk -= (2 * count / len(samples.points)) * inner(samples.vector(minus_laplacian), samples.vector(vorticity))
    return trace, bulk


def rounded_enclosure(bounds, places=5):
    scale = 10**places
    return floor(bounds.low * scale) / scale, ceil(bounds.high * scale) / scale


def uniform_helicity_residual(modes, frequency, trace, bulk):
    if max(trace * bulk.low, trace * bulk.high) >= 0:
        return None
    vorticity_squared = interval(0)
    for index, velocity in sorted(modes.items()):
        if min(index) >= 0:
            vorticity_squared += multiplicity(index) * norm_squared(curl(velocity, index, frequency))
    fourth_power = (256 * AMPLITUDE**4 * PI.low * abs(trace)**3 * min(abs(bulk.low), abs(bulk.high))
                    / (27 * vorticity_squared.high**2))
    return isqrt(isqrt(fourth_power.numerator // fourth_power.denominator))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--uniform-bound", action="store_true")
    args = parser.parse_args()
    if args.frequency <= 0:
        parser.error("the phase frequency must be positive")
    if args.uniform_bound and not args.exact:
        parser.error("the uniform bound uses exact bulk integration")
    shape = read_checkpoint(args.checkpoint)
    trace, bulk = helicity_moments(shape, args.frequency, MeridionalQuadrature(40, 16), args.exact)
    print("leading helicity sphere average", float(trace), "exactly zero", trace == 0, flush=True)
    if args.exact:
        print("exact bulk helicity enclosure divided by pi squared", *rounded_enclosure(bulk), flush=True)
        if trace:
            length_squared = PI * bulk / trace
            print("exact helicity enclosure for squared length", *rounded_enclosure(length_squared), flush=True)
        if args.uniform_bound:
            bound = uniform_helicity_residual(shape, args.frequency, trace, bulk)
            if bound is None:
                print("helicity signs do not certify a uniform lower bound", flush=True)
            else:
                print("certified physical residual lower bound at every positive length", bound, flush=True)
    else:
        print("sampled bulk helicity divided by pi squared", bulk, flush=True)
        if trace:
            print("sampled helicity squared length", pi * bulk / float(trace), flush=True)
