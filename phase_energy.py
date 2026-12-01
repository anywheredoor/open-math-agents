import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path

from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, curl, divergence, norm_squared, product
from second_tail_correction import tail_refit
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, add, rising, times
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI
from wave_energy_probe import spherical_weight


def multiply(left, right):
    a, b = left
    c, d = right
    return a*c - b*d, a*d + b*c


def divide(left, right):
    a, b = right
    denominator = a*a + b*b
    return multiply(left, (a / denominator, -b / denominator))


@cache
def radial_ratio(power, exponent, frequency):
    if exponent == power:
        correction = divide((-2 * exponent, -2 * frequency), (F(1), -2 * frequency))
        return multiply(correction, radial_ratio(power, exponent + 1, frequency))
    assert exponent > power
    value = rising(F(1, 2), power), F(0)
    for j in range(exponent - power - 1):
        value = multiply(value, (F(j) + F(1, 2), frequency))
    for j in range(1, exponent):
        value = divide(value, (F(j), frequency))
    return value


def angular_radial_integral(polynomials, harmonic, subtract_tail, frequency=FREQUENCY):
    # The result is divided by the common complex integral with p=0 and b=1.
    result = [F(0), F(0)]
    for part, polynomial in enumerate(polynomials):
        for (b, k, j), coefficient in polynomial.items():
            if j % 2:
                continue
            assert k >= 0 and k % 2 == 0 and b.denominator == 1
            p = 1 + (k + j) // 2
            assert b >= p + int(not subtract_tail)
            ratio = radial_ratio(p, b.numerator, harmonic * frequency)
            a, c = multiply(ratio, (F(1 - part), F(part)))
            weight = coefficient * spherical_weight(j // 2, k // 2)
            result[0] += weight * a
            result[1] += weight * c
    return tuple(result)


def phase_integrals(modes, subtract_tail, frequency=FREQUENCY):
    mean = sum((norm_squared(vector, subtract_tail) for vector in modes.values()), start=interval(0))
    terms = defaultdict(lambda: ({}, {}))
    for (m, n), vector in modes.items():
        for (k, ell), other in modes.items():
            if k != m or ell <= n:
                continue
            for (real, imaginary), part in zip(vector, other):
                product_real, product_imaginary = product((real, times(-1, imaginary)), part)
                old_real, old_imaginary = terms[ell - n]
                terms[ell - n] = add(old_real, product_real), add(old_imaginary, product_imaginary)
    return mean, {n: angular_radial_integral(p, n, subtract_tail, frequency) for n, p in terms.items()}


def coefficient_bound(value, harmonic, frequency=FREQUENCY):
    # Angular and radial normalization are 4/pi times the base integral.
    a, b = value
    squared = 4 * (a*a + b*b) / (PI.low * harmonic * frequency)
    scale = 10**15
    return F(1 + isqrt(squared.numerator * scale**2 // squared.denominator), scale)


def correction_bounds(modes, frequency=FREQUENCY):
    assert frequency > 0
    assert all(divergence(vector, index, frequency) == ZERO for index, vector in modes.items())
    energy_mean, energy = phase_integrals(modes, subtract_tail=True, frequency=frequency)
    vorticity = {index: curl(vector, index, frequency) for index, vector in modes.items()}
    dissipation_mean, dissipation = phase_integrals(vorticity, subtract_tail=False, frequency=frequency)
    correction_mean = 4 * dissipation_mean / SCALE_SQUARED - energy_mean
    correction = {}
    for n in energy.keys() | dissipation.keys():
        a, b = energy.get(n, (F(0), F(0)))
        c, d = dissipation.get(n, (F(0), F(0)))
        c, d = divide((4 * c / SCALE_SQUARED, 4 * d / SCALE_SQUARED), (F(1), -2 * n * frequency))
        correction[n] = coefficient_bound((c - a, d - b), n, frequency)
    variation = 2 * sum(correction.values())
    derivative = 2 * sum(n * frequency * bound for n, bound in correction.items())
    return correction_mean - variation, correction_mean + variation, derivative, correction


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", nargs="?", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY, help="phase frequency of the saved coefficients")
    args = parser.parse_args()
    if args.frequency <= 0 or (args.checkpoint is None and args.frequency != FREQUENCY):
        parser.error("a different positive frequency requires a checkpoint built at that frequency")
    modes = read_checkpoint(args.checkpoint) if args.checkpoint else tail_refit()
    low, high, derivative, harmonics = correction_bounds(modes, args.frequency)
    print("correction energy interval", float(low.low), float(high.high), flush=True)
    print("energy derivative upper bound", float(derivative), flush=True)
    print("positive-frequency coefficient bounds", {n: float(bound) for n, bound in sorted(harmonics.items())}, flush=True)
    if low.low > 0:
        lambda_upper = F("7.2802")
        assert lambda_upper**2 > SCALE_SQUARED
        squared_cost = AMPLITUDE**2 * PI.high**2 * lambda_upper * (
            high.high / 16 + derivative**2 / (4 * low.low)
        )
        upper = 1 + isqrt(squared_cost.numerator // squared_cost.denominator)
        print("limiting force norm upper bound", upper, flush=True)
        if args.checkpoint is None:
            assert F("30.07083327949") < low.low <= high.high < F("30.07083327951")
            assert derivative < F("0.000000000169")
            assert squared_cost < 5334**2
