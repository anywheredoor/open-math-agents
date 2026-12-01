"""Fit the steady weighted free-inverse correction of a rigid rotating trial."""

import argparse
from fractions import Fraction as F
from math import comb, sqrt
from pathlib import Path

from axisymmetric_pressure_probe import LogRadialGrid
from core_profile_fit import (
    add_modes, complex_parts, gram_fit, radial_envelope, sampled_linearization, sampled_residual,
)
from full_profile_residual import ZERO, ZERO_VECTOR, curl, divergence, similarity_drift
from fundamental_wave_fit import MeridionalQuadrature, inner
from modal_response_fit import enstrophy_inner, sampled_minus_laplacian
from profile_interpolation import evaluate
from radial_profile_pressure import angular_mode
from rotating_frame_probe import gaussian_nonaxisymmetric_square, rotating_count, rotating_mean_directions
from second_tail_correction import homogeneous
from similarity_radial_inverse import sample_inverse_residual, steady_weighted_inverse_components
from swirl_galerkin import add, times
from trace_profile_fit import read_checkpoint, write_checkpoint


MEAN = (0, 0)
STEPS = (F(0), F(1, 64), F(1, 32), F(1, 16), F(1, 8), F(3, 16),
         F(1, 4), F(3, 8), F(1, 2), F(3, 4), F(1))


def steady_trace_directions(degrees, windows, frequency):
    for degree in degrees:
        for poloidal in (True, False):
            exponent = F(degree + (0 if poloidal else 1), 2)
            for window in windows:
                terms = []
                for power, coefficient in angular_mode(0, degree).items():
                    if power == 0:
                        continue
                    radial_degree = (degree-power)//2
                    for i in range(radial_degree+1):
                        radial = radial_envelope(exponent, 1+2*i, power-1+2*(radial_degree-i), window)
                        terms.append(times(coefficient * power * comb(radial_degree, i), radial))
                azimuthal = ZERO, (add(*terms), {}), ZERO
                yield {MEAN: curl(azimuthal, MEAN, frequency) if poloidal else azimuthal}


def background(modes, grid, frequency):
    count = len(grid.points)
    return {index: (complex_parts(grid.vector(velocity), count),
                    complex_parts(grid.vector(curl(velocity, index, frequency)), count))
            for index, velocity in modes.items()}


def steady_drift(velocity, grid, frequency):
    return grid.vector(tuple(similarity_drift(part, 0, frequency) for part in velocity))


def nonlinear_change(change, grid, frequency, amplitude, change_laplacian):
    residual = sampled_residual(change, grid, frequency, F(0), amplitude)[MEAN]
    return [a-b for a, b in zip(residual, change_laplacian)]


def project_components(components, weights):
    return [weight * value for row in components for weight, triple in zip(weights, row) if weight for value in triple]


def fit(args):
    shape = read_checkpoint(args.checkpoint)
    orders = {F(m, n) for m, n in shape if n}
    if MEAN not in shape or len(orders) != 1 or 0 in orders or any(m for m, n in shape if not n):
        raise ValueError('the checkpoint must contain a steady mean and one rigidly rotating branch')
    frequency, amplitude, length = args.frequency, args.amplitude, args.length_squared
    physical = LogRadialGrid(111, 32, -7, 7)
    energy = MeridionalQuadrature(46, 26, gauss=True)
    degree = 27
    force_energy = sampled_residual(shape, energy, frequency, length, amplitude)
    force_mean = sampled_residual(shape, physical, frequency, length, amplitude, sectors={MEAN})[MEAN]
    base_energy = background(shape, energy, frequency)
    base_mean = background({MEAN: shape[MEAN]}, physical, frequency)
    dilation = steady_drift(shape[MEAN], physical, frequency)
    omega = {index: energy.vector(curl(velocity, index, frequency))
             for index, velocity in shape.items() if index[1]>=0}
    laplacian = sampled_minus_laplacian(shape, energy, frequency)
    gradient = sum(rotating_count(index) * inner(values, values) for index, values in omega.items())
    if gradient <= 0:
        raise ValueError('the starting field must have nonzero enstrophy')
    base_pairing = enstrophy_inner(laplacian, force_energy, count=rotating_count)
    baseline_length = float(length) - 4*base_pairing/gradient
    if baseline_length <= 0:
        raise ValueError('the starting field must have a positive sampled enstrophy length')
    print('baseline sampled balance', baseline_length, flush=True)

    components = steady_weighted_inverse_components(force_mean, physical, float(length), degree)
    sizes = [sqrt(sum(value**2 for triple in shell for value in triple)) for shell in zip(*components)]
    maximum = max(sizes)
    if maximum <= 0:
        raise ValueError('the sampled steady inverse residual vanishes')
    radius_scale = sqrt(float(length))
    weights = [max(.15, (size/maximum)**args.peak_power) if .015 <= radius_scale * radius <= 450 else 0
               for size, radius in zip(sizes, physical.radii)]
    target = project_components(components, weights)
    directions = list(rotating_mean_directions(frequency, extended=True))
    if not args.tail_degrees:
        assert all(homogeneous(direction[MEAN], 1) == ZERO_VECTOR for direction in directions)
    directions.extend(steady_trace_directions(args.tail_degrees, args.tail_windows, frequency))
    rates, columns = [], []
    for j, direction in enumerate(directions):
        derivative = sampled_linearization(base_energy, direction, energy, frequency, length, amplitude)
        lap = sampled_minus_laplacian(direction, energy, frequency)[MEAN]
        pairing = inner(lap, force_energy[MEAN]) + enstrophy_inner(laplacian, derivative, count=rotating_count)
        rates.append(-4*pairing/gradient)
        physical_derivative = sampled_linearization(base_mean, direction, physical, frequency, length, amplitude)[MEAN]
        components = steady_weighted_inverse_components(physical_derivative, physical, float(length), degree)
        columns.append(project_components(components, weights))
        if (j+1) % 8 == 0:
            print('weighted inverse columns', j+1, flush=True)

    change = {}
    for amount, direction in zip(gram_fit(columns, target, (rates, 0)), directions):
        change = add_modes(change, direction, F(round(10**10*amount), 10**10))
    assert divergence(change[MEAN], MEAN, frequency) == ZERO
    enstrophy_linear = sampled_linearization(base_energy, change, energy, frequency, length, amplitude)
    change_lap = sampled_minus_laplacian(change, energy, frequency)[MEAN]
    change_omega = energy.vector(curl(change[MEAN], MEAN, frequency))
    enstrophy_quadratic = nonlinear_change(change, energy, frequency, amplitude, change_lap)
    numerator = [
        base_pairing,
        inner(change_lap, force_energy[MEAN]) + enstrophy_inner(laplacian, enstrophy_linear, count=rotating_count),
        inner(change_lap, enstrophy_linear[MEAN]) + inner(laplacian[MEAN], enstrophy_quadratic),
        inner(change_lap, enstrophy_quadratic),
    ]
    denominator = [gradient, 2*inner(omega[MEAN], change_omega), inner(change_omega, change_omega)]

    physical_linear = sampled_linearization(base_mean, change, physical, frequency, length, amplitude)[MEAN]
    physical_lap = sampled_minus_laplacian(change, physical, frequency)[MEAN]
    physical_quadratic = nonlinear_change(change, physical, frequency, amplitude, physical_lap)
    change_drift = steady_drift(change[MEAN], physical, frequency)
    core0 = sqrt(baseline_length) * gaussian_nonaxisymmetric_square(shape, energy, baseline_length)
    if core0 <= 0:
        raise ValueError('the starting field must contain a nonzero rotating component')
    outcomes = []
    for step in STEPS:
        t = float(step)
        lam = float(length) - 4*evaluate(numerator, t)/evaluate(denominator, t)
        if lam <= 0:
            print('step', step, 'nonpositive length', lam, flush=True)
            continue
        shift = lam-float(length)
        residual = [a+t*b+t*t*c+shift*(d+t*e) for a, b, c, d, e in
                    zip(force_mean, physical_linear, physical_quadratic, dilation, change_drift)]
        defect, radius, tail = sample_inverse_residual(residual, physical, MEAN, 0, lam, degree)
        score = abs(float(amplitude)) * defect / sqrt(lam)
        core = sqrt(lam) * gaussian_nonaxisymmetric_square(shape, energy, lam)
        fraction = sqrt(core/core0)
        print('step', step, 'squared length', lam, 'Gaussian wave fraction', fraction,
              'sampled weighted inverse', score, 'outer', abs(float(amplitude))*tail/sqrt(lam),
              'peak radius', radius, flush=True)
        if fraction >= .98:
            outcomes.append((score, step, lam))
    score, index, lam = min(outcomes)
    print('selected steady step', index, lam, score, flush=True)
    if index:
        write_checkpoint(args.output, add_modes(shape, change, index))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--frequency', type=F, required=True)
    parser.add_argument('--amplitude', type=F, required=True)
    parser.add_argument('--length-squared', type=F, required=True)
    parser.add_argument('--tail-degrees', type=int, nargs='+', default=())
    parser.add_argument('--tail-windows', type=int, nargs='+', default=(0, 5))
    parser.add_argument('--peak-power', type=float, default=0)
    args = parser.parse_args()
    if args.frequency <= 0 or not args.amplitude or args.length_squared <= 0:
        parser.error('require positive frequency, positive squared length and nonzero amplitude')
    if any(l < 1 or l > 12 for l in args.tail_degrees) or min(args.tail_windows) < 0 or args.peak_power < 0:
        parser.error('require tail degrees from 1 to 12 and nonnegative windows and peak power')
    fit(args)


if __name__ == '__main__':
    main()
