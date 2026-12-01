"""Exact rational-weight mean-swirl pairings for a rigid order-seven profile."""

import argparse
from fractions import Fraction
from pathlib import Path

from angular_sector_bound import sqrt_upper
from corrected_axisymmetric_seed import interval
from full_profile_residual import ZERO, add, derivative, multiply, shift, spatial_inner, square, times
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI


def scalar_pair(left, right):
    return spatial_inner(((left, {}), ZERO, ZERO), ((right, {}), ZERO, ZERO))


def pairing_coefficients(modes, g, weight_power=3):
    diffusion, reaction, convection, wave_stresses = decomposed_pairing_coefficients(modes, g, weight_power)
    return diffusion, reaction, convection, sum(wave_stresses.values(), interval(0))


def decomposed_pairing_coefficients(modes, g, weight_power):
    if any(m != 7 * n for m, n in modes):
        raise ValueError('expected a rigid order-seven checkpoint')
    u_r, u_theta, u_z = modes[0, 0]
    if any(part[1] for part in (u_r, u_theta, u_z)):
        raise ValueError('expected a real axisymmetric mean')
    radial, swirl, vertical = u_r[0], u_theta[0], u_z[0]
    swirl_r = derivative(u_theta, 0, 'radial')[0]
    swirl_z = derivative(u_theta, 0, 'vertical')[0]
    divided_swirl = shift(swirl, r_power=-1)
    k = weight_power
    a = scalar_pair(swirl, shift(swirl, exponent=k))
    b = scalar_pair(swirl, shift(swirl, exponent=k + 1))
    c = scalar_pair(swirl, shift(swirl, exponent=k + 2))
    diffusion = k * (1 - 2 * k) * b + 2 * k * (k + 1) * c
    for part in (swirl_r, swirl_z, divided_swirl):
        diffusion += scalar_pair(part, shift(part, exponent=k))
    reaction = (1 - Fraction(5, 2) * g + k * g) * a - k * g * b
    print('exact linear coefficients complete', flush=True)
    mean_weight = add(shift(radial, exponent=k, r_power=-1),
                      times(k, shift(radial, exponent=k + 1, r_power=1)),
                      times(k, shift(vertical, exponent=k + 1, z_power=1)))
    convection = scalar_pair(square(swirl), mean_weight)
    print('exact mean transport complete', flush=True)
    tr = add(shift(swirl_r, exponent=k), times(-1, shift(divided_swirl, exponent=k)),
             times(-2 * k, shift(swirl, exponent=k + 1, r_power=1)))
    tz = add(shift(swirl_z, exponent=k), times(-2 * k, shift(swirl, exponent=k + 1, z_power=1)))
    wave_stresses = {}
    for (m, n), wave in modes.items():
        if m <= 0:
            continue
        stress = interval(0)
        for component, test in ((0, tr), (2, tz)):
            cross = add(*(multiply(a, b) for a, b in zip(wave[component], wave[1])))
            stress += 2 * scalar_pair(cross, test)
        wave_stresses[m, n] = stress
        print('exact wave-stress pairings complete', m, n, flush=True)
    return diffusion, reaction, convection, wave_stresses


def report(name, bound, places=9):
    unit = 10**places
    low = (unit*bound.low)//1
    high = -((-unit*bound.high)//1)
    print(name, low/unit, high/unit, flush=True)


def dual_lower_bounds(modes, squared_length, amplitude, defect, weight_power=3):
    weighted_swirl = shift(modes[0, 0][1][0], exponent=weight_power)
    derivatives = [derivative((weighted_swirl, {}), 0, axis)[0] for axis in ('radial', 'vertical')]
    derivatives.append(shift(weighted_swirl, r_power=-1))
    squared_l2 = scalar_pair(weighted_swirl, weighted_swirl)
    squared_gradient = sum(scalar_pair(part, part) for part in derivatives)
    if min(squared_l2.low, squared_gradient.low) <= 0:
        return 0, 0
    absolute_defect = min(abs(defect.low), abs(defect.high)) if defect.low * defect.high > 0 else 0
    length_upper = sqrt_upper(squared_length, 10**12)
    numerator = abs(amplitude) * PI.low * absolute_defect
    return (numerator / sqrt_upper(length_upper**3 * squared_l2.high, 10**12),
            numerator / sqrt_upper(length_upper * squared_gradient.high, 10**12))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--squared-length', type=Fraction, default=Fraction('29.4061483939'))
    parser.add_argument('--amplitude', type=Fraction, default=Fraction('373.637285247'))
    parser.add_argument('--dilation', type=Fraction, default=Fraction(1, 2))
    parser.add_argument('--weight-power', type=int, default=3)
    args = parser.parse_args()
    if min(args.squared_length, args.weight_power) <= 0:
        parser.error('squared length and weight power must be positive')
    modes = read_checkpoint(args.checkpoint)
    d, r, c, s = pairing_coefficients(modes, args.dilation, args.weight_power)
    for name, term in (('D',d), ('R',r), ('mean convection',c), ('Reynolds stress',s)):
        report(name, term, 13)
    linear=d + args.squared_length*r
    cubic=c-s
    defect = linear + args.amplitude*cubic
    report('normalized defect divided by amplitude squared', defect)
    if cubic.low*cubic.high>0:
        report('required amplitude intercept', -d/cubic, 7)
        report('required amplitude slope', -r/cubic, 7)
        report('required amplitude at tested length', -linear/cubic, 5)
    for name, bound in zip(('L2', 'homogeneous H-1'), dual_lower_bounds(
            modes, args.squared_length, args.amplitude, defect, args.weight_power)):
        print(name, 'residual lower bound', float((bound * 10**4) // 1) / 10**4, flush=True)


if __name__=='__main__':
    main()
