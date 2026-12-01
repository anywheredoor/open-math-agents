import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from corrected_axisymmetric_seed import Interval
from frequency_profile import potential_and_swirl
from full_profile_residual import (
    ZERO, add_vectors, cross, curl, divergence, real_scale, residual_coefficient, shift, similarity_drift, spatial_inner,
    times_i,
)
from helicity_profile_probe import rounded_enclosure
from preconditioned_profile_residual import free_action, hardy_denominator_squared
from profile_angular_cutoff import velocity_envelope_bound
from rotating_frame_probe import rotating_mean_directions
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import apply


def complex_inner(field, test):
    rotated_test = tuple(times_i(1, part) for part in test)
    return spatial_inner(field, test), spatial_inner(field, rotated_test)


def modulus_squared_lower(value):
    return sum(min(abs(part.low), abs(part.high)) ** 2 for part in value if part.low * part.high > 0)


def sqrt_lower(value, denominator=10**9):
    return Fraction(isqrt(value.numerator * denominator**2 // value.denominator), denominator)


def modulus(value):
    squared_upper = sum(max(abs(part.low), abs(part.high)) ** 2 for part in value)
    return Interval(sqrt_lower(modulus_squared_lower(value)), sqrt_upper(squared_upper, denominator=10**9))


def complex_quotient(numerator, denominator):
    xr, xi = numerator
    yr, yi = denominator
    low = modulus_squared_lower(denominator)
    high = sum(max(abs(part.low), abs(part.high)) ** 2 for part in denominator)
    if low <= 0:
        raise ValueError("the interval does not certify a nonzero complex denominator")
    modulus = Interval(low, high)
    return (xr * yr + xi * yi) / modulus, (xi * yr - xr * yi) / modulus


def local_test(vorticity, index, frequency, power):
    weighted = tuple(apply(lambda p: shift(p, exponent=power), part) for part in vorticity)
    test = curl(weighted, index, frequency)
    assert divergence(test, index, frequency) == ZERO
    return test


def free_and_quadratic_pairings(free, force, drift, test, length_shift):
    center = complex_inner(free, test)
    full = complex_inner(force, test)
    response = tuple(a - b for a, b in zip(center, full))
    free_pairing = tuple(a + length_shift * b for a, b in zip(center, complex_inner(drift, test)))
    return free_pairing, response


def shape_displacement_lower(first, second, test, index, frequency, lengths):
    free_1, response_1 = first
    free_2, response_2 = second
    response_ratio = complex_quotient(response_2, response_1)
    input_ratio = complex_quotient(free_2, free_1)
    mismatch = tuple(a - b for a, b in zip(response_ratio, input_ratio))
    denominator = []
    for length in lengths:
        adjoint = add_vectors(free_action(test, index, -1, frequency, length), real_scale(-length / 2, test))
        denominator.append(hardy_denominator_squared(adjoint, Fraction(1)).high)
    # The adjoint is affine in length, so its weighted norm is maximal at an endpoint.
    squared = modulus_squared_lower(mismatch) / max(denominator)
    return sqrt_lower(squared, denominator=10**8)


def centered_ball_radii(modes, index, frequency, amplitude, lengths, test, first, directions):
    mean = (0, 0)
    choices = list(rotating_mean_directions(frequency, extended=True))
    if any(not 0 <= choice < len(choices) for choice in directions):
        raise ValueError(f"centered ball direction indices must be in [0, {len(choices)})")
    direction, mean_test = (choices[choice][mean] for choice in directions)
    input_pairing, output_pairing = first
    input_size = modulus(input_pairing)
    output_size = modulus(output_pairing)
    phase = complex_quotient(output_pairing, input_pairing)[1]

    velocity = modes[index]
    vorticity = curl(velocity, index, frequency)
    cross_terms = add_vectors(cross(curl(direction, mean, frequency), velocity), cross(vorticity, direction))
    slope = complex_quotient(complex_inner(real_scale(-amplitude, cross_terms), test), input_pairing)[1]
    slope_size = sqrt_lower(modulus_squared_lower((slope,)))
    if min(input_size.low, output_size.low, slope_size) <= 0:
        raise ValueError("the selected tests do not certify nonzero normalization and phase slope")
    envelope = velocity_envelope_bound({mean: direction}, Fraction(1), Fraction(1))
    phase_upper = max(abs(phase.low), abs(phase.high)) * envelope / (input_size.low * slope_size)

    length = sum(lengths) / 2
    length_shift = Interval(lengths[0] - length, lengths[1] - length)
    mean_field = modes[mean]
    mean_free = free_action(mean_field, mean, 1, frequency, length)
    mean_force = residual_coefficient(modes, mean, frequency, scale_squared=length, amplitude=amplitude)
    mean_drift = tuple(similarity_drift(part, 0, frequency) for part in mean_field)
    mean_input = spatial_inner(mean_free, mean_test) + length_shift * spatial_inner(mean_drift, mean_test)
    mean_output = spatial_inner(add_vectors(mean_free, real_scale(-1, mean_force)), mean_test)
    mismatch = mean_output / output_size - mean_input / input_size
    denominator = []
    for endpoint in lengths:
        adjoint = add_vectors(free_action(mean_test, mean, -1, frequency, endpoint),
                              real_scale(-endpoint / 2, mean_test))
        denominator.append(hardy_denominator_squared(adjoint, Fraction(1)).high)
    mean_lower = sqrt_lower(modulus_squared_lower((mismatch,)) / max(denominator))
    return phase_upper, mean_lower


def check_pairing(base, index, frequency, reference_frequency, amplitude, length_min, length_max, power,
                  compare_power=None, centered_ball_directions=None):
    modes = {}
    for mode, vector in base.items():
        if mode[1]:
            potential, swirl = potential_and_swirl(vector, mode, reference_frequency)
            if swirl != (ZERO, ZERO, ZERO):
                raise ValueError("the rotating wave modes must be pure curls")
            vector = curl(potential, mode, frequency)
        assert divergence(vector, mode, frequency) == ZERO
        modes[mode] = vector

    length = (length_min + length_max) / 2
    length_shift = Interval(length_min - length, length_max - length)
    velocity = modes[index]
    vorticity = curl(velocity, index, frequency)
    free = free_action(velocity, index, 1, frequency, length)
    force = residual_coefficient(modes, index, frequency, scale_squared=length, amplitude=amplitude)
    drift = tuple(similarity_drift(part, index[1], frequency) for part in velocity)
    test = local_test(vorticity, index, frequency, power)
    first = free_and_quadratic_pairings(free, force, drift, test, length_shift)
    ratio = complex_quotient(first[1], first[0])
    comparison = None
    if compare_power is not None:
        second_test = local_test(vorticity, index, frequency, compare_power)
        second = free_and_quadratic_pairings(free, force, drift, second_test, length_shift)
        mismatch = shape_displacement_lower(first, second, second_test, index, frequency, (length_min, length_max))
        comparison = complex_quotient(second[1], second[0]), mismatch
    radii = None
    if centered_ball_directions is not None:
        radii = centered_ball_radii(modes, index, frequency, amplitude, (length_min, length_max), test, first,
                                   centered_ball_directions)
    return ratio, comparison, radii


def main():
    parser = argparse.ArgumentParser(description="Exact solenoidal phase pairings for a rigid rotating checkpoint.")
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("frequency", type=Fraction, nargs="+")
    parser.add_argument("--reference-frequency", type=Fraction, default=Fraction(6))
    parser.add_argument("--amplitude", type=Fraction, default=Fraction("323.273286"))
    parser.add_argument("--length", type=Fraction, nargs=2, default=(Fraction("32.05938"), Fraction("32.05939")))
    parser.add_argument("--order", type=int, default=7)
    parser.add_argument("--power", type=int, default=1)
    parser.add_argument("--compare-power", type=int, help="also bound the normalized shape displacement with this test")
    parser.add_argument("--centered-ball-check", type=int, nargs=2, metavar=("PHASE_DIRECTION", "MEAN_TEST"),
                        help="compare phase and mean-displacement radii using two indexed steady directions")
    args = parser.parse_args()
    if args.length[0] <= 0 or args.length[1] < args.length[0] or args.power < 1:
        parser.error("expected positive ordered lengths and a positive localization power")
    if args.compare_power is not None and args.compare_power < 1:
        parser.error("expected a positive comparison power")

    modes = read_checkpoint(args.checkpoint)
    if any(m != args.order * n for m, n in modes) or (args.order, 1) not in modes:
        parser.error("checkpoint modes must lie on the selected rigidly rotating branch")
    for frequency in args.frequency:
        (real_part, imag_part), comparison, radii = check_pairing(
            modes, (args.order, 1), frequency, args.reference_frequency, args.amplitude, *args.length,
            args.power, args.compare_power, args.centered_ball_check,
        )
        print("frequency", frequency, "power", args.power, "real quadratic/free pairing",
              *rounded_enclosure(real_part), "imaginary", *rounded_enclosure(imag_part), flush=True)
        if comparison is not None:
            (real_part, imag_part), mismatch = comparison
            print("comparison power", args.compare_power, "real quadratic/free pairing",
                  *rounded_enclosure(real_part), "imaginary", *rounded_enclosure(imag_part), flush=True)
            print("normalized pointwise shape displacement at least", float(mismatch), flush=True)
        if radii is not None:
            phase_upper, mean_lower = radii
            print("centered ball phase radius upper bound", rounded_enclosure(Interval(phase_upper, phase_upper))[1],
                  flush=True)
            print("centered ball radius lower bound from the mean", rounded_enclosure(Interval(mean_lower, mean_lower))[0],
                  flush=True)
            print("the two bounds exclude a centered ball", phase_upper < mean_lower, flush=True)


if __name__ == "__main__":
    main()
