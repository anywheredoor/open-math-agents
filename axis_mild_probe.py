import argparse
from fractions import Fraction as F
from math import erf, exp, expm1, fsum, pi, sqrt
from pathlib import Path

from core_profile_fit import complex_parts
from fundamental_wave_fit import MeridionalQuadrature
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint


def gaussian_integrals(distance_squared, heat_time):
    x = distance_squared / (4 * heat_time)
    decay = exp(-x)
    prefactor = (4 * pi * heat_time)**-1.5 * decay
    if x < 1:
        def positive_series(power):
            term = total = 1 / power
            for offset in range(1, 19):
                term *= x / (power + offset)
                total += term
            return total

        return (prefactor, prefactor * positive_series(2.5) / heat_time,
                prefactor * positive_series(3.5) / heat_time**2)
    gamma = sqrt(pi) * erf(sqrt(x))
    for power in (0.5, 1.5):
        gamma = power * gamma - x**power * decay
    gamma_next = 2.5 * gamma - x**2.5 * decay
    base = 1 / (pi * distance_squared)**1.5
    inverse_radius = 4 / distance_squared
    return prefactor, base * inverse_radius * gamma, base * inverse_radius**2 * gamma_next


def axial_kernel(heat_time, radial_offset, axial_offset, stress):
    radial, axial = radial_offset, axial_offset
    rr, rz, zz, trace = stress
    gaussian, integral2, integral3 = gaussian_integrals(radial**2 + axial**2, heat_time)
    product_axial = rz * radial + zz * axial
    quadratic = rr * radial**2 + 2 * rz * radial * axial + zz * axial**2
    return (-gaussian * product_axial / (2 * heat_time)
            - integral3 * axial * quadratic / 8 + integral2 * (2 * product_axial + trace * axial) / 4)


def mean_stress(modes, samples, length):
    size = len(samples.points)
    stress = [[0.0] * 4 for _ in range(size)]
    for vector in modes.values():
        radial, azimuthal, axial = complex_parts(samples.vector(vector), size)
        for j, (vr, vp, vz) in enumerate(zip(radial, azimuthal, axial)):
            rr, zz = abs(vr)**2, abs(vz)**2
            rz = (vr * vz.conjugate()).real
            for k, value in enumerate((rr, rz, zz, rr + abs(vp)**2 + zz)):
                stress[j][k] += value
    return [(length * r / sqrt(t), length * z / sqrt(t), weight**2, tensor)
            for (t, r, z, weight), tensor in zip(samples.points, stress)]


def axis_value(polynomial, z, t):
    return fsum(float(value) * t**float(b) * z**j for (b, k, j), value in polynomial.items() if k == 0)


def centered_axial_integral(source, heat_time, center, axis_stress):
    terms = []
    for radial, axial, measure, (rr, rz, zz, trace) in source:
        axial_offset = center - axial
        # A centered radial Gaussian times a constant tensor has zero projected heat derivative at the center.
        local = axis_stress * measure * exp(-(radial**2 + axial_offset**2) / 4)
        terms.append(axial_kernel(heat_time, -radial, axial_offset, (rr, rz, zz - local, trace - local)))
    return fsum(terms)


def axial_mild_defect(modes, samples, length, amplitude, heights, time_points, end_time, *, subtract_local=True):
    source = mean_stress(modes, samples, length)
    volume = 2 * pi**2 * amplitude**2 * length / len(samples.points)
    step = sqrt(end_time) / time_points
    q = [(j + 0.5) * step for j in range(time_points)]
    heat = [(-expm1(-value**2), exp(-value**2 / 2), 2 * step * value) for value in q]
    axial_real, axial_imaginary = modes[(0, 0)][2]
    assert not axial_imaginary
    axis_modes = [vector[2] for (m, _), vector in modes.items() if m == 0]
    for height in heights:
        terms = []
        for heat_time, dilation, weight in heat:
            center = dilation * height
            z = center / length
            t = 1 / (1 + z*z)
            axis_stress = sum(axis_value(part, z, t)**2 for pair in axis_modes for part in pair) if subtract_local else 0
            terms.append(weight * dilation * centered_axial_integral(source, heat_time, center, axis_stress))
        response = volume * fsum(terms)
        z = height / length
        t = 1 / (1 + z*z)
        velocity = amplitude / length * axis_value(axial_real, z, t)
        print("height", height, "mean velocity", velocity, "mean stress response", response,
              "sampled axial mild defect", velocity + response, flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--heights", nargs="+", type=float, default=[0.0, 1.0, 2.0, 4.0])
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--radial-points", type=int, default=32)
    parser.add_argument("--angular-points", type=int, default=16)
    parser.add_argument("--time-points", type=int, default=96)
    parser.add_argument("--end-time", type=float, default=24.0)
    parser.add_argument("--no-center-subtraction", action="store_true")
    args = parser.parse_args()
    if min(args.scale_squared, args.radial_points, args.angular_points, args.time_points, args.end_time) <= 0:
        parser.error("the scale, window and counts must be positive")
    modes = read_checkpoint(args.checkpoint)
    samples = MeridionalQuadrature(args.radial_points, args.angular_points)
    axial_mild_defect(modes, samples, sqrt(float(args.scale_squared)), float(args.amplitude),
                      args.heights, args.time_points, args.end_time, subtract_local=not args.no_center_subtraction)


if __name__ == "__main__":
    main()
