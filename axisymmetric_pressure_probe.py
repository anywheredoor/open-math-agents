import argparse
from fractions import Fraction
from math import exp, expm1, pi, sqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from core_profile_fit import sampled_residual
from full_profile_residual import ZERO, norm_squared, residual_coefficient
from fundamental_wave_fit import MeridionalQuadrature, gauss_legendre_grid, inner
from rotating_phase_pairing import sqrt_lower
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI


class LogRadialGrid(MeridionalQuadrature):
    def __init__(self, radial_count, angular_count, log_min, log_max):
        self.radial_step = (log_max - log_min) / (radial_count - 1)
        self.radii = [exp(log_min + i * self.radial_step) for i in range(radial_count)]
        self.angles = gauss_legendre_grid(angular_count)
        compact_radii = []
        self.points = []
        for radius in self.radii:
            t = 1 / (1 + radius**2)
            angular_factor = radius * sqrt(t)
            compact_radii.append((t, angular_factor, 1.0))
            for u, _ in self.angles:
                self.points.append((t, angular_factor * sqrt(1 - u**2), angular_factor * u, 1.0))
        self.prepare_sampling(compact_radii, [(mu, 1.0) for mu, _ in self.angles])


def legendre_tables(angles, degree):
    values, derivatives = [[] for _ in range(degree + 1)], [[] for _ in range(degree + 1)]
    for u, w in angles:
        p = [1.0, u]
        for l in range(2, degree + 1):
            p.append(((2 * l - 1) * u * p[-1] - (l - 1) * p[-2]) / l)
        for l in range(degree + 1):
            values[l].append(w * p[l])
            derivative = -l * (p[l - 1] - u * p[l]) / sqrt(1 - u**2) if l else 0.0
            derivatives[l].append(w * derivative)
    return values, derivatives


def exponential_integral(values, rate, step, *, reverse=False):
    decay = exp(-rate * step)
    mass = -expm1(-rate * step) / rate
    old_weight = (mass - step * decay) / (rate * step)
    new_weight = mass - old_weight
    if reverse:
        values = values[::-1]
    result = [0.0]
    for old, new in zip(values, values[1:]):
        result.append(decay * result[-1] + old_weight * old + new_weight * new)
    return result[::-1] if reverse else result


def leray_radial_coefficients(radii, radial, tangent, degree, step):
    inside = exponential_integral([r * (f + (degree + 1) * g) for r, f, g in zip(radii, radial, tangent)],
                                  degree + 1, step)
    outside = exponential_integral([r * (f - degree * g) for r, f, g in zip(radii, radial, tangent)],
                                   degree, step, reverse=True)
    coupling = degree * (degree + 1) / (2 * degree + 1)
    product = [coupling * (p + q) for p, q in zip(inside, outside)]
    product_derivative = [coupling * (-degree * p + (degree + 1) * q + (2 * degree + 1) * r * g)
                          for r, g, p, q in zip(radii, tangent, inside, outside)]
    return product, product_derivative


def trapezoid(values, step):
    return step * (sum(values) - (values[0] + values[-1]) / 2)


def mean_leray_components(samples, grid, degree):
    """Quadrature-weighted azimuthal nodes and projected poloidal coefficients."""
    sample_count = len(grid.points)
    angular_count = len(grid.angles)
    angles = [(sqrt(1 - u**2), u) for u, _ in grid.angles]
    values, derivatives = legendre_tables(grid.angles, degree)
    radial = [[] for _ in range(degree + 1)]
    tangent = [[] for _ in range(degree + 1)]
    raw_radial, azimuthal = [], []
    step = grid.radial_step
    radial_weights = [step] * len(grid.radii)
    radial_weights[0] = radial_weights[-1] = step / 2
    for i, (r, radial_weight) in enumerate(zip(grid.radii, radial_weights)):
        start = i * angular_count
        fr = samples[start:start + angular_count]
        fz = samples[4 * sample_count + start:4 * sample_count + start + angular_count]
        fa = samples[2 * sample_count + start:2 * sample_count + start + angular_count]
        sph_r = [s * x + u * z for (s, u), x, z in zip(angles, fr, fz)]
        sph_t = [u * x - s * z for (s, u), x, z in zip(angles, fr, fz)]
        raw_radial.append(r**3 * sum(w * (x*x + z*z) for (_, w), x, z in zip(grid.angles, fr, fz)))
        toroidal_scale = sqrt(4 * pi * radial_weight * r**3 / angular_count)
        azimuthal.extend(toroidal_scale * sqrt(w) * x for (_, w), x in zip(grid.angles, fa))
        for l in range(1, degree + 1):
            scale = (2 * l + 1) / angular_count
            radial[l].append(scale * inner(sph_r, values[l]))
            tangent[l].append(scale * inner(sph_t, derivatives[l]) / (l * (l + 1)))
    poloidal = []
    for l in range(1, degree + 1):
        g, rg_deriv = leray_radial_coefficients(grid.radii, radial[l], tangent[l], l, step)
        weights = [sqrt(4 * pi * r * w / (2 * l + 1)) for r, w in zip(grid.radii, radial_weights)]
        tangent_factor = sqrt(l * (l + 1))
        poloidal.append([w * p for w, p in zip(weights, g)] + [w * d / tangent_factor for w, d in zip(weights, rg_deriv)])
    raw_poloidal = 4 * pi / angular_count * trapezoid(raw_radial, step)
    return azimuthal, poloidal, raw_poloidal


def mean_residual_norms(modes, frequency, length_squared, amplitude, grid, degree):
    samples = sampled_residual(modes, grid, frequency, length_squared, amplitude, sectors={(0, 0)})[(0, 0)]
    azimuthal_samples, poloidal_samples, raw_poloidal = mean_leray_components(samples, grid, degree)
    azimuthal = inner(azimuthal_samples, azimuthal_samples)
    poloidal = [inner(row, row) for row in poloidal_samples]
    scale = abs(float(amplitude)) / float(length_squared)**.75
    return (
        scale * sqrt(raw_poloidal + azimuthal),
        scale * sqrt(azimuthal + sum(poloidal)),
        scale * sqrt(azimuthal),
        scale * sqrt(sum(poloidal[-4:])),
    )


def exact_swirl_norm(modes, frequency, length_squared, amplitude):
    field = residual_coefficient(modes, (0, 0), frequency, scale_squared=length_squared, amplitude=amplitude)
    squared = norm_squared((ZERO, field[1], ZERO))
    length_denominator = max(10**9, length_squared.denominator)
    length_low = sqrt_lower(length_squared, denominator=length_denominator)
    length_high = sqrt_upper(length_squared, denominator=length_denominator)
    lower = amplitude**2 * PI.low**2 * max(0, squared.low) / (length_squared * length_high)
    upper = amplitude**2 * PI.high**2 * max(0, squared.high) / (length_squared * length_low)
    return sqrt_lower(lower), sqrt_upper(upper, denominator=10**9)


def main():
    parser = argparse.ArgumentParser(description="Sampled spherical Leray projection of the steady mean residual")
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=Fraction, required=True)
    parser.add_argument("--amplitude", type=Fraction, required=True)
    parser.add_argument("--length-squared", type=Fraction, required=True)
    parser.add_argument("--radial", type=int, default=220)
    parser.add_argument("--angular", type=int, default=80)
    parser.add_argument("--degree", type=int, default=104)
    parser.add_argument("--exact-swirl", action="store_true", help="enclose the steady azimuthal norm by rational integration")
    args = parser.parse_args()
    if min(args.frequency, args.length_squared, args.degree) <= 0 or min(args.radial, args.angular) < 2:
        parser.error("positive frequency, squared length and degree and at least two nodes per direction are needed")
    modes = read_checkpoint(args.checkpoint)
    if args.exact_swirl:
        lower, upper = exact_swirl_norm(modes, args.frequency, args.length_squared, args.amplitude)
        print("exact steady swirl norm enclosure", lower, upper, flush=True)
        return
    grid = LogRadialGrid(args.radial, args.angular, -7, 9)
    result = mean_residual_norms(modes, args.frequency, args.length_squared, args.amplitude, grid, args.degree)
    print("sampled mean residual, raw / projected / axisymmetric swirl / last four poloidal degrees", *result, flush=True)


if __name__ == "__main__":
    main()
