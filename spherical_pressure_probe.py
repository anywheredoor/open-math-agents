import argparse
from cmath import exp as complex_exp
from fractions import Fraction
from math import log1p, pi, sqrt
from pathlib import Path

from axisymmetric_pressure_probe import LogRadialGrid, trapezoid
from core_profile_fit import conjugate_multiplicity, sampled_residual
from trace_profile_fit import read_checkpoint


def angular_tables(angles, order, degree):
    """Real associated Legendre functions orthonormal in the cosine variable."""
    values = {l: [] for l in range(order, degree + 1)}
    derivatives = {l: [] for l in values}
    azimuthal = {l: [] for l in values}
    for mu, weight in angles:
        sine = sqrt(1 - mu * mu)
        last, current = 0.0, sqrt(0.5)
        for j in range(1, order + 1):
            current *= -sqrt((2 * j + 1) / (2 * j)) * sine
        for l in values:
            if l:
                lowering = sqrt((2 * l + 1) * (l * l - order * order) / (2 * l - 1))
                derivative = (l * mu * current - lowering * last) / sine
            else:
                derivative = 0.0
            values[l].append(weight * current)
            derivatives[l].append(weight * derivative)
            azimuthal[l].append(weight * (order * current / sine))
            next_degree = l + 1
            square = next_degree * next_degree - order * order
            leading = sqrt((4 * next_degree * next_degree - 1) / square)
            trailing = sqrt((2 * l + 3) * (l * l - order * order) / ((2 * l - 1) * square)) if l else 0.0
            last, current = current, leading * mu * current - trailing * last
    return values, derivatives, azimuthal


def oscillatory_integral(values, phases, rate, step, *, reverse=False):
    """Exponential integral relative to the observation point's radial phase."""
    if reverse:
        values, phases = values[::-1], phases[::-1]
    result = [0j]
    for old, new, phase0, phase1 in zip(values, values[1:], phases, phases[1:]):
        exponent = rate * step + 1j * (phase1 - phase0)
        decay = complex_exp(-exponent)
        mass = step * (1 - decay) / exponent
        old_weight = (mass - step * decay) / exponent
        result.append(decay * result[-1] + old_weight * old + (mass - old_weight) * new)
    return result[::-1] if reverse else result


def projected_poloidal(radii, radial, tangent, phases, degree, step):
    inside = oscillatory_integral([r * (f + (degree + 1) * g) for r, f, g in zip(radii, radial, tangent)],
                                  phases, degree + 1, step)
    outside = oscillatory_integral([r * (f - degree * g) for r, f, g in zip(radii, radial, tangent)],
                                   phases, degree, step, reverse=True)
    coupling = degree * (degree + 1) / (2 * degree + 1)
    product = [coupling * (p + q) for p, q in zip(inside, outside)]
    # The poloidal tangent coefficient uses (r R)' with the common phase removed.
    tangent_product = [coupling * (-degree * p + (degree + 1) * q + (2 * degree + 1) * r * g)
                       for r, g, p, q in zip(radii, tangent, inside, outside)]
    return product, tangent_product


def squared(values):
    return [z.real * z.real + z.imag * z.imag for z in values]


def dot(values, weights):
    return sum(value * weight for value, weight in zip(values, weights))


def sector_coefficients(samples, grid, order, degree):
    values, derivatives, azimuthal = angular_tables(grid.angles, order, degree)
    angular_count = len(grid.angles)
    sample_count = len(grid.points)
    normalizer = 2 / angular_count
    angles = [(sqrt(1 - mu * mu), mu, weight) for mu, weight in grid.angles]
    radii = grid.radii
    l_min = max(1, order)
    radial = {l: [] for l in range(l_min, degree + 1)}
    tangent = {l: [] for l in radial}
    toroidal = {l: [] for l in radial}
    raw = []
    for i, r in enumerate(radii):
        start = i * angular_count
        components = [
            [complex(samples[start + j + 2 * a * sample_count], samples[start + j + (2 * a + 1) * sample_count])
             for j in range(angular_count)]
            for a in range(3)
        ]
        cylindrical_r, phi, cylindrical_z = components
        sphere_r = [sine * x + mu * z for (sine, mu, _), x, z in zip(angles, cylindrical_r, cylindrical_z)]
        theta = [mu * x - sine * z for (sine, mu, _), x, z in zip(angles, cylindrical_r, cylindrical_z)]
        raw.append(r**3 * normalizer * sum(weight * (abs(x)**2 + abs(y)**2 + abs(z)**2)
                                           for (_, _, weight), x, y, z in zip(angles, *components)))
        for l in radial:
            scale = normalizer / (l * (l + 1))
            radial[l].append(normalizer * dot(sphere_r, values[l]))
            tangent[l].append(scale * (dot(theta, derivatives[l]) - 1j * dot(phi, azimuthal[l])))
            toroidal[l].append(scale * (dot(phi, derivatives[l]) + 1j * dot(theta, azimuthal[l])))
    return radial, tangent, toroidal, trapezoid(raw, grid.radial_step)


def sector_squares(samples, grid, index, frequency, degree):
    order, temporal = index
    radial, tangent, toroidal, raw = sector_coefficients(samples, grid, order, degree)
    radii, step = grid.radii, grid.radial_step
    phases = [-temporal * frequency * log1p(r * r) for r in radii]
    poloidal_energy, toroidal_energy = [], []
    for l in radial:
        factor = l * (l + 1)
        product, tangent_product = projected_poloidal(radii, radial[l], tangent[l], phases, l, step)
        poloidal_energy.append(trapezoid([r * (p + q / factor)
                                        for r, p, q in zip(radii, squared(product), squared(tangent_product))], step))
        toroidal_energy.append(factor * trapezoid([r**3 * z for r, z in zip(radii, squared(toroidal[l]))], step))
    return raw, sum(poloidal_energy), sum(toroidal_energy), sum(poloidal_energy[-4:]) + sum(toroidal_energy[-4:])


def main():
    parser = argparse.ArgumentParser(description="Sample a spherical Leray projection of a similarity profile sector")
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--frequency', type=Fraction, required=True)
    parser.add_argument('--length-squared', type=Fraction, required=True)
    parser.add_argument('--amplitude', type=Fraction, required=True)
    parser.add_argument('--sector', type=int, nargs=2, action='append', metavar=('ORDER', 'TIME'))
    parser.add_argument('--radial', type=int, default=180)
    parser.add_argument('--angular', type=int, default=76)
    parser.add_argument('--degree', type=int, default=75)
    args = parser.parse_args()
    indices = list(dict.fromkeys(tuple(index) for index in (args.sector or [(0, 0)])))
    if any(min(index) < 0 or args.degree < max(1, index[0]) for index in indices) or args.degree >= args.angular:
        parser.error('require nonnegative indices and max(1, order) ≤ degree < angular nodes for each sector')
    if args.length_squared <= 0 or min(args.radial, args.angular) < 2:
        parser.error('require positive squared length and at least two radial and angular nodes')
    grid = LogRadialGrid(args.radial, args.angular, -7, 9)
    modes = read_checkpoint(args.checkpoint)
    residual = sampled_residual(modes, grid, args.frequency, args.length_squared, args.amplitude, sectors=set(indices))
    if any(index not in residual for index in indices):
        parser.error('a specified sector is absent from the residual')
    scale = abs(float(args.amplitude)) * sqrt(2 * pi) / float(args.length_squared)**.75
    for index in indices:
        raw, poloidal, toroidal, tail = sector_squares(residual[index], grid, index, float(args.frequency), args.degree)
        group_scale = scale * sqrt(conjugate_multiplicity(index))
        print(index, 'sampled raw / projected / toroidal / last four degrees for conjugate group',
              *(group_scale * sqrt(max(0, value)) for value in (raw, poloidal + toroidal, toroidal, tail)), flush=True)


if __name__ == '__main__':
    main()
