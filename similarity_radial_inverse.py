import argparse
from fractions import Fraction
from math import asin, cos, erf, exp, expm1, factorial, gamma, log1p, pi, sin, sqrt
from pathlib import Path

from axisymmetric_pressure_probe import LogRadialGrid, trapezoid
from core_profile_fit import complex_parts, sampled_residual
from fundamental_wave_fit import gauss_legendre_grid
from spherical_pressure_probe import angular_tables, projected_poloidal, sector_coefficients
from trace_profile_fit import read_checkpoint


def dechirped_coefficients(radius, degree, frequency, shift, length_squared, dilation=0.5):
    """Coefficients after removing both the phase and the homogeneous tail power."""
    squared = radius * radius
    fraction = squared / (1 + squared)
    exponent = complex(shift, frequency)
    real_drift = length_squared * dilation * squared - 1 + 4 * shift * fraction
    imaginary_drift = 4j * frequency * fraction
    # The amplitude and phase drift cancel the order-radius-squared potential.
    potential = degree * (degree + 1) + exponent * fraction * (2 * dilation * length_squared + 2 + 4 / (1 + squared))
    potential -= 4 * exponent**2 * fraction**2
    return real_drift, imaginary_drift, potential


def exponentially_fitted_weights(drift, spacing):
    strength = abs(drift) * spacing
    if not strength:
        diffusion = spacing**-2
        return diffusion, diffusion
    upstream = -strength / (spacing * spacing * expm1(-strength))
    downstream = upstream * exp(-strength)
    return (upstream, downstream) if drift > 0 else (downstream, upstream)


def solve_tridiagonal(lower, diagonal, upper, right):
    pivots = list(diagonal)
    values = list(right)
    for i in range(1, len(values)):
        factor = lower[i] / pivots[i - 1]
        pivots[i] -= factor * upper[i - 1]
        values[i] -= factor * values[i - 1]
    values[-1] /= pivots[-1]
    for i in range(len(values) - 2, -1, -1):
        values[i] = (values[i] - upper[i] * values[i + 1]) / pivots[i]
    return values


def inverse_dechirped_radius(radii, source, spacing, degree, frequency, shift, length_squared, *, dilation=0.5):
    """Sample the inverse for one spherical harmonic on a uniform log-radial grid.

    The common phase exp(-i frequency log(1 + radius**2)) is removed from both
    source and response. The real power removed in the solve is shift.
    The outer condition retains the homogeneous similarity tail. For dilation g
    and reaction eta + i*kappa, pass shift=eta/(2*g) and frequency=kappa/(2*g).
    """
    if len(radii) != len(source) or len(radii) < 3:
        raise ValueError('source and log-radial grid must have the same length of at least three')
    lower = [0j]
    diagonal = [1 + 0j]
    upper = [-exp(-degree * spacing) + 0j]
    right = [0j]
    tail_weights = [(1 + radius**2)**shift for radius in radii]
    for radius, forcing, tail_weight in zip(radii[1:-1], source[1:-1], tail_weights[1:-1]):
        drift, imaginary, potential = dechirped_coefficients(radius, degree, frequency, shift, length_squared, dilation)
        left_weight, right_weight = exponentially_fitted_weights(drift, spacing)
        centered = imaginary / (2 * spacing)
        lower.append(-left_weight - centered)
        diagonal.append(left_weight + right_weight + potential)
        upper.append(-right_weight + centered)
        right.append(radius**2 * forcing * tail_weight)
    lower.append(-1 + 0j)
    diagonal.append(1 + 0j)
    upper.append(0j)
    right.append(0j)
    values = solve_tridiagonal(lower, diagonal, upper, right)
    return [value / weight for value, weight in zip(values, tail_weights)]


def radial_derivative(values, spacing, degree):
    return [degree * values[0]] + [(right - left) / (2 * spacing) for left, right in zip(values, values[2:])] + [0j]


def steady_green_trace(radii, source, spacing, degree, shift, length_squared, quadrature=28):
    """Sample the asymptotic coefficient directly from the steady Green kernel."""
    c = length_squared / 4
    a = shift + degree / 2
    d = degree + 1.5 - a
    cutoff = max(80, 4 * d + 20)
    nodes = gauss_legendre_grid(quadrature)
    integrand = []
    for r, f in zip(radii, source):
        x = c * r**2
        # Use z = sin(theta)**2 to absorb both endpoint powers, and retain x**d
        # inside the integral so large-radius normalization stays well conditioned.
        end = pi / 2 if x <= cutoff else asin(sqrt(cutoff / x))
        root = sqrt(x)
        total = 0.0
        for node, weight in nodes:
            theta = end * (node + 1) / 2
            y = root * sin(theta)
            total += weight * exp(-y*y) * y**(2*d-1) * cos(theta)**(2*a-1)
        integrand.append(2 * end * root * total / quadrature * r**(2*shift) * f)
    return trapezoid(integrand, spacing) / (2*c*gamma(d))


def steady_trace_components(samples, grid, length_squared, max_degree):
    """Return tail amplitudes in the radial, gradient and toroidal spherical bases."""
    radial, tangent, toroidal, _ = sector_coefficients(samples, grid, 0, max_degree)
    radii, spacing = grid.radii, grid.radial_step
    phases = [0.0] * len(radii)
    components = []
    for degree in radial:
        factor = sqrt(degree * (degree + 1))
        projected, _ = projected_poloidal(radii, radial[degree], tangent[degree], phases, degree, spacing)
        r_trace = steady_green_trace(radii, [-value.real for value in projected], spacing,
                                     degree, 0, length_squared)
        h_trace = steady_green_trace(radii, [-value.real for value in toroidal[degree]], spacing,
                                     degree, .5, length_squared)
        components.append((r_trace, r_trace / factor, factor * h_trace))
    return components


def lower_gamma_five_halves(x):
    if x < .5:
        return x**2.5 * sum((-x)**j / (factorial(j) * (2.5 + j)) for j in range(14))
    root = sqrt(x)
    return 3 * sqrt(pi) / 4 * erf(root) - root * (1.5 + x) * exp(-x)


def degree_one_torque_trace(modes, grid, length_squared, amplitude):
    """Sample the stress response and input toroidal traces without derivatives or pressure."""
    c = length_squared / 4
    angular_count = len(grid.angles)
    angles = [(mu, sqrt(1-mu*mu), 2*weight/angular_count) for mu, weight in grid.angles]
    sample_count = len(grid.points)
    stress = [0.0] * sample_count
    for mode in modes.values():
        cylindrical_r, azimuthal, axial = complex_parts(grid.vector(mode), sample_count)
        for i, (r, phi, z) in enumerate(zip(cylindrical_r, azimuthal, axial)):
            mu, sine, _ = angles[i % angular_count]
            stress[i] += ((sine * r + mu * z) * phi.conjugate()).real

    trial_trace = 0.0
    normalizer = sqrt(1.5)
    if (0, 0) in modes:
        _, swirl, _ = complex_parts(grid.vector(modes[0, 0]), sample_count)
        trial_trace = -normalizer * grid.radii[-1] / 2 * sum(
            weight * sine * velocity.real for (_, sine, weight), velocity in zip(angles, swirl[-angular_count:]))

    integral = []
    for i, r in enumerate(grid.radii):
        x = c * r*r
        kernel = lower_gamma_five_halves(x) / x**2.5
        begin = i * angular_count
        transport = normalizer * sum(weight * sine * value for (_, sine, weight), value
                                     in zip(angles, stress[begin:begin + angular_count]))
        integral.append(2*c * r**5 * kernel * transport)
    response = amplitude * sqrt(c) / (2*sqrt(pi)) * trapezoid(integral, grid.radial_step)
    return response, trial_trace


def degree_two_poloidal_trace(modes, grid, length_squared, amplitude):
    """Sample the degree-two poloidal trace by pairing the stress with the solenoidal adjoint."""
    c = length_squared / 4
    normalizer = sqrt(2.5)
    angular_count = len(grid.angles)
    angles = [(mu, sqrt(1 - mu*mu), 2*weight/angular_count) for mu, weight in grid.angles]
    sample_count = len(grid.points)
    shell_moments = [[0.0] * 4 for _ in grid.radii]
    trial_trace = 0.0
    for index, mode in modes.items():
        cylindrical_r, azimuthal, axial = complex_parts(grid.vector(mode), sample_count)
        for i, (r, phi, z) in enumerate(zip(cylindrical_r, azimuthal, axial)):
            radius_index, angle_index = divmod(i, angular_count)
            mu, sine, weight = angles[angle_index]
            angular_value = normalizer * (3*mu*mu - 1) / 2
            radial_velocity = sine * r + mu * z
            polar_velocity = mu * r - sine * z
            polar_square = abs(polar_velocity)**2
            tangent_square = polar_square + abs(phi)**2
            moments = shell_moments[radius_index]
            moments[0] += weight * angular_value * abs(radial_velocity)**2
            moments[1] -= weight * normalizer * 3*mu*sine * (radial_velocity * polar_velocity.conjugate()).real
            moments[2] += weight * angular_value * tangent_square
            moments[3] += weight * normalizer * 3 * (sine*sine*polar_square - mu*mu*tangent_square)
            if index == (0, 0) and radius_index == len(grid.radii) - 1:
                trial_trace += weight * angular_value * radial_velocity.real * grid.radii[-1]

    integral = []
    gamma_five_halves = gamma(2.5)
    for r, moments in zip(grid.radii, shell_moments):
        x = c * r*r
        low = lower_gamma_five_halves(x)
        if x < .5:
            higher = x**3.5 * sum((-x)**j / (factorial(j) * (3.5 + j)) for j in range(14))
        else:
            higher = 2.5 * low - exp(-x) * x**2.5
        log_density = low / (2 * c * gamma_five_halves)
        j_plus = (low + x**1.5 * exp(-x)) / (6 * c * gamma_five_halves)
        j_minus = (low - higher/x) / (4 * c * gamma_five_halves)
        # Coefficients already multiplied by r**3 for logarithmic integration.
        radial_derivative = 1.2 * (j_plus - 4*j_minus)
        radial_weight = 1.2 * (j_plus + j_minus)
        polar_weight = .2 * (3*j_plus - 2*j_minus)
        polar_derivative = .2 * (3*j_plus + 8*j_minus - 5*log_density)
        mixed = polar_derivative + radial_weight - polar_weight
        integral.append(sum(v * m for v, m in zip(
            (radial_derivative, mixed, radial_weight, polar_weight), moments)))
    return amplitude * trapezoid(integral, grid.radial_step), trial_trace


def inverse_sector_products(samples, grid, index, frequency, length_squared, max_degree):
    order, temporal = index
    radial, tangent, toroidal, _ = sector_coefficients(samples, grid, order, max_degree)
    radii, step = grid.radii, grid.radial_step
    kappa = temporal * frequency
    phases = [-kappa * log1p(r * r) for r in radii]
    products = {}
    for degree in radial:
        factor = degree * (degree + 1)
        force, _ = projected_poloidal(radii, radial[degree], tangent[degree], phases, degree, step)
        radial_product = inverse_dechirped_radius(radii, [-value for value in force], step,
                                                  degree, kappa, 0, length_squared)
        vorticity_product = inverse_dechirped_radius(radii, [factor * value for value in toroidal[degree]], step,
                                                     degree, kappa, .5, length_squared)
        products[degree] = radial_product, vorticity_product
    return products


def steady_weighted_inverse_components(samples, grid, length_squared, max_degree):
    """Return orthogonal spherical velocity amplitudes at each radius in the weighted norm."""
    length = sqrt(length_squared)
    weights = [1 + 1 / (length * radius) for radius in grid.radii]
    products = inverse_sector_products(samples, grid, (0, 0), 0, length_squared, max_degree)
    components = []
    for degree, (radial_product, vorticity_product) in products.items():
        factor = sqrt(degree * (degree + 1))
        derivative = radial_derivative(radial_product, grid.radial_step, degree)
        components.append([
            (weight * radial.real,
             weight * (radial + dr).real / factor,
             -weight * radius * vorticity.real / factor)
            for weight, radius, radial, dr, vorticity
            in zip(weights, grid.radii, radial_product, derivative, vorticity_product)
        ])
    return components


def sample_inverse_residual(samples, grid, index, frequency, length_squared, max_degree):
    """Recover the sampled velocity correction from radial and toroidal equations."""
    order, temporal = index
    radii, step = grid.radii, grid.radial_step
    kappa = temporal * frequency
    phase_slopes = [-2 * kappa * r * r / (1 + r * r) for r in radii]
    scalars, gradients, azimuthal = angular_tables(grid.angles, order, max_degree)
    angular_count = len(grid.angles)
    velocity = [[[0j] * angular_count for _ in radii] for _ in range(3)]
    products = inverse_sector_products(samples, grid, index, frequency, length_squared, max_degree)
    for degree, (radial_product, vorticity_product) in products.items():
        factor = degree * (degree + 1)
        derivative = radial_derivative(radial_product, step, degree)
        for i, (r, p, d, z, phase_slope) in enumerate(zip(radii, radial_product, derivative, vorticity_product, phase_slopes)):
            f = p / r
            g = (p + d + 1j * phase_slope * p) / (r * factor)
            h = -z / factor
            for j, (_, weight) in enumerate(grid.angles):
                harmonic = scalars[degree][j] / weight
                polar = gradients[degree][j] / weight
                longitude = 1j * azimuthal[degree][j] / weight
                velocity[0][i][j] += f * harmonic
                velocity[1][i][j] += g * polar - h * longitude
                velocity[2][i][j] += g * longitude + h * polar
    length = sqrt(length_squared)
    norms = [max(sqrt(sum(abs(row[i][j])**2 for row in velocity)) for j in range(angular_count)) * (1 + length * r)
             for i, r in enumerate(radii)]
    largest = max(range(len(norms)), key=norms.__getitem__)
    return norms[largest], length * radii[largest], norms[-1]


def main():
    parser = argparse.ArgumentParser(description='Sample the full free inverse of a profile residual sector')
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--frequency', type=Fraction, required=True)
    parser.add_argument('--amplitude', type=Fraction, required=True)
    parser.add_argument('--length-squared', type=Fraction, required=True)
    parser.add_argument('--sector', type=int, nargs=2, action='append', metavar=('ORDER', 'TIME'))
    parser.add_argument('--radial', type=int, default=108)
    parser.add_argument('--angular', type=int, default=32)
    parser.add_argument('--degree', type=int, default=28)
    parser.add_argument('--mean-trace', action='store_true', help='also evaluate the steady trace by direct Green quadrature')
    args = parser.parse_args()
    indices = list(dict.fromkeys(tuple(index) for index in (args.sector or [(0, 0)])))
    if args.length_squared <= 0 or args.radial < 3 or args.degree >= args.angular or any(
        min(index) < 0 or max(1, index[0]) > args.degree for index in indices
    ):
        parser.error('require positive length, at least three radial nodes, and max(1, order) ≤ degree < angular nodes')
    grid = LogRadialGrid(args.radial, args.angular, -7, 8)
    modes = read_checkpoint(args.checkpoint)
    residuals = sampled_residual(modes, grid, args.frequency, args.length_squared, args.amplitude, sectors=set(indices))
    length = sqrt(float(args.length_squared))
    amplitude = abs(float(args.amplitude))
    print('sampled residual sectors assembled', flush=True)
    for index in indices:
        if index not in residuals:
            parser.error('a specified sector is absent from the residual')
        norm, radius, tail = sample_inverse_residual(residuals[index], grid, index, float(args.frequency),
                                                     float(args.length_squared), args.degree)
        trial_bound = 0.0
        if index in modes:
            samples = grid.vector(modes[index])
            count = len(grid.points)
            trial_bound = max(sqrt(sum(samples[i + j*count]**2 for j in range(6))) *
                              (1 + length * grid.radii[i // args.angular]) for i in range(count))
        print(index, 'sampled weighted inverse / input / radius of maximum / outer edge',
              norm * amplitude / length, trial_bound * amplitude / length, radius, tail * amplitude / length, flush=True)
        if args.mean_trace and index == (0, 0):
            components = steady_trace_components(residuals[index], grid, float(args.length_squared), args.degree)
            products = inverse_sector_products(residuals[index], grid, index, float(args.frequency),
                                              float(args.length_squared), args.degree)
            dimensionless_tail = grid.radii[-1]
            leading_degrees = sorted(range(1, args.degree + 1),
                                     key=lambda degree: sum(a*a for a in components[degree-1]), reverse=True)[:5]
            for degree in leading_degrees:
                r_product, z_product = products[degree]
                factor = sqrt(degree * (degree + 1))
                trace = components[degree-1]
                endpoint = (r_product[-1].real, r_product[-1].real / factor, -dimensionless_tail*z_product[-1].real / factor)
                print('steady trace degree', degree, 'Green / radial-solve endpoint', trace, endpoint, flush=True)
            response, trial = degree_one_torque_trace(modes, grid, float(args.length_squared), float(args.amplitude))
            print('degree-one toroidal trace from stress / input / difference in unit toroidal basis',
                  response, trial, sqrt(2) * (response - trial), flush=True)
            if args.degree >= 2:
                response, trial = degree_two_poloidal_trace(modes, grid, float(args.length_squared), float(args.amplitude))
                print('degree-two radial trace from stress / input / difference', response, trial, response - trial, flush=True)


if __name__ == '__main__':
    main()
