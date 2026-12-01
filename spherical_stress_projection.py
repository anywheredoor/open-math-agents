"""Sample the spherical free inverse directly from velocity stress."""

from cmath import exp as complex_exp
from functools import cache
from math import exp, log1p, sqrt

from similarity_radial_inverse import inverse_dechirped_radius, radial_derivative
from spherical_pressure_probe import angular_tables, oscillatory_integral


@cache
def angular_stress_tests(angles, order, degree_limit):
    values, derivatives, azimuthal = angular_tables(angles, order, degree_limit)
    normalizer = 2 / len(angles)
    result = {}
    for degree in range(max(1, order), degree_limit + 1):
        eigenvalue = degree * (degree + 1)
        rows = []
        for (mu, _), y, theta, phi in zip(angles, values[degree], derivatives[degree], azimuthal[degree]):
            inverse_sine = 1 / sqrt(1 - mu * mu)
            cotangent = mu * inverse_sine
            phi_phi = cotangent * theta - order**2 * inverse_sine**2 * y
            theta_theta = -eigenvalue * y - phi_phi
            mixed = -1j * order * inverse_sine * (theta - cotangent * y)
            rows.append(tuple(normalizer * value for value in (
                y, theta, -1j * phi, theta_theta, 2 * mixed, phi_phi,
                1j * phi, theta, -mixed, theta_theta - phi_phi, mixed,
            )))
        result[degree] = rows
    return result


def stress_moments(stress, angular_tests):
    """Return the six moment rows on each radial shell for one degree."""
    count = len(angular_tests)
    records = []
    for offset in range(0, len(stress[0]), count):
        radial, mixed, trace, hessian, twist, twist_hessian = (0j,) * 6
        values = zip(*(row[offset:offset + count] for row in stress))
        for (rr, rt, rp, tt, tp, pp), test in zip(values, angular_tests):
            y, yt, yp, htt, htp, hpp, xt, xp, xtt, xtp, xpp = test
            radial += rr * y
            mixed += rt * yt + rp * yp
            trace += (tt + pp) * y
            hessian += tt * htt + tp * htp + pp * hpp
            twist += rt * xt + rp * xp
            twist_hessian += tt * xtt + tp * xtp + pp * xpp
        records.append((radial, mixed, trace, hessian, twist, twist_hessian))
    return records


def continued_convolution(values, phases, rate, spacing, endpoint, *, reverse=False):
    integral = oscillatory_integral(values, phases, rate, spacing, reverse=reverse)
    boundary = len(values) - 1 if reverse else 0
    return [value + endpoint * exp(-rate * spacing * abs(index - boundary))
            * complex_exp(1j * (phases[boundary] - phase))
            for index, (value, phase) in enumerate(zip(integral, phases))]


def projected_stress_products(moments, radii, spacing, degree, frequency, *, velocity_decay=1):
    """Return the sources for R=r U_r and Z=r (curl U)_r from -div(T)."""
    phases = [-frequency * log1p(radius * radius) for radius in radii]
    inner, outer, mixed, twist, twist_hessian = [], [], [], [], []
    for rr, cross, trace, hessian, azimuth, azimuth_hessian in moments:
        # The inner Hessian of a degree-one solid harmonic vanishes exactly.
        inner.append((degree - 1) * (rr + 2 * cross / degree) + trace + hessian / degree
                     if degree > 1 else 0j)
        outer.append(-(degree + 2) * (rr - 2 * cross / (degree + 1)) + trace - hessian / (degree + 1))
        mixed.append(cross)
        twist.append(azimuth)
        twist_hessian.append(azimuth_hessian)

    # Continue the inner Hessian moment with r^(degree-2) and the outer
    # moment with r^(-2 velocity_decay-2i frequency) beyond the sampled interval.
    plus = continued_convolution(inner, phases, degree + 1, spacing, inner[0] / (2 * degree - 1))
    minus = continued_convolution(outer, phases, degree, spacing,
                                   outer[-1] / (degree + 2 * velocity_decay + 2j * frequency), reverse=True)
    coupling = degree * (degree + 1) / (2 * degree + 1)
    radius_source = [coupling * (left + right) - boundary
                     for left, right, boundary in zip(plus, minus, mixed)]
    twist_derivative = radial_derivative(twist, spacing, degree - 1)
    twist_source = [(change + (3 - 2j * frequency * radius**2 / (1 + radius**2)) * value - hessian) / radius
                    for radius, change, value, hessian in zip(radii, twist_derivative, twist, twist_hessian)]
    return radius_source, twist_source


def inverse_stress_sector(stress, grid, index, frequency, length_squared, degree_limit, *, dilation=0.5):
    """Sample the free inverse of one sector of the negative stress divergence.

    The six stress rows are rr, rθ, rφ, θθ, θφ, φφ in the spherical frame,
    with the sector's common logarithmic phase removed. The grid is radial-major.
    The toroidal source uses a sampled radial derivative of its stress moment.
    """
    if not 0 < dilation < 1:
        raise ValueError("dilation must be between zero and one")
    order, temporal = index
    phase_frequency = temporal * frequency / (2 * dilation)
    decay = (1 - dilation) / dilation
    shifts = ((decay - 1) / 2, decay / 2)
    radius, spacing = grid.radii, grid.radial_step
    result = {}
    for degree, tests in angular_stress_tests(tuple(grid.angles), order, degree_limit).items():
        moments = stress_moments(stress, tests)
        sources = projected_stress_products(moments, radius, spacing, degree, phase_frequency,
                                            velocity_decay=decay)
        result[degree] = tuple(
            inverse_dechirped_radius(radius, source, spacing, degree, phase_frequency, shift, length_squared,
                                     dilation=dilation)
            for source, shift in zip(sources, shifts)
        )
    return result
