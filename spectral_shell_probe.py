"""Sample the Fourier shell energy of a rational similarity profile."""

import argparse
from cmath import exp as complex_exp
from fractions import Fraction
from functools import cache
from math import comb, cosh, exp, fsum, gamma, log, pi, sqrt
from pathlib import Path

from full_profile_residual import conjugate
from fundamental_wave_fit import gauss_legendre_grid
from radial_profile_pressure import angular_norm, spherical_force_coefficients
from trace_profile_fit import read_checkpoint


LANCZOS = (
    676.5203681218851,
    -1259.1392167224028,
    771.3234287776531,
    -176.6150291621406,
    12.507343278686905,
    -0.13857109526572012,
    9.984369578019572e-6,
    1.5056327351493116e-7,
)


@cache
def complex_gamma(exponent):
    """Floating point Lanczos approximation on the positive real half-plane."""
    if not exponent.imag:
        return gamma(exponent.real)
    shifted = exponent - 1
    series = 0.99999999999980993 + sum(
        value / (shifted + index) for index, value in enumerate(LANCZOS, 1)
    )
    scale = shifted + 7.5
    return sqrt(2 * pi) * scale**(shifted + 0.5) * complex_exp(-scale) * series


def bessel_k(order, radius, nodes):
    real_order = abs(order.real)
    endpoint = max(1.0, log(2 * (real_order + 90) / radius))
    while radius * exp(endpoint) / 2 < real_order * endpoint + 75:
        endpoint += 0.5

    terms = []
    for node, weight in nodes:
        time = endpoint * (1 + node) / 2
        shift = -radius * cosh(time)
        terms.append(weight * (complex_exp(shift + order * time) + complex_exp(shift - order * time)))
    # The Gauss weights sum to the node count, and cosh is half the sum of the two exponentials.
    total = complex(fsum(z.real for z in terms), fsum(z.imag for z in terms))
    return endpoint * total / (2 * len(nodes))


def harmonic_radial_powers(polynomial, degree):
    """Express the exact radial coefficient using a common numerator r^degree."""
    coefficients = {}
    for part, row in enumerate(polynomial):
        for (exponent, power), value in row.items():
            pairs, remainder = divmod(power - degree, 2)
            if remainder or pairs < 0:
                raise ValueError(f"radial power {power} is incompatible with degree {degree}")
            for index in range(pairs + 1):
                key = exponent - pairs + index, part
                signed = (-1)**index * comb(pairs, index) * value
                coefficients[key] = coefficients.get(key, 0) + signed
    result = {}
    for exponent in {power for power, _ in coefficients}:
        real = coefficients.get((exponent, 0), 0)
        imaginary = coefficients.get((exponent, 1), 0)
        if real or imaginary:
            result[exponent] = complex(real, imaginary)
    return result


def trace_coefficient(polynomial, decay):
    return complex(*(
        sum(value for (exponent, power), value in row.items() if 2 * exponent - power == decay)
        for row in polynomial
    ))


def transform_power(exponent, degree, radius, nodes):
    """Return the scalar transform with the common unit phase (-i)^degree removed."""
    order = exponent - degree - 1.5
    prefactor = 2**(1 - exponent) * radius**(exponent - 1.5) / complex_gamma(exponent)
    return prefactor * bessel_k(order, radius, nodes)


def homogeneous_multiplier(exponent, degree):
    return (2**(1.5 - exponent) * complex_gamma((degree + 3 - exponent) / 2)
            / complex_gamma((degree + exponent) / 2))


def spectrum_components(modes, frequency):
    if any(modes.get((-m, -n)) != conjugate(vector) for (m, n), vector in modes.items()):
        raise ValueError("shell energy requires conjugate symmetry across signed sectors")
    components = []
    for index, vector in modes.items():
        if index < (0, 0):
            continue
        azimuth, temporal = index
        for degree, (radial, _, toroidal) in spherical_force_coefficients(vector, index, frequency).items():
            radial_powers = harmonic_radial_powers(radial, degree)
            toroidal_powers = harmonic_radial_powers(toroidal, degree)
            if not radial_powers and not toroidal_powers:
                continue
            eigenvalue = degree * (degree + 1)
            weight = 2 * pi * float(angular_norm(abs(azimuth), degree - abs(azimuth)))
            if index != (0, 0):
                weight *= 2
            phase_power = complex(0, 2 * temporal * frequency)
            radial_tail = trace_coefficient(radial, 0) * homogeneous_multiplier(phase_power, degree)
            toroidal_tail = trace_coefficient(toroidal, 1) * homogeneous_multiplier(1 + phase_power, degree)
            tail = weight * (abs(radial_tail)**2 / eigenvalue + eigenvalue * abs(toroidal_tail)**2)
            components.append((temporal, degree, weight, radial_powers, toroidal_powers, tail))
    return components


def evaluate(components, frequency, radius, nodes):
    @cache
    def basis(degree, exponent, temporal):
        return transform_power(complex(exponent, temporal * frequency), degree, radius, nodes)

    result = {}
    for temporal, degree, weight, radial, toroidal, _ in components:
        eigenvalue = degree * (degree + 1)
        radial_value = sum(value * basis(degree, exponent, temporal) for exponent, value in radial.items())
        toroidal_value = sum(value * basis(degree, exponent, temporal) for exponent, value in toroidal.items())
        energy = radius**4 * (radius**2 * abs(radial_value)**2 / eigenvalue
                             + eigenvalue * abs(toroidal_value)**2)
        result[temporal] = result.get(temporal, 0.0) + weight * energy
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=Fraction, required=True)
    parser.add_argument("--nodes", type=int, default=112)
    parser.add_argument("--radii", type=float, nargs="+",
                        default=(0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1, 1.5, 2, 3, 4, 6, 8, 12, 16))
    args = parser.parse_args()
    if args.nodes < 2 or any(radius <= 0 for radius in args.radii):
        parser.error("require at least two quadrature nodes and positive shell radii")
    components = spectrum_components(read_checkpoint(args.checkpoint), args.frequency)
    nodes = gauss_legendre_grid(args.nodes)
    tail = {}
    for temporal, _, _, _, _, value in components:
        tail[temporal] = tail.get(temporal, 0.0) + value
    total = sum(tail.values())
    print("sampled terminal shell energy by temporal sector", tail, flush=True)
    for radius in args.radii:
        values = evaluate(components, float(args.frequency), radius, nodes)
        ratio = sum(values.values()) / total if total else None
        print("radius", radius, "energy divided by terminal shell energy", ratio,
              "shell energy by temporal sector", values, flush=True)


if __name__ == "__main__":
    main()
