import argparse
from fractions import Fraction as F
from functools import cache
from math import comb, cos, fsum, lcm, pi, sin, sqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from corrected_axisymmetric_seed import interval, radial_enclosure
from core_profile_fit import multiplicity, residual, symmetric_modes
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, ZERO_VECTOR, curl, divergence, multiply, norm_squared, reflected, residual_coefficient, shift, square
from second_tail_correction import angular_polynomial, tail_refit
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, add
from trace_profile_fit import read_checkpoint
from verify_profile_checkpoint import decimal_root_bound
from vertical_wave_probe import PI, apply, combination, half_radial_anchor, radial_factor, spherical_weight


@cache
def angular_mode(m, degree):
    coefficients = {degree: F(1)}
    ell = m + degree
    for j in range(degree - 2, -1, -2):
        gap = ell * (ell + 1) - (m + j) * (m + j + 1)
        coefficients[j] = -coefficients[j + 2] * (j + 2) * (j + 1) / gap
    return coefficients


@cache
def angular_norm(m, degree):
    coefficients = angular_mode(m, degree)
    return sum(a * b * spherical_weight((j + k) // 2, m)
               for j, a in coefficients.items() for k, b in coefficients.items() if (j + k) % 2 == 0)


def angular_split(pair, m):
    sources = {}
    for part, polynomial in enumerate(pair):
        radial_groups = {}
        for (b, k, j), value in polynomial.items():
            radial_groups.setdefault((b, k + j), {})[b, k, j] = value
        for radial, angular in radial_groups.items():
            remainder = angular_polynomial(angular, m)
            for degree in range(max(remainder, default=-1), -1, -1):
                coefficient = remainder.get(degree, 0)
                if not coefficient:
                    continue
                for j, value in angular_mode(m, degree).items():
                    remainder[j] = remainder.get(j, 0) - coefficient * value
                sources.setdefault(degree, ({}, {}))[part][radial] = coefficient
            assert not any(remainder.values())
    return sources


def radial_product(vector):
    return combination(apply(lambda p: shift(p, r_power=1), vector[0]),
                       apply(lambda p: shift(p, z_power=1), vector[2]))


def derivative_of_radial_product(pair, phase_frequency):
    """Compute (r R)' in the common removed phase, for R in radial powers."""
    terms = [{}, {}]
    for i, component in enumerate(pair):
        for (b, k), value in component.items():
            for key, coefficient in (((b, k), (k + 1) * value), ((b + 1, k + 2), -2 * b * value)):
                terms[i][key] = terms[i].get(key, 0) + coefficient
            key = b + 1, k + 2
            terms[1-i][key] = terms[1-i].get(key, 0) + (2 if i else -2) * phase_frequency * value
    return tuple({key: value for key, value in component.items() if value} for component in terms)


def spherical_force_coefficients(vector, index, frequency=FREQUENCY):
    """Exact radial coefficients of r f_r, r f_g and f_h in unnormalized harmonics."""
    m, n = index
    radial = angular_split(radial_product(vector), abs(m))
    div = angular_split(divergence(vector, index, frequency), abs(m))
    vorticity = angular_split(radial_product(curl(vector, index, frequency)), abs(m))
    output = {}
    for degree in sorted(radial.keys() | div.keys() | vorticity.keys()):
        ell = abs(m) + degree
        if not ell:
            continue
        factor = ell * (ell + 1)
        r_product = radial.get(degree, ZERO)
        derived = derivative_of_radial_product(r_product, n * frequency)
        grad = tuple({key: value / factor for key, value in add(d, {(b, k + 2): -v for (b, k), v in q.items()}).items()}
                     for d, q in zip(derived, div.get(degree, ZERO)))
        toroidal = tuple({key: -value / factor for key, value in p.items()} for p in vorticity.get(degree, ZERO))
        output[ell] = r_product, grad, toroidal
    return output


def compact_radial(polynomial):
    if not polynomial:
        return {}
    common_power = min(k for _, k in polynomial)
    denominator = lcm(*(coefficient.denominator for coefficient in polynomial.values()))
    result = {}
    for (b, k), coefficient in polynomial.items():
        degree, remainder = divmod(k - common_power, 2)
        assert remainder == 0
        integer = coefficient.numerator * (denominator // coefficient.denominator)
        for j in range(degree + 1):
            # rho^(2d) t^d = (1-t)^d. Retain only the common power of rho.
            exponent = b - degree + j
            result[exponent] = result.get(exponent, 0) + (-1)**j * comb(degree, j) * integer
    return {(b, common_power, 0): F(coefficient, denominator)
            for b, coefficient in result.items() if coefficient}


def radial_inner(left, right, weight=0):
    grouped = [F(0), F(0)]
    products = []
    for first, second in zip(left, right):
        a = compact_radial(first)
        if first is second:
            products.append(square(a))
        else:
            b = compact_radial(second)
            products.append(multiply(a, b))
    for (exponent, k, _), value in add(*products).items():
        assert k % 2 == 0 and exponent.denominator in (1, 2)
        power = 1 + k // 2 + weight
        assert exponent > power + F(1, 2)
        grouped[exponent.denominator - 1] += value * radial_factor(power, exponent, F(0))
    return grouped[0] * radial_enclosure(0, F(1)) + grouped[1] * half_radial_anchor(F(0))


def pressure_basis(ell, frequency, degree):
    b = F(ell + 2, 2) + degree
    a = frequency
    p = {(b, ell): F(1)}, {}
    laplacian = (
        {(b + 1, ell): 2 * (b * (2 * b - 2 * ell - 1) - 2 * a**2),
         (b + 2, ell): -4 * (b * (b + 1) - a**2)},
        {(b + 1, ell): 2 * a * (4 * b - 2 * ell - 1),
         (b + 2, ell): -4 * a * (2 * b + 1)},
    )
    return p, laplacian


def sampled_radial(pair, nodes):
    terms = [tuple((float(value), float(b - F(k, 2)), k) for (b, k), value in polynomial.items())
             for polynomial in pair]

    def component(coefficients, t, u):
        return fsum(value * t**exponent * u**power for value, exponent, power in coefficients)

    return [weight * complex(component(terms[0], t, u), component(terms[1], t, u)) for t, u, weight in nodes]


def complex_inner(left, right):
    return sum(a.conjugate() * b for a, b in zip(left, right))


def fitted_pressure(source, ell, frequency, nodes):
    basis = [pressure_basis(ell, frequency, j) for j in range(16)]
    orthonormal = []
    values = sampled_radial(source, nodes)
    for j, (_, laplacian) in enumerate(basis):
        column = sampled_radial(laplacian, nodes)
        scale = sqrt(complex_inner(column, column).real)
        coordinates = [0j] * len(basis)
        coordinates[j] = 1 / scale
        column = [value / scale for value in column]
        for _ in range(2):
            for old, old_coordinates in orthonormal:
                coefficient = complex_inner(old, column)
                column = [x - coefficient * y for x, y in zip(column, old)]
                coordinates = [x - coefficient * y for x, y in zip(coordinates, old_coordinates)]
        size = sqrt(complex_inner(column, column).real)
        if size > 1e-9:
            orthonormal.append(([value / size for value in column], [value / size for value in coordinates]))
    coefficients = [0j] * len(basis)
    for column, coordinates in orthonormal:
        coefficient = -complex_inner(column, values)
        coefficients = [x + coefficient * y for x, y in zip(coefficients, coordinates)]

    def combination(index):
        real, imaginary = {}, {}
        for coefficient, terms in zip(coefficients, basis):
            a, b = (F(round(part * 10**10), 10**10) for part in (coefficient.real, coefficient.imag))
            c, d = terms[index]
            real = add(real, {key: a * value for key, value in c.items()}, {key: -b * value for key, value in d.items()})
            imaginary = add(imaginary, {key: b * value for key, value in c.items()}, {key: a * value for key, value in d.items()})
        return real, imaginary

    return combination(0), combination(1)


def projected_mode_bounds(vector, index, frequency=FREQUENCY):
    m, n = index
    angular = angular_split(divergence(vector, index, frequency), abs(m))
    nodes = []
    for j in range(96):
        angle = (j + 0.5) * pi / 192
        u, v = sin(angle), cos(angle)
        nodes.append((v**2, u, u**2 / v**3))
    raw = norm_squared(vector)
    error = interval(0)
    for degree, source in angular.items():
        ell = abs(m) + degree
        pressure, laplacian = fitted_pressure(source, ell, n * frequency, nodes)
        weight = angular_norm(abs(m), degree)
        raw -= weight * (radial_inner(pressure, laplacian) + 2 * radial_inner(pressure, source))
        remainder = tuple(add(a, b) for a, b in zip(source, laplacian))
        error += weight * radial_inner(remainder, remainder, weight=1) / (F(1, 2) + ell)**2
    return max(F(0), raw.low - error.high), raw.high


def report(force, indices=None, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE, *, bound_digits=0):
    length_low = 1 / sqrt_upper(1 / scale_squared, 10**10)
    length_high = sqrt_upper(scale_squared, 10**10)
    assert 0 < length_low**2 <= scale_squared <= length_high**2
    scale_low = amplitude**2 * PI.low**2 / (scale_squared * length_high)
    scale_high = amplitude**2 * PI.high**2 / (scale_squared * length_low)
    sum_low, sum_high = F(0), F(0)
    for (m, n), vector in sorted(force.items()):
        if m < 0 or n < 0 or (indices is not None and (m, n) not in indices):
            continue
        assert reflected(vector) == force[-m, n]
        low, high = projected_mode_bounds(vector, (m, n), frequency)
        count = multiplicity((m, n))
        low, high = count * low * scale_low, count * high * scale_high
        sum_low += low
        sum_high += high
        print((m, n), "radial pressure residual norm interval", decimal_root_bound(low, bound_digits, strict_upper=False),
              decimal_root_bound(high, bound_digits, strict_upper=True), flush=True)
    label = "full" if indices is None else "selected-mode"
    print(label, "radial pressure residual norm interval", decimal_root_bound(sum_low, bound_digits, strict_upper=False),
          decimal_root_bound(sum_high, bound_digits, strict_upper=True), flush=True)
    return sum_low, sum_high


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", nargs="?", type=Path)
    parser.add_argument("--mode", nargs=2, type=int, action="append", metavar=("M", "N"))
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--amplitude", type=F, default=AMPLITUDE)
    parser.add_argument("--bound-digits", type=int, default=0, help="print this many digits after the decimal for each bound")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared) <= 0 or not args.amplitude:
        parser.error("frequency and squared length must be positive and amplitude must be nonzero")
    if args.bound_digits < 0:
        parser.error("bound digits must be nonnegative")
    modes = read_checkpoint(args.checkpoint) if args.checkpoint else tail_refit()
    indices = {tuple(index) for index in args.mode} if args.mode else None
    if indices is None:
        force = residual(modes, args.frequency, args.scale_squared, args.amplitude)
    else:
        if any(min(index) < 0 for index in indices):
            parser.error("select nonnegative Fourier pairs")
        for (m, n), vector in modes.items():
            assert reflected(vector) == modes[-m, n]
        force = {}
        for index in indices:
            vector = residual_coefficient(modes, index, args.frequency,
                                          scale_squared=args.scale_squared, amplitude=args.amplitude)
            if vector == ZERO_VECTOR:
                parser.error(f"the selected Fourier pair {index} has zero residual")
            force.update(symmetric_modes(vector, index))
    report(force, indices, args.frequency, args.scale_squared, args.amplitude, bound_digits=args.bound_digits)
