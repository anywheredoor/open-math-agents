"""Exact angular inputs and interval radial integration for steady poloidal traces."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, lcm
from pathlib import Path

from angular_sector_bound import sqrt_upper
from corrected_axisymmetric_seed import Interval, interval
from full_profile_residual import conjugate, multiply, shift, square
from gaussian_core_certificate import exp_negative_enclosure
from helicity_profile_probe import rounded_enclosure
from pulsating_swirl_probe import scaled
from radial_profile_pressure import angular_mode
from rotating_phase_pairing import sqrt_lower
from swirl_galerkin import add
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI, apply, combination
from wave_energy_probe import spherical_weight


def angular_integral(polynomial, angular_weights):
    result = {}
    for (b, k, j), value in polynomial.items():
        coefficient = F(0)
        for scalar, sine, cosine in angular_weights:
            if (j + cosine) % 2:
                continue
            assert (k + sine) % 2 == 0 and min(k + sine, j + cosine) >= 0
            coefficient += 2 * scalar * spherical_weight((j + cosine) // 2, (k + sine) // 2)
        if coefficient:
            result[b, k+j] = result.get((b, k+j), F(0)) + value * coefficient
    return {key: value for key, value in result.items() if value}


def compact_moment(radial):
    """Write the even radial moment as P(t) + sqrt(t) Q(t), with t=(1+r²)^-1."""
    whole, half = {}, {}
    for (b, power), value in radial.items():
        degree, parity = divmod(power, 2)
        assert degree >= 0 and parity == 0
        exponent = b - degree
        assert exponent >= 0 and exponent.denominator in (1, 2)
        coefficients = whole if exponent.denominator == 1 else half
        start = exponent.numerator // exponent.denominator
        for j in range(degree + 1):
            coefficients[start+j] = coefficients.get(start+j, F(0)) + (-1)**j * comb(degree, j) * value
    return tuple({key: value for key, value in part.items() if value} for part in (whole, half))


def poloidal_stress_moments(modes, report=None, *, degree=2):
    """Return r² times the four angular moments and the input trace for a Legendre harmonic."""
    if any(modes.get((-m, -n)) != conjugate(value) for (m, n), value in modes.items()):
        raise ValueError('the checkpoint must contain the conjugate velocity sector of each mode')
    polynomial = angular_mode(0, degree)
    value_at_one = sum(polynomial.values())
    legendre = tuple((value/value_at_one, 0, j) for j, value in polynomial.items())
    gradient = tuple((-value*j, 1, j-1) for value, _, j in legendre if j)
    theta_hessian = tuple((value*j*(j-1), 2, j-2) for value, _, j in legendre if j >= 2)
    common_hessian = tuple((-value*j, 0, j) for value, _, j in legendre if j)
    pooled = [{} for _ in range(4)]
    input_trace = F(0)
    for index, mode in sorted(modes.items()):
        m, n = index
        if (m, n) < (0, 0):
            continue
        count = 1 if (m, n) == (0, 0) else 2
        radial, swirl, axial = mode
        r_part = combination(apply(lambda p: shift(p, r_power=1), radial),
                             apply(lambda p: shift(p, z_power=1), axial))
        theta_part = combination(apply(lambda p: shift(p, z_power=1), radial),
                                 apply(lambda p: shift(p, r_power=1), scaled(-1, axial)))
        if index == (0, 0):
            leading = {key: value for key, value in r_part[0].items() if 2*key[0] == key[1] + key[2]}
            input_trace = sum(angular_integral(leading, legendre).values())
        radial_squared, theta_squared, swirl_squared = (add(*(square(p) for p in part))
                                                        for part in (r_part, theta_part, swirl))
        swirl_radial_squared = add(shift(swirl_squared, r_power=2), shift(swirl_squared, z_power=2))
        tangent_squared = add(theta_squared, swirl_radial_squared)
        mixed = add(*(multiply(p, q) for p, q in zip(r_part, theta_part)))
        contributions = (
            angular_integral(radial_squared, legendre),
            angular_integral(mixed, gradient),
            angular_integral(tangent_squared, legendre),
            add(angular_integral(theta_squared, theta_hessian),
                angular_integral(tangent_squared, common_hessian)),
        )
        pooled = [add(total, {key: count * value for key, value in part.items()})
                  for total, part in zip(pooled, contributions)]
        if report is not None:
            report(index)
    return tuple(compact_moment(moment) for moment in pooled), input_trace


def degree_two_stress_moments(modes, report=None):
    return poloidal_stress_moments(modes, report)


def sqrt_enclosure(value):
    return Interval(sqrt_lower(value, denominator=2**55), sqrt_upper(value, denominator=2**55))


SQRT_PI = Interval(sqrt_enclosure(PI.low).low, sqrt_enclosure(PI.high).high)


@cache
def gamma_half(shift):
    result = SQRT_PI
    for j in range(int(shift)):
        result *= F(j) + F(1, 2)
    return result


def dyadic_enclosure(value):
    denominator = 2**55
    low, high = value.low * denominator, value.high * denominator
    return Interval(F(low.numerator // low.denominator, denominator),
                    F(-(-high.numerator // high.denominator), denominator))


def low_gamma(x, shift, root):
    """Integrate e^-x t on the unit interval using an alternating Taylor remainder."""
    term = F(1)
    upper = term / shift
    for j in range(1, 43):
        term *= -x / j
        upper += term / (shift + j)
    lower = upper - term * x / (43 * (shift + 43))
    return interval(x**(shift.numerator // shift.denominator)) * root * Interval(lower, upper)


@cache
def gamma_values(c, u, degree):
    x = c * (1-u*u) / (u*u)
    root = sqrt_enclosure(x)
    if x <= 64:
        exponential = exp_negative_enclosure(x)
    else:
        exponential = Interval(F(0), min(F(1, 2**64), F(factorial(32)) / x**32))
    a = degree//2
    d = F(degree+3, 2)
    exponents = [d+j for j in range(a+1)]
    if x <= 8:
        lower = [low_gamma(x, shift, root) for shift in exponents]
    else:
        # Integration by parts with an explicit remainder encloses the upper gamma tail at 1/2.
        upper_series = 1 - 1/(2*x) + F(3, 4)/x**2 - F(15, 8)/x**3 + F(105, 16)/x**4
        lower_series = upper_series - F(945, 32)/x**5
        tail = (exponential / root) * Interval(lower_series, upper_series)
        for j in range(int(d)):
            tail = (F(j)+F(1, 2)) * tail + x**j * root * exponential
        lower = [gamma_half(d) - tail]
        for j, shift in enumerate(exponents[:-1]):
            tail = shift * tail + x**int(shift) * root * exponential
            lower.append(gamma_half(exponents[j+1]) - tail)
    return x, root, exponential, lower


@cache
def poloidal_kernels(c, u, degree):
    if u == 0:
        return interval(1/(2*c*(degree+1))), interval(1/(2*c*degree)), interval(1/(2*c))
    if u == 1:
        return interval(0), interval(0), interval(0)
    x, root, exponential, lower = gamma_values(c, u, degree)
    a = degree//2
    d = F(degree+3, 2)
    p = F(degree+1, 2)
    normalizer = 4*c * gamma_half(d)
    exterior = x**int(p) * root * exponential
    interior = lower[-1] / x**a
    plus, minus, density = interval(0), interval(0), interval(0)
    for j in range(a):
        coefficient = (-1)**j * comb(a-1, j)
        entry = lower[j] / x**j
        plus += coefficient * (entry + exterior) / (p+j)
        minus += coefficient * (entry - interior) / (a-j)
        density += coefficient * entry
    j_plus, j_minus, density = plus / normalizer, minus / normalizer, 2*density / normalizer
    return tuple(dyadic_enclosure(part) for part in (j_plus, j_minus, density))


def stress_kernel_coefficients(j_plus, j_minus, density, l):
    coupling = F(l*(l+1), 2*l+1)
    radial_derivative = coupling * ((l-1)*j_plus - (l+2)*j_minus)
    mixed = (2*(l*l-1)*j_plus + 2*l*(l+2)*j_minus)/(2*l+1) - density
    return (radial_derivative, mixed, coupling*(j_plus+j_minus),
            ((l+1)*j_plus-l*j_minus)/(2*l+1))


def trace_cell_weights(c, left, right, degree):
    if right == 1:
        # Divide by 1-u using x <= (2c/left²)(1-u), before taking the endpoint bound.
        factor = 2*c / (left*left)
        x_max = factor * (1-left)
        d = F(degree+3, 2)
        p = F(degree+1, 2)
        common = (factor * x_max**int(p-1) * sqrt_enclosure(x_max) / (c * gamma_half(d))).high
        p_upper = common * (1+x_max/d)/(4*p)
        d_upper = common * x_max/(2*d)
        weights = stress_kernel_coefficients(Interval(F(0), p_upper),
                                             Interval(F(0), d_upper/degree), Interval(F(0), d_upper), degree)
        return tuple(Interval(F(0), F(1, 4)) * value for value in weights)
    at_left, at_right = poloidal_kernels(c, left, degree), poloidal_kernels(c, right, degree)
    kernels = [Interval(last.low, first.high) for first, last in zip(at_left, at_right)]
    # u / ((1-u)(1+u)²) is increasing on [0,1).
    radial_factor = Interval(left/((1-left)*(1+left)**2),
                             right/((1-right)*(1+right)**2))
    return tuple(radial_factor * value for value in stress_kernel_coefficients(*kernels, degree))


def density_slope(c, left, right, degree):
    x_hi, root_hi, exp_hi, gamma_hi = gamma_values(c, left, degree)
    x_lo, root_lo, exp_lo, gamma_lo = gamma_values(c, right, degree)
    a = degree//2
    d = F(degree+3, 2)
    if a == 1:
        radial_power = Interval(x_lo**int(d-1)*root_lo.low, x_hi**int(d-1)*root_hi.high)
        slope_x = radial_power * Interval(exp_hi.low, exp_lo.high) / (2*c*gamma_half(d))
    else:
        def moment(x, values):
            return sum((-1)**j * comb(a-2, j) * values[j+1] / x**j for j in range(a-1))
        # The beta-weighted truncated gamma moment increases with x.
        mass = Interval(max(F(0), moment(x_lo, gamma_lo).low), moment(x_hi, gamma_hi).high)
        slope_x = (a-1)*mass / (Interval(x_lo*x_lo, x_hi*x_hi) * (2*c*gamma_half(d)))
    return Interval(-2*c/left**3, -2*c/right**3) * slope_x


def trace_cell_midpoint_data(c, left, right, degree):
    midpoint = (left+right) / 2
    radial = midpoint/((1-midpoint)*(1+midpoint)**2)
    center = tuple(radial * value for value in stress_kernel_coefficients(*poloidal_kernels(c, midpoint, degree), degree))
    at_left, at_right = poloidal_kernels(c, left, degree), poloidal_kernels(c, right, degree)
    plus, minus, k = (Interval(last.low, first.high) for first, last in zip(at_left, at_right))
    radius_derivative = interval(-1) / Interval(left*(1-right*right), right*(1-left*left))
    plus_derivative = radius_derivative * ((degree+1)*plus - k)
    minus_derivative = radius_derivative * (-degree*minus + k)
    k_derivative = density_slope(c, left, right, degree)
    coefficient = stress_kernel_coefficients(plus, minus, k, degree)
    derivative = stress_kernel_coefficients(plus_derivative, minus_derivative, k_derivative, degree)
    factor = Interval(left/((1-left)*(1+left)**2), right/((1-right)*(1+right)**2))
    denominator = Interval((1-right)*(1+left)**2, (1-left)*(1+right)**2)
    factor_derivative = Interval(1+left**2+2*left**3, 1+right**2+2*right**3) / (denominator*denominator)
    slope = tuple(factor*change + factor_derivative*value for change,value in zip(derivative, coefficient))
    return center, slope


def midpoint_cell_integral(c, left, right, degree, rows):
    center, slopes = trace_cell_midpoint_data(c, left, right, degree)
    width = right-left
    result = interval(0)
    for (row, denominator), value, derivative in zip(rows, center, slopes):
        count = len(row)
        mass = width * F(sum(row), count*denominator)
        centered_sum = sum(coefficient*(2*j+1-count) for j, coefficient in enumerate(row))
        first_moment = width**2 * F(centered_sum, 2*count*(count+1)*denominator)
        slope_center = (derivative.low + derivative.high)/2
        slope_radius = (derivative.high - derivative.low)/2
        maximum = F(max(max(row), -min(row)), denominator)
        error = slope_radius * maximum * width**2/4
        result += value*mass + slope_center*first_moment + Interval(-error, error)
    return result


def bernstein_divided_moment(whole, half):
    # At r=0 each original moment contains r², so its u-polynomial vanishes at u=1.
    coefficients = {2*j: value for j, value in whole.items()}
    coefficients.update({2*j+1: value for j, value in half.items()})
    assert sum(coefficients.values()) == 0
    if not coefficients:
        return (0,), 1
    degree = max(coefficients)-1
    ascending, accumulated = [], F(0)
    for j in range(degree+1):
        accumulated += coefficients.get(j, F(0))
        ascending.append(accumulated / comb(degree, j))
    values = [sum(ascending[i]*comb(j, i) for i in range(j+1)) for j in range(degree+1)]
    denominator = lcm(*(value.denominator for value in values))
    return tuple(int(value*denominator) for value in values), denominator


def bisect_bernstein(row, denominator):
    degree = len(row)-1
    first, second = [row[0] << degree], [row[-1] << degree]
    for level in range(1, degree+1):
        row = tuple(a+b for a, b in zip(row, row[1:]))
        first.append(row[0] << (degree-level))
        second.append(row[-1] << (degree-level))
    return (tuple(first), denominator << degree), (tuple(reversed(second)), denominator << degree)


def poloidal_trace_enclosure(moments, input_trace, length_squared, amplitude, depth, *, degree=2, midpoint=False):
    if depth < 1 or length_squared <= 0:
        raise ValueError('positive squared length and a positive subdivision depth are required')
    if degree < 2 or degree % 2:
        raise ValueError('an even spherical degree of at least two is required')
    c = length_squared / 4
    rows = tuple(bernstein_divided_moment(*row) for row in moments)
    result = interval(0)
    stack = [(F(0), F(1), rows, depth)]
    while stack:
        left, right, rows, remaining = stack.pop()
        if remaining:
            middle = (left + right) / 2
            first, second = zip(*(bisect_bernstein(*row) for row in rows))
            stack.extend(((left, middle, first, remaining-1), (middle, right, second, remaining-1)))
            continue
        weights = trace_cell_weights(c, left, right, degree)
        bounds = (Interval(F(min(row), denominator), F(max(row), denominator)) for row, denominator in rows)
        cell = (right-left) * sum(a*b for a, b in zip(bounds, weights))
        if midpoint and left > 0 and right < 1:
            refined = midpoint_cell_integral(c, left, right, degree, rows)
            cell = Interval(max(cell.low, refined.low), min(cell.high, refined.high))
            assert cell.low <= cell.high
        result += dyadic_enclosure(cell)
    return sqrt_enclosure(F(2*degree+1, 2)) * (amplitude * result - input_trace)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--length-squared', type=F, required=True)
    parser.add_argument('--amplitude', type=F, required=True)
    parser.add_argument('--depth', type=int, default=8)
    parser.add_argument('--degree', type=int, default=2)
    parser.add_argument('--midpoint', action='store_true', help='also use the interval-weighted polynomial moments')
    args = parser.parse_args()
    if args.degree < 2 or args.degree % 2:
        parser.error('require an even spherical degree of at least two')
    moments, trace = poloidal_stress_moments(read_checkpoint(args.checkpoint),
                                            lambda index: print('exact moments completed', index, flush=True),
                                            degree=args.degree)
    defect = poloidal_trace_enclosure(moments, trace, args.length_squared, args.amplitude, args.depth,
                                     degree=args.degree, midpoint=args.midpoint)
    print('enclosed radial trace defect at degree', args.degree, *rounded_enclosure(defect, 8), flush=True)
    if defect.low * defect.high > 0:
        trace_functional = sqrt_enclosure(F(2))
        if args.degree == 2:
            trace_functional = F(4, 3) * (sqrt_enclosure(F(5, 2)) / sqrt_enclosure(F(3)))
        lower = abs(args.amplitude) * min(abs(defect.low), abs(defect.high)) / trace_functional.high
        print('lower bound for the physical weighted free-inverse correction',
              rounded_enclosure(interval(lower), 6)[0], flush=True)


if __name__ == '__main__':
    main()
