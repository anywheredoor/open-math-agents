from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from axisymmetric_seed import radial_integral, toroidal_variance_integral


@dataclass(frozen=True)
class Interval:
    low: Fraction
    high: Fraction

    def __add__(self, other):
        other = interval(other)
        return Interval(self.low + other.low, self.high + other.high)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self + -interval(other)

    def __mul__(self, other):
        other = interval(other)
        corners = (self.low * other.low, self.low * other.high,
                   self.high * other.low, self.high * other.high)
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.low * other.high > 0
        return self * Interval(1 / other.high, 1 / other.low)


def interval(value):
    if isinstance(value, Interval):
        return value
    exact = Fraction(value)
    return Interval(exact, exact)


TERMS = 12
LOG_TWO_SUM = sum(Fraction(2, (2 * n + 1) * 3 ** (2 * n + 1)) for n in range(TERMS))
LOG_TWO = Interval(LOG_TWO_SUM, LOG_TWO_SUM + Fraction(9, 4 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1)))


def harmonic(n):
    return sum(Fraction(1, index) for index in range(1, n + 1))


@cache
def radial_enclosure(power, exponent):
    """Enclose the normalized radial integral, subtracting the leading power if needed."""
    gap = exponent - power - Fraction(1, 2)
    if gap < 0:
        assert -1 < gap and exponent > 0
        return exponent / gap * radial_enclosure(power, exponent + 1)

    center = round(exponent)
    shift = exponent - center
    half_integer_index = center - power - 1
    assert half_integer_index >= 0 and gap > 0 and exponent > 0
    base = radial_integral(power, center)
    log_derivative = interval(
        2 * harmonic(2 * half_integer_index) - harmonic(half_integer_index) - harmonic(center - 1)
    ) - 2 * LOG_TWO
    log_second = Interval(Fraction(157, 50)**2 / 3, Fraction(22, 7)**2 / 3) + (
        sum(Fraction(1, n**2) for n in range(1, center))
        - 4 * sum(Fraction(1, (2 * n + 1)**2) for n in range(half_integer_index))
    )
    quadratic = base * (
        1 + shift * log_derivative + shift**2 / 2 * (log_derivative * log_derivative + log_second)
    )
    tail_power = 2 * (min(exponent, center) - power) - 1
    third_derivative = Fraction(4, 3) * (
        Fraction(1, 2 * power + 1) + 1 / tail_power + 6 / tail_power**2
        + 24 / tail_power**3 + 48 / tail_power**4
    )
    remainder = abs(shift)**3 * third_derivative / 6
    return quadratic + Interval(-remainder, remainder)


G = Fraction(251, 500)
SHIFT = Fraction(-1, 251)
SWIRL_POWER = Fraction(3, 2) + SHIFT
POLOIDAL_POWERS = tuple(n + SHIFT for n in (1, 2, 3))


def curl_energy(n, m):
    total = n + m
    return (
        2 * radial_enclosure(2, total)
        - Fraction(4, 5) * total * radial_enclosure(3, total + 1)
        + Fraction(8, 15) * n * m * radial_enclosure(4, total + 2)
    )


def poloidal_dissipation(n, m):
    left = (-14 * n, n * (4 * n - 10))
    right = (-14 * m, m * (4 * m - 10))
    return Fraction(2, 15) * sum(
        a * b * radial_enclosure(3 + i + j, n + m + 4)
        for i, a in enumerate(left) for j, b in enumerate(right)
    )


def quadratic_coefficients(form, swirl):
    a, b, c = POLOIDAL_POWERS
    return (
        form(a, a) + 6 * form(a, b) + 9 * form(b, b) + swirl,
        2 * form(a, c) + 6 * form(b, c),
        form(c, c),
    )


ENERGY = quadratic_coefficients(curl_energy, Fraction(2, 15) * radial_enclosure(3, 2 * SWIRL_POWER))
DISSIPATION = quadratic_coefficients(poloidal_dissipation, curl_energy(SWIRL_POWER, SWIRL_POWER))


def toroidal_coefficients(h, test):
    swirl = SWIRL_POWER
    base = radial_enclosure(3, 2 * swirl + 2 + test)
    drift = Fraction(2, 15) * (1 + G) * base
    diffusion = Fraction(2, 15) * (
        14 * swirl * base - 4 * swirl * (swirl + 1) * radial_enclosure(4, 2 * swirl + 3 + test)
    )
    convection = Fraction(-8, 105) * sum(
        coefficient * (swirl - n) * radial_enclosure(4, n + 2 * swirl + 2 + test)
        for n, coefficient in zip(POLOIDAL_POWERS, (1, 3, h))
    )
    return drift, diffusion, convection


def quadratic(coefficients, h):
    constant, first, second = coefficients
    return constant + h * (first + h * second)


def calibrated_residual(h, test):
    energy = quadratic(ENERGY, h)
    dissipation = quadratic(DISSIPATION, h)
    scale_squared = dissipation / ((Fraction(5, 2) * G - 1) * energy)
    drift, diffusion, convection = toroidal_coefficients(h, 0)
    amplitude = -(scale_squared * drift + diffusion) / convection
    drift, diffusion, convection = toroidal_coefficients(h, test)
    return scale_squared * drift + diffusion + amplitude * convection


if __name__ == "__main__":
    domain = Interval(Fraction(-271, 100), Fraction(-67, 25))
    for coefficients in (ENERGY, DISSIPATION):
        assert quadratic(coefficients, domain.low).low > 0
        assert (coefficients[1] + 2 * domain * coefficients[2]).low > 0
    assert toroidal_coefficients(domain, 0)[2].high < 0
    left = calibrated_residual(domain.low, 1)
    right = calibrated_residual(domain.high, 1)
    assert left.high < 0 < right.low
    print(f"second moment at h={domain.low}: [{float(left.low):.8g}, {float(left.high):.8g}]")
    print(f"second moment at h={domain.high}: [{float(right.low):.8g}, {float(right.high):.8g}]")

    # The monotonicity checks above give tighter bounds than evaluating on the whole interval.
    energy = Interval(quadratic(ENERGY, domain.low).low, quadratic(ENERGY, domain.high).high)
    dissipation = Interval(quadratic(DISSIPATION, domain.low).low, quadratic(DISSIPATION, domain.high).high)
    scale_squared = dissipation / ((Fraction(5, 2) * G - 1) * energy)
    drift, diffusion, convection = toroidal_coefficients(domain, 0)
    amplitude = -(scale_squared * drift + diffusion) / convection
    assert domain.high < -Fraction(3, 4) and amplitude.low > 0
    angular_integral = toroidal_variance_integral(domain.high, radial_enclosure, 4 * SHIFT).low
    assert angular_integral > 0
    assert (Fraction(157, 50)**2 * amplitude.low**4 * angular_integral)**2 > 1600**4 * scale_squared.high**3
    assert amplitude.low**2 * angular_integral > Fraction(47, 50)**2 * scale_squared.high * dissipation.high
    print("full force L2 exceeds 1600 and 94% of the gradient L2 norm throughout bracket")
