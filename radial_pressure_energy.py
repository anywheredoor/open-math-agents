from fractions import Fraction as F

from corrected_axisymmetric_seed import Interval, LOG_TWO, interval


def log_ratio(a, b):
    assert 0 < a <= b
    ratio = b / a
    power = 0
    while ratio > 2:
        ratio /= 2
        power += 1
    z = (ratio - 1) / (ratio + 1)
    terms = 12
    truncated = sum(2 * z**(2 * k + 1) / (2 * k + 1) for k in range(terms))
    remainder = 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z**2))
    return power * LOG_TWO + Interval(truncated, truncated + remainder)


def shell_integral(a, b, power):
    if power == -1:
        return log_ratio(a, b)
    return interval((b**(power + 1) - a**(power + 1)) / (power + 1))


def radial_pressure_energy(degree, shells):
    """Enclose the Dirichlet energy for a unit angular harmonic and a shellwise constant source."""
    assert degree >= 0
    a = F(0)
    cumulative_real, cumulative_imaginary = F(0), F(0)
    energy = interval(0)
    for outer_radius, source_real, source_imaginary in shells:
        b, real, imaginary = map(F, (outer_radius, source_real, source_imaginary))
        assert b > a
        square = real**2 + imaginary**2
        coefficient = (real * cumulative_real + imaginary * cumulative_imaginary
                       - square * a**(degree + 3) / (degree + 3))
        energy += square / (degree + 3) * shell_integral(a, b, 4)
        if coefficient:
            energy += coefficient * shell_integral(a, b, 1 - degree)
        radial_weight = (b**(degree + 3) - a**(degree + 3)) / (degree + 3)
        cumulative_real += real * radial_weight
        cumulative_imaginary += imaginary * radial_weight
        a = b
    return 2 * energy / (2 * degree + 1)
