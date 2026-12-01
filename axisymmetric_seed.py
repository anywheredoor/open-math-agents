from fractions import Fraction
from math import factorial, pi, sqrt


def radial_integral(power, denominator):
    """Return 4/pi times the integral of r^(2*power)/(1+r^2)^denominator."""
    complement = denominator - power - 1
    return Fraction(
        2 * factorial(2 * power) * factorial(2 * complement),
        4 ** (power + complement)
        * factorial(power) * factorial(complement) * factorial(denominator - 1),
    )


def toroidal_coefficients(g, h, test):
    """Kinetic drift, diffusion and convection coefficients for test V_j."""
    drift = (
        Fraction(2, 15) * (1 + g) * radial_integral(3, 4 + test)
        - Fraction(2, 5) * g * radial_integral(4, 5 + test)
    )
    diffusion = Fraction(14, 5) * radial_integral(3, 5 + test) - 2 * radial_integral(4, 6 + test)
    convection = sum(
        Fraction(-8, 105) * coefficient * (Fraction(3, 2) - order)
        * radial_integral(4, order + 5 + test)
        for order, coefficient in enumerate((1, 3, h), start=1)
    )
    return drift, diffusion, convection


def energy_dissipation(h):
    energy = Fraction(103, 60) + Fraction(7, 16) * h + Fraction(3, 128) * h**2
    dissipation = Fraction(2757, 160) + Fraction(549, 160) * h + Fraction(21, 64) * h**2
    return energy, dissipation


def calibrate_first_moment(g, h):
    energy, dissipation = energy_dissipation(h)
    scale_squared = 4 * dissipation / energy
    drift, diffusion, convection = toroidal_coefficients(g, h, 0)
    amplitude = -(scale_squared * drift + diffusion) / convection
    return scale_squared, amplitude, dissipation


def residual(g, h, test):
    scale_squared, amplitude, _ = calibrate_first_moment(g, h)
    drift, diffusion, convection = toroidal_coefficients(g, h, test)
    return scale_squared * drift + diffusion + amplitude * convection


def calibration_bounds(g, lower, upper):
    # Energy and dissipation are positive and increasing on [-3, -2].
    low_energy, low_dissipation = energy_dissipation(lower)
    high_energy, high_dissipation = energy_dissipation(upper)
    scales = (4 * low_dissipation / high_energy, 4 * high_dissipation / low_energy)
    first_drift, first_diffusion, first_low = toroidal_coefficients(g, lower, 0)
    first_high = toroidal_coefficients(g, upper, 0)[2]
    assert 0 < first_drift and first_low <= first_high < 0
    amplitudes = (
        -(scales[0] * first_drift + first_diffusion) / first_low,
        -(scales[1] * first_drift + first_diffusion) / first_high,
    )
    return scales, amplitudes


def third_residual_upper(g, lower, upper):
    scales, amplitudes = calibration_bounds(g, lower, upper)
    drift, diffusion, convection_low = toroidal_coefficients(g, lower, 2)
    convection_high = toroidal_coefficients(g, upper, 2)[2]
    return (
        max(scale * drift for scale in scales) + diffusion
        + max(amplitude * convection for amplitude in amplitudes
              for convection in (convection_low, convection_high))
    )


def toroidal_variance_integral(h, radial=radial_integral, exponent_shift=0):
    coefficients = (1, -3, -3 * h)
    return Fraction(16, 245) * sum(
        first * second * radial(5, i + j + 5 + exponent_shift)
        for i, first in enumerate(coefficients, start=1)
        for j, second in enumerate(coefficients, start=1)
    )


def verify_force_lower_bound(lower, upper):
    scales, amplitudes = calibration_bounds(Fraction(1, 2), lower, upper)
    # The angular variance term is positive and decreasing in h on the root bracket.
    assert upper < -Fraction(3, 4)
    angular_integral = toroidal_variance_integral(upper)
    _, high_dissipation = energy_dissipation(upper)
    assert amplitudes[0] ** 2 * angular_integral > scales[1] * high_dissipation
    # Raise the force bound to the fourth power to avoid square roots, using pi > 3.14.
    assert (Fraction(157, 50) ** 2 * amplitudes[0] ** 4 * angular_integral) ** 2 > 1860**4 * scales[1] ** 3
    print("  full force L2: exceeds 1860 and the gradient L2 norm throughout bracket")


if __name__ == "__main__":
    for g in (Fraction(1, 2), Fraction(251, 500)):
        lower, upper = Fraction(-3), Fraction(-2)
        left, right = residual(g, lower, 1), residual(g, upper, 1)
        assert left < 0 < right
        print(f"g={g} exact endpoint residuals: {left}, {right}")
        for _ in range(24):
            midpoint = (lower + upper) / 2
            if residual(g, midpoint, 1) < 0:
                lower = midpoint
            else:
                upper = midpoint
        assert residual(g, lower, 1) < 0 <= residual(g, upper, 1)
        midpoint = (lower + upper) / 2
        scale_squared, amplitude, dissipation = calibrate_first_moment(g, midpoint)
        scale = sqrt(float(scale_squared))
        gradient_norm = pi * float(amplitude) * sqrt(float(dissipation) / scale)
        print(f"  h bracket: [{lower}, {upper}]")
        print(f"  midpoint scale={scale:.8f}, amplitude={float(amplitude):.8f}, gradient L2={gradient_norm:.2f}")
        third_upper = third_residual_upper(g, lower, upper)
        assert third_upper < -Fraction(1, 250)
        print("  third toroidal residual: strictly below -1/250 throughout bracket")
        if g == Fraction(1, 2):
            verify_force_lower_bound(lower, upper)
