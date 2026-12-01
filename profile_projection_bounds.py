from fractions import Fraction as F
from math import isqrt, sqrt

from core_profile_fit import MeridionalProjection, multiplicity, pressure_gradients, radial_envelope, residual
from full_profile_residual import (
    ZERO, ZERO_VECTOR, add_vectors, curl, divergence, norm_squared, real_scale, reflected, spatial_inner,
)
from fundamental_wave_fit import MeridionalQuadrature
from second_tail_correction import tail_refit
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from vertical_wave_probe import PI


def solenoidal_basis(index):
    m, n = index
    for axial in (True, False):
        radial_power = m if axial else m + 1
        for offset, window in ((0, 0), (1, 0), (2, 0), (0, 6), (0, 16)):
            for j in ((1, 3) if m == 0 else (0, 1, 2, 3)):
                b = F(radial_power + j + 2, 2) + offset
                envelope = radial_envelope(b, radial_power, j, window)
                if n == 0:
                    parts = ((envelope, {}),) if j % 2 else (({}, envelope),)
                else:
                    parts = (envelope, {}), ({}, envelope)
                for pair in parts:
                    potential = (ZERO, ZERO, pair) if axial else (ZERO, pair, ZERO)
                    yield curl(potential, index)


def sqrt_floor(value):
    return isqrt(value.numerator // value.denominator)


def pressure_projection_bounds(force, samples):
    total_lower, total_upper = F(0), F(0)
    length_low, length_high = F("7.2801"), F("7.2802")
    assert length_low**2 < SCALE_SQUARED < length_high**2
    scale_low = AMPLITUDE**2 * PI.low**2 / (SCALE_SQUARED * length_high)
    scale_high = AMPLITUDE**2 * PI.high**2 / (SCALE_SQUARED * length_low)
    for index, vector in sorted(force.items()):
        m, n = index
        if m < 0 or n < 0:
            continue
        assert reflected(vector) == force[-m, n]
        gradient = MeridionalProjection(pressure_gradients(index), samples).rational_projection(samples.vector(vector))
        assert curl(gradient, index) == ZERO_VECTOR
        gauged = add_vectors(vector, real_scale(-1, gradient))
        upper = norm_squared(gauged).high

        test = MeridionalProjection(solenoidal_basis(index), samples).rational_projection(samples.vector(gauged))
        assert divergence(test, index) == ZERO
        lower = F(0)
        if test != ZERO_VECTOR:
            test_norm = norm_squared(test)
            pairing = spatial_inner(vector, test)
            assert test_norm.low > 0
            distance = max(F(0), pairing.low, -pairing.high)
            lower = distance**2 / test_norm.high
        count = multiplicity(index)
        assert lower <= upper
        total_lower += count * lower
        total_upper += count * upper
        print(index, "certified residual norm interval",
              sqrt_floor(count * lower * scale_low), 1 + sqrt_floor(count * upper * scale_high), flush=True)
    return total_lower * scale_low, total_upper * scale_high


if __name__ == "__main__":
    low, high = pressure_projection_bounds(residual(tail_refit()), MeridionalQuadrature(46, 18))
    print("full projected residual norm interval", sqrt_floor(low), 1 + sqrt_floor(high), flush=True)
