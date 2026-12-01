from ctypes import CDLL, POINTER, c_double, c_int
from fractions import Fraction as F
from functools import cache
from math import cos, isqrt, pi, sin, sqrt, tan
from os import environ

from full_profile_residual import (
    ZERO, add_vectors, conjugate, cross, curl, divergence, norm_squared, profile_fields,
    projection_bounds, real_scale, reflected, residual_modes, residual_terms, similarity_drift, with_powers,
)
from corrected_axisymmetric_seed import interval
from rotating_wave_probe import eigensystem, matmul, transpose
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, midpoint, term
from vertical_wave_probe import PI, mass_orthonormalizer


@cache
def accelerate_axpy():
    if environ.get("NS_ACCELERATE_SAMPLES") != "1":
        return None
    try:
        function = CDLL("/System/Library/Frameworks/Accelerate.framework/Accelerate").cblas_daxpy
    except (OSError, AttributeError):
        return None
    function.argtypes = (c_int, c_double, POINTER(c_double), c_int, POINTER(c_double), c_int)
    function.restype = None
    return function


@cache
def accelerate_outer_product():
    if accelerate_axpy() is None:
        return None
    try:
        function = CDLL("/System/Library/Frameworks/Accelerate.framework/Accelerate").cblas_dger
    except (OSError, AttributeError):
        return None
    function.argtypes = (c_int, c_int, c_int, c_double, POINTER(c_double), c_int,
                         POINTER(c_double), c_int, POINTER(c_double), c_int)
    function.restype = None
    return function


class MeridionalQuadrature:
    def __init__(self, radial_count=52, angular_count=18, *, gauss=False):
        self.points = []
        radial_grid = gauss_legendre_grid(radial_count) if gauss else [(i, 1.0) for i in range(radial_count)]
        angular_grid = gauss_legendre_grid(angular_count) if gauss else [
            (2 * (j + 0.5) / angular_count - 1, 1.0) for j in range(angular_count)]
        compact_radii = []
        for node, radial_weight in radial_grid:
            angle = pi * (node + 1) / 4 if gauss else pi * (node + 0.5) / (2 * radial_count)
            sine, cosine = sin(angle), cos(angle)
            measure = tan(angle) / cosine
            compact_radii.append((cosine**2, sine, measure * sqrt(radial_weight)))
            for direction, angular_weight in angular_grid:
                weight = measure * sqrt(radial_weight * angular_weight)
                self.points.append((cosine**2, sine * sqrt(1 - direction**2), sine * direction, weight))
        self.prepare_sampling(compact_radii, angular_grid)

    def prepare_sampling(self, compact_radii, angular_grid):
        self.samples = {}
        self.axpy = accelerate_axpy()
        self.sample_array = c_double * len(self.points) if self.axpy is not None else None
        self.outer_product = accelerate_outer_product()
        self.compact_radii = compact_radii
        self.sample_angles = [(mu, sqrt(1-mu*mu), sqrt(weight)) for mu, weight in angular_grid]
        self.radial_samples = {}
        self.angular_samples = {}

    def separated_component(self, polynomial):
        """Accumulate the products of separate radial and angular monomial values."""
        values = self.sample_array()
        nr, na = len(self.compact_radii), len(self.sample_angles)
        for (exponent, k, j), coefficient in polynomial.items():
            power = k+j
            key = exponent, power
            if key not in self.radial_samples:
                decay = float(exponent - F(power, 2))
                self.radial_samples[key] = (c_double * nr)(
                    *(weight * t**decay * radius**power for t, radius, weight in self.compact_radii))
            key_angular = k, j
            if key_angular not in self.angular_samples:
                self.angular_samples[key_angular] = (c_double * na)(
                    *(weight * sine**k * mu**j for mu, sine, weight in self.sample_angles))
            self.outer_product(101, nr, na, float(coefficient), self.radial_samples[key], 1,
                               self.angular_samples[key_angular], 1, values, na)
        return list(values)

    def component(self, polynomial):
        if self.outer_product is not None:
            return self.separated_component(polynomial)
        values = self.sample_array() if self.sample_array is not None else [0.0] * len(self.points)
        for key, coefficient in polynomial.items():
            if key not in self.samples:
                exponent, k, j = key
                power = float(exponent - F(k + j, 2))
                column = [t**power * radial**k * axial**j * weight for t, radial, axial, weight in self.points]
                self.samples[key] = self.sample_array(*column) if self.sample_array is not None else column
            factor = float(coefficient)
            if self.axpy is None:
                values = [value + factor * sample for value, sample in zip(values, self.samples[key])]
            else:
                self.axpy(len(self.points), factor, self.samples[key], 1, values, 1)
        return list(values) if self.sample_array is not None else values

    def vector(self, field):
        return [value for pair in field for component in pair for value in self.component(component)]


@cache
def gauss_legendre_grid(count):
    nodes = [None] * count
    for index in range((count + 1) // 2):
        reflected = count - 1 - index
        root = 0.0 if index == reflected else cos(pi * (index + 0.75) / (count + 0.5))
        for _ in range(20):
            previous, value = 1.0, root
            for degree in range(2, count + 1):
                previous, value = value, ((2*degree - 1)*root*value - (degree - 1)*previous) / degree
            derivative = count * (previous - root * value) / (1 - root**2)
            correction = value / derivative
            if abs(correction) <= 5e-16:
                break
            root -= correction
        else:
            raise ArithmeticError("Gauss–Legendre node did not converge")
        # Multiply the usual weights by count/2 to keep the sample mean normalization.
        weight = count / ((1 - root**2) * derivative**2)
        nodes[index], nodes[reflected] = (-root, weight), (root, weight)
    return tuple(nodes)


def inner(left, right):
    return sum(a * b for a, b in zip(left, right))


def gram_matrix(vectors):
    matrix = [[0.0] * len(vectors) for _ in vectors]
    for i, left in enumerate(vectors):
        for j in range(i + 1):
            matrix[i][j] = matrix[j][i] = inner(left, vectors[j])
    return matrix


def fundamental_operator(wave, mean, pulsation, curls, index):
    number, _ = index
    opposite = conjugate(reflected(wave))
    wave_curl = curl(wave, index)
    opposite_curl = curl(opposite, (number, -1))
    convective = add_vectors(
        cross(curls[0], wave), cross(wave_curl, mean),
        cross(curls[1], opposite), cross(opposite_curl, pulsation),
    )
    return add_vectors(real_scale(SCALE_SQUARED, tuple(similarity_drift(part, 1) for part in wave)),
                       curl(wave_curl, index), real_scale(AMPLITUDE, convective))


def wave_basis(number, variant):
    index = number, 1
    horizontal_powers, vertical_powers = {
        "fast": ((10, 11, 12, 14), (11, 12, 13, 15)),
        "slow": ((F(19, 2), 10, 11, 13), (10, 11, 12, 14)),
        "compatible": ((F(19, 2), F(21, 2), F(23, 2), F(27, 2)), (10, 11, 12, 14)),
    }[variant]
    for horizontal, powers in ((True, horizontal_powers), (False, vertical_powers)):
        radial_degree = number if horizontal else number + 1
        for power in powers:
            for parity in (0, 1):
                envelope = with_powers(term(power + F(parity, 2), j=parity), radial_degree)
                for pair in ((envelope, {}), ({}, envelope)):
                    potential = (ZERO, ZERO, pair) if horizontal else (ZERO, pair, ZERO)
                    yield curl(potential, index)


def wave_projection(number, variant, samples, mean, pulsation, wave_reference):
    index = number, 1
    curls = curl(mean, (0, 0)), curl(pulsation, (0, 2))
    basis = list(wave_basis(number, variant))
    velocity_vectors = [samples.vector(curl(wave, index)) for wave in basis]
    scales = [sqrt(inner(column, column)) for column in velocity_vectors]
    velocity_vectors = [[value / scale for value in column] for column, scale in zip(velocity_vectors, scales)]
    residual_vectors = [
        [value / scale for value in samples.vector(curl(fundamental_operator(wave, mean, pulsation, curls, index), index))]
        for wave, scale in zip(basis, scales)
    ]
    mass = gram_matrix(velocity_vectors)
    form = gram_matrix(residual_vectors)
    columns = mass_orthonormalizer(mass)
    matrix = matmul(columns, matmul(form, transpose(columns)))
    pairs, eigenvectors = eigensystem(matrix)
    selected = min(range(len(pairs)), key=pairs.__getitem__)
    assert pairs[selected][0] > 0 and pairs[selected][1] == 0
    normalized = eigenvectors[selected]
    original_norm = sqrt(inner(wave_reference, wave_reference))
    coordinates = [original_norm * sum(column[i] * value for column, value in zip(columns, normalized)) / scale
                   for i, scale in enumerate(scales)]
    rational = [F(round(value * 10**12), 10**12) for value in coordinates]
    wave = add_vectors(*(real_scale(value, part) for value, part in zip(rational, basis) if value))
    assert divergence(wave, index) == ZERO
    print(variant, "sampled differential residual quotient", sqrt(pairs[selected][0]), flush=True)
    return wave, fundamental_operator(wave, mean, pulsation, curls, index)


def profile_with_wave(modes, wave, number):
    result = {index: vector for index, vector in modes.items() if index[0] == 0}
    result[number, 1] = wave
    result[-number, 1] = reflected(wave)
    result[-number, -1] = conjugate(wave)
    result[number, -1] = conjugate(reflected(wave))
    return result


def renormalized_energy(modes):
    energies, dissipations = [interval(0) for _ in range(3)], [interval(0) for _ in range(3)]
    for index, vector in modes.items():
        for pair in vector:
            for polynomial in pair:
                for b, k, j in polynomial:
                    degree = 2 * b - k - j
                    assert degree >= 1 and (degree - 1) % 2 == 0
        harmonic = abs(index[1])
        energies[harmonic] += norm_squared(vector, subtract_tail=True)
        dissipations[harmonic] += norm_squared(curl(vector, index))
    defects = [SCALE_SQUARED * energy - 4 * dissipation for energy, dissipation in zip(energies, dissipations)]
    for label, values in (("renormalized energy", energies), ("dissipation", dissipations), ("energy defect", defects)):
        print(label, [(float(value.low), float(value.high)) for value in values], flush=True)
    return energies, dissipations, defects


def calibrate_steady_swirl(modes, defects, scale_squared_low, scale_squared_high):
    mean_index = (0, 0)
    mean = modes[mean_index]
    correction = ZERO, (with_powers(term(F(5, 2)), 1, 1), {}), ZERO
    correction_curl = curl(correction, mean_index)

    def mean_defect(vector):
        return SCALE_SQUARED * norm_squared(vector, subtract_tail=True) - 4 * norm_squared(curl(vector, mean_index))

    linear = (mean_defect(add_vectors(mean, correction)) - mean_defect(add_vectors(mean, real_scale(-1, correction)))) / 2
    quadratic = SCALE_SQUARED * norm_squared(correction) - 4 * norm_squared(correction_curl)
    constant = sum(defects, start=interval(0))
    assert constant.high < 0 and quadratic.low > 0
    a, b, c = map(midpoint, (quadratic, linear, constant))
    root = (-b + sqrt(b**2 - 4 * a * c)) / (2 * a)
    width = F(1, 10**7)
    center = round(root / float(width)) * width
    low, high = center - width, center + width
    assert low > 0 and (constant + low * linear + low**2 * quadratic).high < 0
    assert (constant + high * linear + high**2 * quadratic).low > 0
    print("energy-balanced steady swirl coefficient", float(low), float(high), flush=True)

    centered = dict(modes)
    centered[mean_index] = add_vectors(mean, real_scale(center, correction))
    residual = residual_modes(residual_terms(centered))
    derivative = {index: real_scale(AMPLITUDE, add_vectors(cross(correction_curl, vector),
                                                           cross(curl(vector, index), correction)))
                  for index, vector in centered.items()}
    derivative[mean_index] = add_vectors(
        derivative[mean_index],
        real_scale(SCALE_SQUARED, tuple(similarity_drift(part, 0) for part in correction)),
        curl(correction_curl, mean_index),
    )
    quadratic_force = real_scale(AMPLITUDE, cross(correction_curl, correction))

    def total_squared(vectors):
        return sum((norm_squared(vector) for vector in vectors), start=interval(0))

    def square_root_floor(value):
        assert value >= 0
        return isqrt(value.numerator // value.denominator)

    def upper_norm(bound):
        return 1 + square_root_floor(scale_squared_high * bound.high / 4)

    center_upper = upper_norm(total_squared(residual.values()))
    derivative_upper = upper_norm(total_squared(derivative.values()))
    quadratic_upper = upper_norm(norm_squared(quadratic_force))
    upper = center_upper + width * derivative_upper + width**2 * quadratic_upper

    linear_force = add_vectors(derivative[mean_index], real_scale(-2 * center, quadratic_force))
    base_force = add_vectors(residual[mean_index], real_scale(-center, linear_force),
                             real_scale(-center**2, quadratic_force))
    quadratic_projected, _ = projection_bounds(quadratic_force, mean_index)
    quadratic_lower = square_root_floor(scale_squared_low * quadratic_projected.low / 4)
    linear_upper = upper_norm(norm_squared(linear_force))
    base_upper = upper_norm(norm_squared(base_force))
    lower = low**2 * quadratic_lower - high * linear_upper - base_upper
    print("steady force bounds by coefficient: quadratic lower, linear upper, base upper",
          quadratic_lower, linear_upper, base_upper, flush=True)
    print("energy-balanced full projected residual enclosure", float(lower), float(upper), flush=True)


def run_wave_fits(variants=("fast", "slow", "compatible")):
    number = 19
    index = number, 1
    amplitude = F(round(sqrt(0.04974257) * 10**12), 10**12)
    modes = profile_fields(amplitude, number)
    mean, pulsation, reference = modes[0, 0], modes[0, 2], modes[index]
    curls = curl(mean, (0, 0)), curl(pulsation, (0, 2))
    reference_residual = fundamental_operator(reference, mean, pulsation, curls, index)
    original_terms = residual_terms(modes)
    assert reference_residual == add_vectors(original_terms[index, 1], original_terms[index, 3])
    old_gradient = norm_squared(curl(reference, index))
    old_curl_residual = norm_squared(curl(reference_residual, index))
    old_toroidal = norm_squared((original_terms[(0, 0), 0][1],))
    samples = MeridionalQuadrature()
    reference_vector = samples.vector(curl(reference, index))
    scale_squared_low = 4 * AMPLITUDE**2 * PI.low**2 / (SCALE_SQUARED * F("7.2802"))
    scale_squared_high = 4 * AMPLITUDE**2 * PI.high**2 / (SCALE_SQUARED * F("7.2801"))
    assert F("7.2801")**2 < SCALE_SQUARED < F("7.2802")**2
    for variant in variants:
        fitted, residual = wave_projection(number, variant, samples, mean, pulsation, reference_vector)
        gradient_ratio = norm_squared(curl(fitted, index)) / old_gradient
        curl_residual_ratio = norm_squared(curl(residual, index)) / old_curl_residual
        lower, upper = projection_bounds(residual, index)
        force_scale = 2 * float(AMPLITUDE) * pi / float(SCALE_SQUARED)**0.75
        if variant == "slow":
            assert F("1.003")**2 < gradient_ratio.low <= gradient_ratio.high < F("1.004")**2
            assert F("0.1040")**2 < curl_residual_ratio.low <= curl_residual_ratio.high < F("0.1042")**2
            assert scale_squared_low * lower.low > 8200**2
            assert scale_squared_high * upper.high < 21900**2
        elif variant == "fast":
            assert F("0.999")**2 < gradient_ratio.low <= gradient_ratio.high < F("1.001")**2
            assert F("0.3732")**2 < curl_residual_ratio.low <= curl_residual_ratio.high < F("0.3734")**2
            assert scale_squared_low * lower.low > 26200**2
            assert scale_squared_high * upper.high < 49200**2
        print("gradient norm ratio", sqrt(midpoint(gradient_ratio)),
              "curl residual norm ratio", sqrt(midpoint(curl_residual_ratio)), flush=True)
        print("fundamental force bounds", force_scale * sqrt(float(lower.low)),
              force_scale * sqrt(float(upper.high)), flush=True)
        fitted_profile = profile_with_wave(modes, fitted, number)
        updated_terms = residual_terms(fitted_profile)
        steady = add_vectors(*(updated_terms[(0, 0), degree] for degree in (0, 2, 4)))
        steady_squared = norm_squared((steady[1],))
        ratio = steady_squared / old_toroidal
        if variant == "slow":
            assert F("0.9932")**2 < ratio.low <= ratio.high < F("0.9935")**2
        elif variant == "fast":
            assert F("1.043")**2 < ratio.low <= ratio.high < F("1.045")**2
        print("steady toroidal residual relative to the original steady field", sqrt(midpoint(ratio)), flush=True)
        assert updated_terms[(0, 0), 4][1] == ZERO
        feedback_squared = norm_squared((updated_terms[(0, 0), 2][1],))
        slope = (steady_squared - old_toroidal - feedback_squared) / old_toroidal
        print("slope of relative squared toroidal residual with respect to squared amplitude",
              float(slope.low), float(slope.high), flush=True)
        full_raw = sum((norm_squared(vector) for vector in residual_modes(updated_terms).values()), start=interval(0))
        print("full raw residual upper bound", sqrt(float(full_raw.high * scale_squared_high / 4)), flush=True)
        if variant == "compatible":
            energies, _, defects = renormalized_energy(fitted_profile)
            assert all(defect.high < 0 for defect in defects)
            assert sum(energies, start=interval(0)).high < 0
            assert scale_squared_low * lower.low > 12100**2
            assert scale_squared_high * upper.high < 24900**2
            assert scale_squared_high * full_raw.high / 4 < 33300**2
            calibrate_steady_swirl(fitted_profile, defects, scale_squared_low, scale_squared_high)


if __name__ == "__main__":
    run_wave_fits()
