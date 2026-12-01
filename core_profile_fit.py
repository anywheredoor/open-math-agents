from fractions import Fraction as F
from math import comb, isqrt, sqrt

from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (
    ZERO, ZERO_VECTOR, add_vectors, conjugate, cross, curl, derivative, divergence,
    norm_squared, over_r, real_scale, reflected, residual_coefficient, residual_modes, residual_terms,
    shift, similarity_drift, times_i, with_powers,
)
from fundamental_wave_fit import MeridionalQuadrature, inner, renormalized_energy
from second_tail_correction import tail_refit
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, add, solve, term, times
from vertical_wave_probe import PI


def add_modes(left, right, scale=1):
    return {index: add_vectors(left.get(index, ZERO_VECTOR), real_scale(scale, right.get(index, ZERO_VECTOR)))
            for index in left.keys() | right.keys()}


def symmetric_modes(vector, index):
    m, n = index
    modes = {index: vector, (-m, n): reflected(vector)}
    modes.update({(-k, -l): conjugate(value) for (k, l), value in list(modes.items())})
    assert modes[index] == vector
    return modes


def radial_envelope(b, radial_power, z_power, window):
    monomial = with_powers(term(b), radial_power, z_power)
    return add(*(times((-1)**j * comb(window, j), shift(monomial, exponent=j))
                 for j in range(window + 1)))


def core_basis(windowed):
    steady_scales = ((3, 2), (3, 8), (3, 18)) if windowed else ((3, 0), (4, 0), (6, 0))
    pulse_scales = ((3, 4), (3, 16)) if windowed else ((3, 0), (5, 0))
    for power, window in steady_scales:
        potential = ZERO, (radial_envelope(power, 1, 1, window), {}), ZERO
        yield {(0, 0): curl(potential, (0, 0))}
        swirl = ZERO, (radial_envelope(power + F(1, 2), 1, 1, window), {}), ZERO
        yield {(0, 0): swirl}
    for power, window in pulse_scales:
        potential = ZERO, (radial_envelope(power, 1, 1, window), {}), ZERO
        yield symmetric_modes(curl(potential, (0, 2)), (0, 2))
        swirl = ZERO, ({}, radial_envelope(power + F(1, 2), 1, 1, window)), ZERO
        yield symmetric_modes(swirl, (0, 2))
    for horizontal in (True, False):
        radial_power = 19 if horizontal else 20
        for offset, window in (((0, 0), (0, 12), (0, 32)) if windowed else ((0, 0), (1, 0), (3, 0))):
            for parity in (0, 1):
                b = F(radial_power + 4 + parity, 2) + offset
                envelope = radial_envelope(b, radial_power, parity, window)
                for pair in ((envelope, {}), ({}, envelope)):
                    potential = (ZERO, ZERO, pair) if horizontal else (ZERO, pair, ZERO)
                    yield symmetric_modes(curl(potential, (19, 1)), (19, 1))
    for n in (0, 2):
        for horizontal in (True, False):
            radial_power = 38 if horizontal else 39
            parity = int(n == 0)
            b = F(radial_power + 4 + parity, 2)
            envelope = radial_envelope(b, radial_power, parity, 16 if windowed else 0)
            pair = envelope, {}
            potential = (ZERO, ZERO, pair) if horizontal else (ZERO, pair, ZERO)
            yield symmetric_modes(curl(potential, (38, n)), (38, n))


def residual(modes, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE):
    for (m, n), vector in modes.items():
        if modes.get((-m, n)) != reflected(vector) or modes.get((-m, -n)) != conjugate(vector):
            return residual_modes(residual_terms(modes, frequency, scale_squared, amplitude))
    keys = set(modes) | {(m + k, n + ell) for m, n in modes for k, ell in modes}
    curls = {index: curl(vector, index, frequency) for index, vector in modes.items()}
    result = {}
    for index in sorted(key for key in keys if min(key) >= 0):
        vector = residual_coefficient(modes, index, frequency, curls, scale_squared=scale_squared, amplitude=amplitude)
        if vector != ZERO_VECTOR:
            result.update(symmetric_modes(vector, index))
    return result


def linearized_residual(modes, vorticities, direction, frequency=FREQUENCY):
    result = {}
    for (m, n), vector in direction.items():
        index = m, n
        vorticity = curl(vector, index, frequency)
        linear = real_scale(SCALE_SQUARED, tuple(similarity_drift(part, n, frequency) for part in vector))
        result[index] = add_vectors(result.get(index, ZERO_VECTOR), linear, curl(vorticity, index, frequency))
        for (k, l), base in modes.items():
            target = m + k, n + l
            convection = add_vectors(cross(vorticity, base), cross(vorticities[k, l], vector))
            result[target] = add_vectors(result.get(target, ZERO_VECTOR), real_scale(AMPLITUDE, convection))
    return result


def pressure_gradients(index, offsets=(0, 1, 3), parities=None, frequency=FREQUENCY, *, unrestricted_mean=False):
    m, n = index
    if parities is None:
        parities = (0, 2) if m == 0 else (0, 1, 2)
    for offset in offsets:
        for parity in parities:
            scalar = with_powers(term(F(m + 2 + parity, 2) + offset, j=parity), m)
            if index == (0, 0) and unrestricted_mean:
                pairs = (scalar, {}),
            elif n == 0:
                pairs = ((scalar, {}),) if parity % 2 == 0 else (({}, scalar),)
            else:
                pairs = (scalar, {}), ({}, scalar)
            for pair in pairs:
                yield (derivative(pair, n, "radial", frequency), times_i(m, over_r(pair)),
                       derivative(pair, n, "vertical", frequency))


class MeridionalProjection:
    def __init__(self, basis, samples, *, sample_weights=None):
        self.basis = list(basis)
        self.directions = []
        for j, field in enumerate(self.basis):
            direction = samples.vector(field)
            if sample_weights is not None:
                direction = [value * weight for value, weight in zip(direction, sample_weights)]
            size = sqrt(inner(direction, direction))
            if size == 0:
                continue
            direction = [value / size for value in direction]
            coordinates = [0.0] * len(self.basis)
            coordinates[j] = 1 / size
            for _ in range(2):
                for old_direction, old_coordinates in self.directions:
                    overlap = inner(direction, old_direction)
                    direction = [a - overlap * b for a, b in zip(direction, old_direction)]
                    coordinates = [a - overlap * b for a, b in zip(coordinates, old_coordinates)]
            size = sqrt(inner(direction, direction))
            if size > 1e-7:
                self.directions.append(([value / size for value in direction], [value / size for value in coordinates]))

    def complement(self, values):
        for direction, _ in self.directions:
            overlap = inner(values, direction)
            values = [a - overlap * b for a, b in zip(values, direction)]
        return values

    def rational_projection(self, values):
        coordinates = [0.0] * len(self.basis)
        for direction, weights in self.directions:
            overlap = inner(values, direction)
            coordinates = [a + overlap * b for a, b in zip(coordinates, weights)]
        rational = [F(round(value * 10**10), 10**10) for value in coordinates]
        return add_vectors(ZERO_VECTOR, *(real_scale(value, field)
                                        for value, field in zip(rational, self.basis) if value))


def multiplicity(index):
    m, n = index
    return (2 if m else 1) * (2 if n else 1)


def conjugate_multiplicity(index):
    return 1 if index == (0, 0) else 2


def positive_residual_keys(velocity_keys):
    total = set(velocity_keys) | {(m + k, n + l) for m, n in velocity_keys for k, l in velocity_keys}
    return sorted(index for index in total if min(index) >= 0)


def sampled_modes(modes, samples):
    return {index: samples.vector(vector) for index, vector in modes.items()}


def complex_parts(values, size):
    return tuple([complex(a, b) for a, b in zip(values[i * size:(i + 1) * size],
                                                  values[(i + 1) * size:(i + 2) * size])]
                 for i in (0, 2, 4))


def flatten_complex(modes):
    result = {}
    for index, vector in modes.items():
        parts = []
        for axis in vector:
            parts.extend(value.real for value in axis)
            parts.extend(value.imag for value in axis)
        result[index] = parts
    return result


def add_sampled_cross(target, left, right, weights, scale=1.0):
    for axis, (a, b) in enumerate(((1, 2), (2, 0), (0, 1))):
        values = target[axis]
        for j, weight in enumerate(weights):
            values[j] += scale * (left[a][j] * right[b][j] - left[b][j] * right[a][j]) / weight


def sampled_residual(modes, samples, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE,
                     *, sectors=None):
    size = len(samples.points)
    weights = [point[3] for point in samples.points]
    amplitude_value = float(amplitude)
    fields, curls, result = {}, {}, {}
    for index, vector in modes.items():
        vorticity = curl(vector, index, frequency)
        fields[index] = complex_parts(samples.vector(vector), size)
        curls[index] = complex_parts(samples.vector(vorticity), size)
        if sectors is not None and index not in sectors:
            continue
        linear = add_vectors(
            real_scale(scale_squared, tuple(similarity_drift(part, index[1], frequency) for part in vector)),
            curl(vorticity, index, frequency),
        )
        result[index] = list(complex_parts(samples.vector(linear), size))
    for (m, n), vorticity in curls.items():
        for (k, ell), velocity in fields.items():
            index = (m + k, n + ell)
            if sectors is not None and index not in sectors:
                continue
            target = result.setdefault(index, [[0j] * size for _ in range(3)])
            add_sampled_cross(target, vorticity, velocity, weights, amplitude_value)
    return flatten_complex(result)


def sampled_linearization(background, direction, samples, frequency=FREQUENCY, scale_squared=SCALE_SQUARED,
                          amplitude=AMPLITUDE):
    size = len(samples.points)
    weights = [point[3] for point in samples.points]
    amplitude_value = float(amplitude)
    result = {}
    for index, vector in direction.items():
        n = index[1]
        vorticity = curl(vector, index, frequency)
        linear = add_vectors(real_scale(scale_squared, tuple(similarity_drift(part, n, frequency) for part in vector)),
                             curl(vorticity, index, frequency))
        value = result.setdefault(index, [[0j] * size for _ in range(3)])
        for a, part in zip(value, complex_parts(samples.vector(linear), size)):
            for i in range(size):
                a[i] += part[i]
        w = complex_parts(samples.vector(vector), size)
        zeta = complex_parts(samples.vector(vorticity), size)
        for (m, ell), (base, base_curl) in background.items():
            target = result.setdefault((index[0] + m, n + ell), [[0j] * size for _ in range(3)])
            for axis, (j, k) in enumerate(((1, 2), (2, 0), (0, 1))):
                values = target[axis]
                for i, weight in enumerate(weights):
                    convection = (zeta[j][i] * base[k][i] - zeta[k][i] * base[j][i]
                                  + base_curl[j][i] * w[k][i] - base_curl[k][i] * w[j][i])
                    values[i] += amplitude_value * convection / weight
    return flatten_complex(result)


def projected_samples(modes, keys, pressure, samples, *, row_size=None, count=multiplicity):
    result = []
    size = 6 * len(samples.points) if row_size is None else row_size
    for index in keys:
        if index in modes:
            factor = sqrt(count(index))
            values = pressure[index].complement(modes[index])
            result.extend(factor * value for value in values)
        else:
            result.extend([0.0] * size)
    return result


def gram_fit(columns, target, equality=None):
    scales = [sqrt(inner(column, column)) for column in columns]
    columns = [[value / scale for value in column] for column, scale in zip(columns, scales)]
    size = len(columns)
    matrix = [[0.0] * size for _ in columns]
    for i in range(size):
        for j in range(i + 1):
            matrix[i][j] = matrix[j][i] = inner(columns[i], columns[j])
        matrix[i][i] += 1e-5
    amplitudes = solve(matrix, [-inner(column, target) for column in columns])
    if equality is not None:
        row, right = equality
        constraint = [value / scale for value, scale in zip(row, scales)]
        length = sqrt(inner(constraint, constraint))
        if length:
            constraint = [value / length for value in constraint]
            response = solve(matrix, constraint)
            multiplier = (right / length - inner(constraint, amplitudes)) / inner(constraint, response)
            amplitudes = [value + multiplier * direction for value, direction in zip(amplitudes, response)]
    return [value / scale for value, scale in zip(amplitudes, scales)]


def verified_raw_upper(modes, pressure, samples, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, report=None, *,
                       amplitude=AMPLITUDE, force_samples=None, reflecting=True):
    total = interval(0)
    for index, vector in modes.items():
        if min(index) < 0:
            continue
        if reflecting:
            assert reflected(vector) == modes[-index[0], index[1]]
        else:
            assert conjugate(vector) == modes[-index[0], -index[1]]
        values = samples.vector(vector) if force_samples is None else force_samples[index]
        gradient = real_scale(-1, pressure[index].rational_projection(values))
        assert curl(gradient, index, frequency) == ZERO_VECTOR
        count = multiplicity(index) if reflecting else (1 if index == (0, 0) else 2)
        total += count * norm_squared(add_vectors(vector, gradient))
        if report is not None:
            report(index)
    if scale_squared == SCALE_SQUARED:
        length_lower = F("7.2801")
    else:
        scale = 10**6
        length_lower = F(isqrt(scale_squared.numerator * scale**2 // scale_squared.denominator), scale)
        if not length_lower:
            length_lower = scale_squared
    assert 0 < length_lower**2 <= scale_squared
    return total.high * amplitude**2 * PI.high**2 / (scale_squared * length_lower)


def report_verified_profile(modes, force, pressure, samples):
    upper = verified_raw_upper(force, pressure, samples)
    print("refitted full residual norm upper bound with fitted pressure", sqrt(float(upper)), flush=True)
    print("rationally rounded physical residual norm upper bound", 1 + isqrt(upper.numerator // upper.denominator),
          flush=True)
    _, _, defects = renormalized_energy(modes)
    defect = sum(defects, start=interval(0))
    print("total normalized energy defect", float(defect.low), float(defect.high), flush=True)
    if defect.high < 0:
        added_force_squared = AMPLITUDE**2 * PI.high**2 * (-defect.low) / (16 * F("7.2801"))
        print("limiting residual upper bound after the distant tail and mean-energy corrections",
              sqrt(float(upper)) + sqrt(float(added_force_squared)), flush=True)


def fit_profile(modes, directions, iterations, minimum_decay=5, verify_initial=True, save_selection=None,
                pressure_basis=pressure_gradients):
    for direction in directions:
        for index, vector in direction.items():
            assert divergence(vector, index) == ZERO
            for pair in vector:
                for polynomial in pair:
                    assert all(2 * b - k - j >= minimum_decay and (2 * b - k - j - 1) % 2 == 0
                               for b, k, j in polynomial)
    velocity_keys = set(modes).union(*(direction.keys() for direction in directions))
    keys = sorted((m, n) for m, n in velocity_keys | {(a + b, s + t) for a, s in velocity_keys
                                                      for b, t in velocity_keys} if m >= 0 and n >= 0)
    samples = MeridionalQuadrature(40, 16)
    pressure = {key: MeridionalProjection(pressure_basis(key), samples) for key in keys}
    force_samples = sampled_residual(modes, samples)
    if verify_initial:
        initial = residual(modes)
        initial_upper = verified_raw_upper(initial, pressure, samples)
        print("initial full residual norm upper bound with fitted pressure", sqrt(float(initial_upper)), flush=True)
    for step in range(iterations):
        curls = {index: curl(vector, index) for index, vector in modes.items()}
        sample_size = len(samples.points)
        background = {index: (complex_parts(samples.vector(vector), sample_size),
                              complex_parts(samples.vector(curls[index]), sample_size))
                      for index, vector in modes.items()}
        actions = [sampled_linearization(background, direction, samples) for direction in directions]
        if step == 0:
            test_position = next(i for i, direction in enumerate(directions) if (19, 1) in direction)
            test = directions[test_position]
            expected = linearized_residual(modes, curls, test)
            reference = projected_samples(sampled_modes(expected, samples), keys, pressure, samples)
            comparison = projected_samples(actions[test_position], keys, pressure, samples)
            difference = [a - b for a, b in zip(reference, comparison)]
            assert inner(difference, difference) < 1e-8 * inner(reference, reference)
        values = projected_samples(force_samples, keys, pressure, samples)
        old_squared = inner(values, values)
        columns = [projected_samples(action, keys, pressure, samples) for action in actions]
        fit = gram_fit(columns, values)
        for trial in range(7):
            denominator = 10**10
            amplitude = [F(round(value * denominator / 2**trial), denominator) for value in fit]
            candidate = modes
            for amount, direction in zip(amplitude, directions):
                if amount:
                    candidate = add_modes(candidate, direction, amount)
            new_force = sampled_residual(candidate, samples)
            check = projected_samples(new_force, keys, pressure, samples)
            new_squared = inner(check, check)
            if new_squared < old_squared:
                modes, force_samples = candidate, new_force
                print("fit iteration", step + 1, "accepted step", F(1, 2**trial), "sampled norm fraction",
                      sqrt(new_squared / old_squared), flush=True)
                break
        else:
            break
    if save_selection is not None:
        save_selection(modes)
    force = residual(modes)
    exact_samples = projected_samples(sampled_modes(force, samples), keys, pressure, samples)
    approximate_samples = projected_samples(force_samples, keys, pressure, samples)
    differences = [a - b for a, b in zip(exact_samples, approximate_samples)]
    assert inner(differences, differences) < 1e-8 * inner(exact_samples, exact_samples)
    report_verified_profile(modes, force, pressure, samples)
    return modes


def run_core_fit(windowed=False, iterations=2):
    return fit_profile(tail_refit(), list(core_basis(windowed)), iterations)


if __name__ == "__main__":
    run_core_fit()
