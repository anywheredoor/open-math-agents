from fractions import Fraction as F
from functools import cache
from math import lcm, pi, sqrt

from corrected_axisymmetric_seed import interval, radial_enclosure
from counterrotating_mean_probe import FREQUENCY, toroidal_feedback, untilted_similarity_powers
from joint_seed_fit import candidate_fit, fields
from packed_polynomial_square import packed_product, packed_square
from pulsating_swirl_probe import fit_swirl, scaled, weighted
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, add, curl_potential, term, times
from vertical_wave_probe import PI, R2, apply, combination, half_radial_anchor, integral, lift, radial_factor, spherical_weight


ZERO = ({}, {})
ZERO_VECTOR = ZERO, ZERO, ZERO


def add_vectors(*vectors):
    return tuple(combination(*parts) for parts in zip(*vectors))


def real_scale(factor, vector):
    return tuple(scaled(factor, part) for part in vector)


def with_powers(polynomial, r_power, z_power=0):
    return {(b, r_power, j + z_power): value for (b, j), value in polynomial.items()}


def shift(polynomial, exponent=0, r_power=0, z_power=0):
    return {(b + exponent, k + r_power, j + z_power): value for (b, k, j), value in polynomial.items()}


def integer_terms(polynomial, exponent_denominator, denominator=None):
    if denominator is None:
        denominator = lcm(*(coefficient.denominator for coefficient in polynomial.values()))
    terms = [(b.numerator * (exponent_denominator // b.denominator), k, j,
              coefficient.numerator * (denominator // coefficient.denominator))
             for (b, k, j), coefficient in polynomial.items()]
    return terms, denominator


def add_integer_product(result, left, right, scale=1):
    packed = packed_product(left, right)
    if packed is not None:
        for key, value in packed.items():
            result[key] = result.get(key, 0) + scale * value
        return
    for b, k, j, coefficient in left:
        value = coefficient * scale
        for c, l, i, other in right:
            key = b + c, k + l, j + i
            result[key] = result.get(key, 0) + value * other


def multiply(left, right):
    exponent_denominator = lcm(*(b.denominator for polynomial in (left, right) for b, _, _ in polynomial))
    left_terms, left_denominator = integer_terms(left, exponent_denominator)
    right_terms, right_denominator = integer_terms(right, exponent_denominator)
    result = {}
    add_integer_product(result, left_terms, right_terms)
    denominator = left_denominator * right_denominator
    return {(F(b, exponent_denominator), k, j): F(total, denominator)
            for (b, k, j), total in result.items() if total}


def integer_square(terms):
    packed = packed_square(terms)
    if packed is not None:
        return packed
    result = {}
    for i, (b, k, j, value) in enumerate(terms):
        diagonal = 2 * b, 2 * k, 2 * j
        result[diagonal] = result.get(diagonal, 0) + value**2
        for c, l, p, other in terms[:i]:
            key = b + c, k + l, j + p
            result[key] = result.get(key, 0) + 2 * value * other
    return result


def square(polynomial):
    exponent_denominator = lcm(*(b.denominator for b, _, _ in polynomial))
    terms, denominator = integer_terms(polynomial, exponent_denominator)
    result = integer_square(terms)
    return {(F(b, exponent_denominator), k, j): F(total, denominator**2)
            for (b, k, j), total in result.items() if total}


def product(left, right):
    a, b = left
    c, d = right
    return add(multiply(a, c), times(-1, multiply(b, d))), add(multiply(a, d), multiply(b, c))


def times_i(value, pair):
    return times(-value, pair[1]), times(value, pair[0])


def over_r(pair):
    return apply(lambda p: shift(p, r_power=-1), pair)


def derivative(pair, n, axis, frequency=FREQUENCY):
    r_step, z_step = (1, 0) if axis == "radial" else (0, 1)

    def differentiate(polynomial):
        powers = {(b, k - r_step, j - z_step): (k * r_step + j * z_step) * value
                  for (b, k, j), value in polynomial.items() if k * r_step + j * z_step}
        weight = {(b + 1, k + r_step, j + z_step): -2 * b * value
                  for (b, k, j), value in polynomial.items() if b}
        return add(powers, weight)

    phase = apply(lambda p: shift(p, exponent=1, r_power=r_step, z_power=z_step), pair)
    return combination(apply(differentiate, pair), times_i(-2 * n * frequency, phase))


def curl(vector, index, frequency=FREQUENCY):
    radial, angular, vertical = vector
    m, n = index
    return (
        combination(times_i(m, over_r(vertical)), scaled(-1, derivative(angular, n, "vertical", frequency))),
        combination(derivative(radial, n, "vertical", frequency), scaled(-1, derivative(vertical, n, "radial", frequency))),
        combination(derivative(angular, n, "radial", frequency), over_r(angular), times_i(-m, over_r(radial))),
    )


def divergence(vector, index, frequency=FREQUENCY):
    radial, angular, vertical = vector
    m, n = index
    return combination(derivative(radial, n, "radial", frequency), over_r(radial), times_i(m, over_r(angular)),
                       derivative(vertical, n, "vertical", frequency))


def similarity_drift(pair, n, frequency=FREQUENCY):
    # Combine the derivative of the radial phase with time differentiation using q*t0=1-t0.
    def differentiate(polynomial):
        homogeneous = {(b, k, j): (F(1 + k + j, 2) - b) * value for (b, k, j), value in polynomial.items()}
        remainder = {(b + 1, k, j): b * value for (b, k, j), value in polynomial.items()}
        return add(homogeneous, remainder)

    return combination(apply(differentiate, pair),
                       times_i(n * frequency, apply(lambda p: shift(p, exponent=1), pair)))


def cross(left, right):
    return tuple(combination(product(left[j], right[k]), scaled(-1, product(left[k], right[j])))
                 for j, k in ((1, 2), (2, 0), (0, 1)))


def integer_vector(vector, exponent_denominator):
    denominator = lcm(*(value.denominator for pair in vector for poly in pair for value in poly.values()))
    parts = tuple(tuple(integer_terms(poly, exponent_denominator, denominator)[0] for poly in pair)
                  for pair in vector)
    return parts, denominator


def add_integer_cross(result, left, right, scale):
    for axis, (j, k) in enumerate(((1, 2), (2, 0), (0, 1))):
        for a in (0, 1):
            for b in (0, 1):
                sign = -scale if a == b == 1 else scale
                add_integer_product(result[axis][a ^ b], left[j][a], right[k][b], sign)
                add_integer_product(result[axis][a ^ b], left[k][a], right[j][b], -sign)


def conjugate(vector):
    return tuple((real, times(-1, imaginary)) for real, imaginary in vector)


def reflected(vector):
    return tuple(apply(lambda p: {(b, k, j): (-1)**(j + sign) * value for (b, k, j), value in p.items()}, part)
                 for sign, part in zip((0, 1, 1), vector))


def profile_fields(amplitude, number):
    potential, steady_swirl = map(untilted_similarity_powers, fields(candidate_fit(6)))
    poloidal_potential = (ZERO, (with_powers(lift(potential), 1, 1), {}), ZERO)
    mean = add_vectors(curl(poloidal_potential, (0, 0)), (ZERO, (with_powers(lift(steady_swirl), 1, 1), {}), ZERO))

    positive_potential = times(amplitude / 2, add(term(10), times(-1, term(F(21, 2), j=1))))
    positive_wave = curl((ZERO, ZERO, (with_powers(positive_potential, number), {})), (number, 1))
    negative_wave = reflected(positive_wave)

    degree = 2 * number - 1
    _, harmonic = toroidal_feedback(10, number)
    target = scaled(-AMPLITUDE * amplitude**2, weighted(R2, harmonic))
    profiles = tuple(map(lift, curl_potential(potential)))
    basis = [term(F(43, 2) + extra + j, j=2 * j) for j in range(3) for extra in range(4)]
    envelope = fit_swirl(basis, target, degree, profiles)
    pulsation = ZERO, apply(lambda p: with_powers(p, degree, 1), envelope), ZERO

    modes = {(0, 0): mean, (number, 1): positive_wave, (-number, 1): negative_wave, (0, 2): pulsation}
    modes.update({(-m, -n): conjugate(vector) for (m, n), vector in list(modes.items()) if n})
    for index, vector in modes.items():
        assert divergence(vector, index) == ZERO
    return modes


def residual_coefficient(modes, index, frequency=FREQUENCY, curls=None, *, scale_squared=SCALE_SQUARED,
                         amplitude=AMPLITUDE):
    m, n = index
    velocity = modes.get(index, ZERO_VECTOR)
    if curls is None:
        curls = {key: curl(vector, key, frequency) for key, vector in modes.items()
                 if (m - key[0], n - key[1]) in modes or key == index}
    linear = add_vectors(real_scale(scale_squared, tuple(similarity_drift(part, n, frequency) for part in velocity)),
                         curl(curls.get(index, ZERO_VECTOR), index, frequency))
    pairs = [(vorticity, modes[m - k, n - ell]) for (k, ell), vorticity in curls.items()
             if (m - k, n - ell) in modes]
    if not pairs:
        return linear
    vectors = [linear, *(v for pair in pairs for v in pair)]
    exponent_denominator = lcm(*(b.denominator for v in vectors for pair in v for p in pair for b, _, _ in p))
    line, line_denominator = integer_vector(linear, exponent_denominator)
    products = []
    for left, right in pairs:
        a, denom_a = integer_vector(left, exponent_denominator)
        b, denom_b = integer_vector(right, exponent_denominator)
        products.append((a, b, denom_a * denom_b * amplitude.denominator))
    denominator = lcm(line_denominator, *(den for _, _, den in products))
    scale = denominator // line_denominator
    result = tuple(tuple({(b, k, j): scale * value for b, k, j, value in p} for p in pair) for pair in line)
    for a, b, den in products:
        add_integer_cross(result, a, b, amplitude.numerator * (denominator // den))
    return tuple(tuple({(F(b, exponent_denominator), k, j): F(value, denominator)
                        for (b, k, j), value in p.items() if value} for p in pair) for pair in result)


def residual_terms(modes, frequency=FREQUENCY, scale_squared=SCALE_SQUARED, amplitude=AMPLITUDE):
    curls = {index: curl(vector, index, frequency) for index, vector in modes.items()}
    # The independent wave multiplier assigns degrees zero, one and two
    # to the mean, fundamental waves and pulsation, respectively.
    terms = {
        (index, abs(index[1])): add_vectors(
            real_scale(scale_squared, tuple(similarity_drift(part, index[1], frequency) for part in vector)),
            curl(curls[index], index, frequency),
        )
        for index, vector in modes.items()
    }
    for (left_m, left_n), vorticity in curls.items():
        for (right_m, right_n), velocity in modes.items():
            key = (left_m + right_m, left_n + right_n), abs(left_n) + abs(right_n)
            terms[key] = add_vectors(terms.get(key, ZERO_VECTOR), real_scale(amplitude, cross(vorticity, velocity)))
    return terms


def residual_modes(terms):
    residuals = {}
    for (index, _), vector in terms.items():
        residuals[index] = add_vectors(residuals.get(index, ZERO_VECTOR), vector)
    for (m, n), vector in residuals.items():
        assert conjugate(vector) == residuals[-m, -n]
    return {index: value for index, value in residuals.items() if value != ZERO_VECTOR}


def spatial_integral(polynomial, subtract_tail=False):
    polynomials = {}
    for (b, k, j), value in polynomial.items():
        if j % 2 == 0:
            assert k % 2 == 0 and k >= 0
            if subtract_tail:
                power = 1 + (k + j) // 2
                assert b >= power and (b - power).denominator == 1
                if b == power:
                    # The radial integrand tends to one. Subtract it and integrate by parts.
                    b, value = b + 1, -2 * power * value
            poly = polynomials.setdefault(k, {})
            poly[b, j] = poly.get((b, j), 0) + value
    return sum((integral(poly, k // 2 + 1) for k, poly in polynomials.items()), start=interval(0))


@cache
def beta_weight(twice_exponent, k, j):
    exponent, angle = F(twice_exponent, 2), j // 2
    return radial_factor(1 + k // 2 + angle, exponent, F(0)) * spherical_weight(angle, k // 2)


def integrate_integer_density(coefficients, denominator):
    weighted = [[], []]
    for (twice_exponent, k, j), coefficient in coefficients.items():
        if not coefficient or j % 2:
            continue
        assert k >= 0 and k % 2 == 0
        weight = beta_weight(twice_exponent, k, j)
        weighted[twice_exponent % 2].append((coefficient * weight.numerator, weight.denominator))
    rational = []
    for group in weighted:
        common = lcm(*(den for _, den in group))
        numerator = sum(value * (common // den) for value, den in group)
        rational.append(F(numerator, common * denominator))
    return rational


def integrate_integer_square(polynomial):
    terms, denominator = integer_terms(polynomial, 2)
    return integrate_integer_density(integer_square(terms), denominator**2)


def norm_squared(vector, subtract_tail=False):
    if not subtract_tail and all(b.denominator in (1, 2) for pair in vector
                                 for polynomial in pair for b, _, _ in polynomial):
        integrals = [integrate_integer_square(polynomial) for pair in vector for polynomial in pair]
        whole, half = map(sum, zip(*integrals))
        return whole * radial_enclosure(0, F(1)) + half * half_radial_anchor(F(0))
    squared = add(*(square(component) for pair in vector for component in pair))
    return spatial_integral(squared, subtract_tail)


def spatial_inner(left, right):
    if all(b.denominator in (1, 2) for vector in (left, right) for pair in vector
           for polynomial in pair for b, _, _ in polynomial):
        left_integer, left_denominator = integer_vector(left, 2)
        right_integer, right_denominator = integer_vector(right, 2)
        coefficients = {}
        for a, b in zip(left_integer, right_integer):
            for p, q in zip(a, b):
                add_integer_product(coefficients, p, q)
        whole, half = integrate_integer_density(coefficients, left_denominator * right_denominator)
        return whole * radial_enclosure(0, F(1)) + half * half_radial_anchor(F(0))
    density = add(*(multiply(a, b) for parts in zip(left, right) for a, b in zip(*parts)))
    return spatial_integral(density)


def projection_bounds(vector, index):
    upper = norm_squared(vector)
    vorticity = curl(vector, index)
    if vorticity == ZERO_VECTOR:
        return interval(0), upper
    curl_norm = norm_squared(vorticity)
    test_norm = norm_squared(curl(vorticity, index))
    assert curl_norm.low > 0 and test_norm.low > 0
    return curl_norm * curl_norm / test_norm, upper


def amplitude_path_bounds(terms, number, scale_squared_low, scale_squared_high):
    fundamental = number, 1
    for degree in (1, 3):
        wave = terms[fundamental, degree]
        assert terms[(-number, 1), degree] == reflected(wave)
        assert terms[(-number, -1), degree] == conjugate(wave)
        assert terms[(number, -1), degree] == conjugate(reflected(wave))

    linear_lower, _ = projection_bounds(terms[fundamental, 1], fundamental)
    cubic_upper = norm_squared(terms[fundamental, 3])
    mean_bounds = [norm_squared(terms[(0, 0), degree]) for degree in (0, 2, 4)]
    print("amplitude path: fundamental linear lower, cubic upper",
          sqrt(float(4 * linear_lower.low * scale_squared_low)),
          sqrt(float(4 * cubic_upper.high * scale_squared_high)), flush=True)
    print("amplitude path: steady mean force upper bounds by amplitude degree",
          [sqrt(float(value.high * scale_squared_high)) for value in mean_bounds], flush=True)

    assert 4 * linear_lower.low * scale_squared_low > 57000**2
    assert 4 * cubic_upper.high * scale_squared_high < 300**2
    for bound, upper in zip(mean_bounds, (11000, 75000, 1)):
        assert bound.high * scale_squared_high < upper**2
    assert (57000 - 4 * 300)**2 - 2 * 11000 * (75000 + 4) > 1_400_000_000
    # Above multiplier two, the steady double-azimuthal mode already exceeds the original mean.
    assert 4 * 4600 > 11000


if __name__ == "__main__":
    number = 19
    amplitude = F(round(sqrt(0.04974257) * 10**12), 10**12)
    modes = profile_fields(amplitude, number)
    terms = residual_terms(modes)
    residuals = residual_modes(terms)
    second_swirl = norm_squared((residuals[0, 2][1],))
    assert F("0.0203") < second_swirl.low <= second_swirl.high < F("0.0205")
    pulsation = modes[0, 2][1]
    fourth_centrifugal = scaled(-AMPLITUDE, over_r(product(pulsation, pulsation))), ZERO, ZERO
    assert curl(fourth_centrifugal, (0, 4)) == curl(residuals[0, 4], (0, 4))

    scale = float(AMPLITUDE) * pi / float(SCALE_SQUARED)**0.75
    length_low, length_high = F("7.2801"), F("7.2802")
    assert length_low**2 < SCALE_SQUARED < length_high**2
    scale_squared_low = AMPLITUDE**2 * PI.low**2 / (SCALE_SQUARED * length_high)
    scale_squared_high = AMPLITUDE**2 * PI.high**2 / (SCALE_SQUARED * length_low)
    lower_total, upper_total = interval(0), interval(0)
    for (m, n), residual in sorted(residuals.items(), key=lambda entry: (entry[0][1], entry[0][0])):
        if n < 0 or (n == 0 and m < 0):
            continue
        count = 1 if (m, n) == (0, 0) else 2
        lower, upper = projection_bounds(residual, (m, n))
        lower_total += count * lower
        upper_total += count * upper
        if abs(m) == number and n == 1:
            assert count * lower.low * scale_squared_low > 40500**2
        if m == 2 * number and n == 0:
            assert all(order == 2 or vector == ZERO_VECTOR
                       for (index, order), vector in terms.items() if index == (m, n))
            assert count * lower.low * scale_squared_low > 4600**2
        print((m, n), "after conjugate multiplicity", scale * sqrt(count * float(lower.low)),
              scale * sqrt(count * float(upper.high)), flush=True)
    assert lower_total.low * scale_squared_low > 57600**2
    assert upper_total.high * scale_squared_high < 107400**2
    print("full pressure-minimized spacetime residual", scale * sqrt(float(lower_total.low)),
          scale * sqrt(float(upper_total.high)), flush=True)
    amplitude_path_bounds(terms, number, scale_squared_low, scale_squared_high)
