"""Exact real heights and the ordinary CM height pencil for E_57715."""

import argparse
from fractions import Fraction as Q
from itertools import permutations
from math import gcd, isqrt, lcm, prod


D = 57715
P = 13
POINTS = tuple(tuple(map(Q, point)) for point in (
    (-56644, 2633946), (-37485, 8496600), (-19600, 7599900), (91035, 21241500),
))


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if y == -v:
            return None
        slope = (3 * x**2 - D**2) / (2 * y)
    else:
        slope = (v - y) / (u - x)
    new_x = slope**2 - x - u
    return new_x, slope * (x - new_x) - y


def multiply(count, point):
    result = None
    while count:
        if count % 2:
            result = add(result, point)
        count //= 2
        if count:
            point = add(point, point)
    return result


def product_bounds(x, y):
    products = tuple(a * b for a in x for b in y)
    return min(products), max(products)


def signed_permutations(size):
    for order in permutations(range(size)):
        inversions = sum(a > b for i, a in enumerate(order) for b in order[i + 1:])
        yield order, (-1) ** inversions


def log_between_one_and_two(x):
    t = (x - 1) / (x + 1)
    partial = 2 * sum(t ** (2 * k + 1) / (2 * k + 1) for k in range(14))
    remainder = 2 * t**29 / (29 * (1 - t*t))
    return partial, partial + remainder


LOG_TWO = log_between_one_and_two(Q(2))


def log_integer(value):
    exponent = value.bit_length() - 1
    if exponent <= 21:
        lower = upper = Q(value, 2**exponent)
    else:
        leading = value >> (exponent - 21)
        lower, upper = Q(leading, 2**21), Q(leading + 1, 2**21)
    return (
        exponent * LOG_TWO[0] + log_between_one_and_two(lower)[0],
        exponent * LOG_TWO[1] + log_between_one_and_two(upper)[1],
    )


def duplicate_scaled(a, b):
    numerator = (a*a + b*b)**2
    denominator = 4*a*b*(a*a - b*b)
    common = 4 if a % 2 and b % 2 else 1
    return numerator // common, denominator // common


def real_height(point):
    a, b = (point[0] / D).as_integer_ratio()
    for _ in range(6):
        a, b = duplicate_scaled(a, b)
    assert a >= b > 0 and a % 2 and b % 2 == 0
    low, high = log_integer(a)
    return low / 4**6, (high + 2 * LOG_TWO[1] / 3) / 4**6


def real_regulator():
    diagonal = tuple(map(real_height, POINTS))
    matrix = [[diagonal[i] if i == j else None for j in range(4)] for i in range(4)]
    for i, point in enumerate(POINTS):
        for j, other in enumerate(POINTS[:i]):
            lower, upper = real_height(add(point, other))
            left, right = diagonal[i], diagonal[j]
            matrix[i][j] = matrix[j][i] = (
                (lower - left[1] - right[1]) / 2,
                (upper - left[0] - right[0]) / 2,
            )
    lower = upper = Q(0)
    for order, sign in signed_permutations(4):
        term = (Q(sign), Q(sign))
        for i, j in enumerate(order):
            term = product_bounds(term, matrix[i][j])
        lower += term[0]
        upper += term[1]
    return lower, upper


def no_short_points():
    threshold = Q(43, 10)
    assert log_integer(110)[0] > threshold + LOG_TWO[1] / 2
    candidates = []
    for a in range(2, 111):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            quotient, remainder = divmod(a*b*(a-b)*(a+b), D)
            if remainder == 0 and isqrt(quotient)**2 == quotient:
                candidates.append((a, b))
                numerator, _ = duplicate_scaled(a, b)
                assert log_integer(numerator)[0] > 4 * threshold
    assert candidates == [(80, 17), (97, 63)]
    assert 4 * Q(750, 9) < threshold**4
    return candidates


def reduce_fraction(value, modulus):
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def normalized_unit_log(unit, prime, depth):
    """Compute log(unit) / log(1 + prime) modulo prime or prime squared."""
    modulus = prime**depth
    fermat_quotient = (pow(unit, prime - 1, prime * modulus) - 1) // prime
    normalizer = prime - 1
    if depth == 2:
        half = pow(2, -1, modulus)
        fermat_quotient -= prime * fermat_quotient**2 * half
        normalizer *= 1 - prime * half
    return fermat_quotient * pow(normalizer, -1, modulus) % modulus


def local_height(multiple, prime, multiplier, depth=1):
    modulus = prime**depth
    x, y = multiple
    assert y*y == x**3 - D**2*x
    denominator = isqrt(x.denominator)
    a, b = x * denominator**2, y * denominator**3
    assert a.denominator == b.denominator == 1 and denominator % prime == 0
    # Square CM gives sigma(t)/t = 1 + O(t^4) in this short model.
    sigma_over_denominator = reduce_fraction(-a / b, prime * modulus)
    height = normalized_unit_log(sigma_over_denominator, prime, depth)
    height = height * pow(multiplier**2, -1, modulus) % modulus
    logarithm = reduce_fraction(-x / (y * prime * multiplier), modulus)
    return height, logarithm


def cyclotomic_height_matrix(multiples=None, prime=P, multiplier=20, depth=1):
    modulus = prime**depth
    if multiples is None:
        multiples = tuple(multiply(multiplier, point) for point in POINTS)
    heights, logarithms = zip(*(local_height(point, prime, multiplier, depth) for point in multiples))
    matrix = [[-2 * heights[i] % modulus if i == j else 0 for j in range(4)] for i in range(4)]
    for i, point in enumerate(multiples):
        for j, other in enumerate(multiples[:i]):
            sum_height, _ = local_height(add(point, other), prime, multiplier, depth)
            matrix[i][j] = matrix[j][i] = (heights[i] + heights[j] - sum_height) % modulus
    determinant = sum(sign * prod(matrix[i][j] for i, j in enumerate(order))
                      for order, sign in signed_permutations(4)) % modulus
    return matrix, determinant, logarithms


def gaussian_product(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def gaussian_quotient(a, b):
    norm = b[0]**2 + b[1]**2
    real, imag = gaussian_product(a, (b[0], -b[1]))
    assert real % norm == imag % norm == 0
    return real // norm, imag // norm


def reduced_gaussian_fraction(real, imag):
    denominator = lcm(real.denominator, imag.denominator)
    a, b = int(real*denominator), int(imag*denominator)
    common = gcd(a, b, denominator)
    a, b, denominator = a // common, b // common, denominator // common
    index = gcd(a*a + b*b, denominator)
    if index == 1:
        return (a, b), (denominator, 0)

    # The primitive ideal is the lattice x = slope*y (mod index).
    slope = a * pow(b, -1, index) % index
    previous, coordinate = index, slope
    bound = isqrt(index)
    while coordinate > bound:
        previous, coordinate = coordinate, previous % coordinate
    # At this remainder the complementary Euclidean coefficient is < sqrt(index).
    # The lattice vector has norm a positive multiple of index below 2*index.
    other = isqrt(index - coordinate**2)
    assert coordinate**2 + other**2 == index
    if (coordinate - slope * other) % index:
        other = -other
    assert (coordinate - slope * other) % index == 0
    generator = (coordinate, other)
    return gaussian_quotient((a, b), generator), gaussian_quotient((denominator, 0), generator)


def square_denominator(denominator):
    """Return a Gaussian square root after multiplying the input by a unit."""
    real, imag = denominator
    root_norm = isqrt(real*real + imag*imag)
    for unit_multiple, unit in ((denominator, (1, 0)), ((-imag, real), (0, 1))):
        real, imag = unit_multiple
        if (root_norm + real) % 2:
            continue
        a, b = isqrt((root_norm + real) // 2), isqrt((root_norm - real) // 2)
        if imag < 0:
            b = -b
        if gaussian_product((a, b), (a, b)) == unit_multiple:
            return (a, b), unit
    raise ValueError("Expected a Gaussian square denominator up to units")


def anticyclotomic_height(left, right, prime, multiplier, imaginary_unit, depth=1):
    # The inputs already lie in the formal groups. Form left + [i]right.
    x, y = left
    u, v = right
    slope_real, slope_imag = y / (x + u), -v / (x + u)
    x_real = slope_real**2 - slope_imag**2 - x + u
    x_imag = 2*slope_real*slope_imag
    y_real = slope_real*(x-x_real) + slope_imag*x_imag - y
    y_imag = slope_imag*(x-x_real) - slope_real*x_imag
    numerator, denominator = reduced_gaussian_fraction(x_real, x_imag)
    root, unit = square_denominator(denominator)
    a = gaussian_product(numerator, unit)
    root_cube = gaussian_product(root, gaussian_product(root, root))
    normalized_y = gaussian_product((y_real, y_imag), root_cube)
    assert all(part.denominator == 1 for part in normalized_y)
    c = tuple(map(int, normalized_y))
    modulus = prime ** (depth + 1)
    first = (a[0] + imaginary_unit*a[1]) * pow((c[0]+imaginary_unit*c[1]) % modulus, -1, modulus)
    second = (a[0] - imaginary_unit*a[1]) * pow((c[0]-imaginary_unit*c[1]) % modulus, -1, modulus)
    ratio = first * pow(second % modulus, -1, modulus) % modulus
    height = normalized_unit_log(ratio, prime, depth)
    return height * pow(multiplier**2, -1, prime**depth) % prime**depth


def anticyclotomic_height_matrix(multiples=None, prime=P, multiplier=20, imaginary_unit=70, depth=1):
    modulus = prime**depth
    if multiples is None:
        multiples = tuple(multiply(multiplier, point) for point in POINTS)
    matrix = [[0 for _ in POINTS] for _ in POINTS]
    for i, point in enumerate(multiples):
        for j, other in enumerate(multiples[:i]):
            # h^-(other + [i]point) / (2 log(1+p)), with the negative-log convention.
            height = anticyclotomic_height(other, point, prime, multiplier, imaginary_unit, depth)
            entry = -height * pow(2, -1, modulus) % modulus
            matrix[i][j], matrix[j][i] = entry, -entry % modulus
    return matrix


def height_pencil(cyclotomic, anticyclotomic, modulus=P, imaginary_unit=5):
    # Coefficients in v for det(H + v * i^{-1} J).
    size = len(cyclotomic)
    inverse_i = pow(imaginary_unit, -1, modulus)
    result = [0] * (size + 1)
    for order, sign in signed_permutations(size):
        term = [sign]
        for i, j in enumerate(order):
            new_term = [0] * (len(term) + 1)
            for k, coefficient in enumerate(term):
                new_term[k] += coefficient * cyclotomic[i][j]
                new_term[k+1] += coefficient * inverse_i * anticyclotomic[i][j]
            term = new_term
        result = [(a + b) % modulus for a, b in zip(result, term)]
    return result


def verify_local_heights(prime, restricted=False):
    assert prime >= 5 and prime % 4 == 1 and D % prime
    assert all(prime % candidate for candidate in range(2, isqrt(prime) + 1))
    squares = {x * x % prime for x in range(1, prime)}
    reduction_order = 1
    for x in range(prime):
        value = (x**3 - D**2 * x) % prime
        reduction_order += int(value == 0) + 2 * int(value in squares)
    multiplier = lcm(reduction_order, 4)
    assert multiplier % prime
    root = next(x for x in range(prime) if (x*x + 1) % prime == 0)
    depth = 2 if restricted else 1
    imaginary_unit = root
    for k in range(1, depth + 1):
        modulus = prime**k
        lift = (-(imaginary_unit**2 + 1) // modulus * pow(2*root, -1, prime)) % prime
        imaginary_unit += modulus * lift
    assert (imaginary_unit**2 + 1) % prime ** (depth + 1) == 0
    multiples = tuple(multiply(multiplier, point) for point in POINTS)
    cyclotomic, determinant, logarithms = cyclotomic_height_matrix(multiples, prime, multiplier, depth)
    anticyclotomic = anticyclotomic_height_matrix(multiples, prime, multiplier, imaginary_unit, depth)
    if restricted:
        modulus = prime**depth
        inverse_i = pow(imaginary_unit, -1, modulus)
        matrix = [[(h + inverse_i * j) % modulus for h, j in zip(h_row, j_row)]
                  for h_row, j_row in zip(cyclotomic, anticyclotomic)]
        inverse_first_log = pow(logarithms[0], -1, modulus)
        ratios = [logarithm * inverse_first_log % modulus for logarithm in logarithms]
        strict_cyclotomic, strict_anticyclotomic = (
            [[(form[i][j] - ratios[i] * form[0][j] - ratios[j] * form[i][0]
               + ratios[i] * ratios[j] * form[0][0]) % modulus
              for j in range(1, 4)] for i in range(1, 4)]
            for form in (cyclotomic, anticyclotomic)
        )
        strict_anti_scaled = [[inverse_i * entry % modulus for entry in row]
                              for row in strict_anticyclotomic]
        strict = [[(h + j) % modulus for h, j in zip(h_row, j_row)]
                  for h_row, j_row in zip(strict_cyclotomic, strict_anti_scaled)]
        pencil = height_pencil(strict_cyclotomic, strict_anticyclotomic, modulus, imaginary_unit)
        assert pencil[1] == pencil[3] == 0
        assert pencil[0] % prime != 0
        roots = [u for u in range(modulus)
                 if (pencil[0] * u**3 + pencil[2] * u) % modulus == 0]
        print(f"p={prime}, multiplier={multiplier}, i mod p^3={imaginary_unit}")
        print("Divided formal logarithms:", logarithms)
        print("Height matrix before restriction:", matrix)
        print("Ratios to the first logarithm:", ratios[1:])
        print("Restricted height matrix:", strict)
        print("Restricted determinant:", sum(pencil) % modulus)
        print("Restricted cyclotomic matrix:", strict_cyclotomic)
        print("Restricted anticyclotomic matrix scaled by i^{-1}:", strict_anti_scaled)
        print("Restricted pencil coefficients:", pencil)
        print(f"Projective roots [u:1] modulo {modulus}:", roots)
        return
    pencil = height_pencil(cyclotomic, anticyclotomic, prime, root)
    roots = [u for u in range(prime)
             if sum(coefficient * u**(4-k) for k, coefficient in enumerate(pencil)) % prime == 0]
    print(f"p={prime}, #E(F_p)={reduction_order}, multiplier={multiplier}, i mod p^2={imaginary_unit}")
    print("Cyclotomic height matrix:", cyclotomic)
    print("Cyclotomic determinant:", determinant)
    print("Divided formal logarithms:", logarithms)
    print("Anticyclotomic cross-height matrix:", anticyclotomic)
    print("Pencil coefficients:", pencil)
    print("Projective roots [u:1]:", roots, "with [1:0] a root:", pencil[0] == 0)


def sqrt_bounds(x):
    scale = 10**12
    lower = isqrt(x.numerator * scale**2 // x.denominator)
    return Q(lower, scale), Q(lower + 1, scale)


def arctangent_bounds(inverse):
    z = Q(1, inverse)
    partial = sum((-1)**k * z**(2*k+1) / (2*k+1) for k in range(10))
    return partial, partial + z**21 / 21


def real_period():
    a, b = (Q(1), Q(1)), sqrt_bounds(Q(1, 2))
    for _ in range(4):
        a, b = ((a[0]+b[0])/2, (a[1]+b[1])/2), (
            sqrt_bounds(a[0]*b[0])[0], sqrt_bounds(a[1]*b[1])[1],
        )
    root = sqrt_bounds(Q(2*D))
    first, second = arctangent_bounds(5), arctangent_bounds(239)
    pi_lower, pi_upper = 16*first[0] - 4*second[1], 16*first[1] - 4*second[0]
    return 2*pi_lower / (root[1]*a[1]), 2*pi_upper / (root[0]*b[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    prime_mode = parser.add_mutually_exclusive_group()
    prime_mode.add_argument("--local-prime", type=int, help="compute only the height pencil at this split prime")
    prime_mode.add_argument("--restricted-prime", type=int, choices=(13, 29),
                            help="compute the height on the formal-logarithm kernel modulo p squared")
    arguments = parser.parse_args()
    if arguments.local_prime is not None:
        verify_local_heights(arguments.local_prime)
        raise SystemExit
    if arguments.restricted_prime is not None:
        verify_local_heights(arguments.restricted_prime, restricted=True)
        raise SystemExit

    assert all(y*y == x**3 - D**2*x for x, y in POINTS)
    regulator = real_regulator()
    assert 699 < regulator[0] <= regulator[1] < 700
    print("Real regulator lies between", *(float(endpoint) for endpoint in regulator))
    print("Short-coordinate candidates:", no_short_points())
    period = real_period()
    assert Q(2182, 100000) < period[0] <= period[1] < Q(2184, 100000)
    print("Total real period lies between", *(float(endpoint) for endpoint in period))
    quartic = (Q(11596, 768) / (regulator[1] * period[1]),
               Q(11852, 768) / (regulator[0] * period[0]))
    assert Q(98, 100) < quartic[0] and quartic[1] < Q(102, 100)
    print("Rank-four BSD quotient lies between", *(float(endpoint) for endpoint in quartic))
    matrix, determinant, logarithms = cyclotomic_height_matrix()
    print("Cyclotomic height matrix modulo 13:", matrix)
    print("Determinant modulo 13:", determinant)
    print("Divided formal logarithms modulo 13:", logarithms)
    assert determinant == 5
    anti = anticyclotomic_height_matrix()
    print("Anticyclotomic cross-height matrix modulo 13:", anti)
    print("Pencil coefficients modulo 13:", height_pencil(matrix, anti))
