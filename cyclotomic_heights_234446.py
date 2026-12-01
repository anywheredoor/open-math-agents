"""Compute local height matrices and bound a real regulator for 234446.a1."""

from fractions import Fraction
from itertools import permutations
from math import gcd, isqrt, prod

from mellin_signs_234446 import prime_coefficient
from selmer_localization_234446 import POINTS


def add(left, right):
    """Add rational points in the original minimal Weierstrass model."""
    if left is None or right is None:
        return right if left is None else left
    x, y = left
    u, v = right
    if x == u:
        if y + v + x == 0:
            return None
        slope = (3 * x * x - 2 * x - 79 - y) / (2 * y + x)
    else:
        slope = (v - y) / (u - x)
    new_x = slope * slope + slope + 1 - x - u
    return new_x, -(slope + 1) * new_x + slope * x - y


def multiply(n, point):
    result = None
    while n:
        if n & 1:
            result = add(result, point)
        n >>= 1
        if n:
            point = add(point, point)
    return result


def reduction(value, modulus):
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def height_and_log(point, p, multiplier):
    x, y = multiply(multiplier, point)
    if y * y + x * y != x**3 - x * x - 79 * x + 289:
        raise ArithmeticError("multiplication produced a point off the curve")
    d = isqrt(x.denominator)
    a, b = x * d**2, y * d**3
    if not (a.denominator == b.denominator == 1 and gcd(a.numerator * b.numerator, d) == 1):
        raise ArithmeticError("unexpected denominators for a minimal-model point")
    if d % p:
        raise ArithmeticError("the multiple did not enter the formal group")

    # The integral sigma series has sigma(t)/t = 1 + t/2 + O(t²).
    t = -x / y
    modulus = p**2
    sigma_over_d = reduction(-a / b * (1 + t / 2), modulus)
    fermat_quotient = (pow(sigma_over_d, p - 1, modulus) - 1) // p
    height = fermat_quotient * pow((p - 1) * multiplier**2, -1, p) % p
    logarithm = reduction(t / (p * multiplier), p)
    return height, logarithm


def determinant(matrix):
    rank = len(matrix)
    return sum(
        (-1) ** sum(i > j for k, i in enumerate(permutation) for j in permutation[k + 1:])
        * prod(matrix[i][j] for i, j in enumerate(permutation))
        for permutation in permutations(range(rank))
    )


def canonical_height_log_two(point):
    """Enclose half the canonical x-height in units of log(2)."""
    a, b = point[0].as_integer_ratio()
    iterations = 7
    for _ in range(iterations):
        numerator = a**4 + 158 * a**2 * b**2 - 2312 * a * b**3 + 7108 * b**4
        denominator = b * (4 * a**3 - 3 * a**2 * b - 316 * a * b**2 + 1156 * b**3)
        common = gcd(numerator, denominator)
        a, b = numerator // common, denominator // common
    bits = max(abs(a), abs(b)).bit_length()
    # A duplication error less than 100 gives a telescoping bound of 100/3.
    # Dividing by log(2) makes this less than 67, before the canonical scaling.
    size = 2 * 4**iterations
    return Fraction(bits - 1 - 67, size), Fraction(bits + 67, size)


def real_regulator_lower():
    points = tuple(tuple(map(Fraction, point)) for point in POINTS)
    diagonals = tuple(map(canonical_height_log_two, points))
    matrix = [[diagonals[i] if i == j else None for j in range(4)] for i in range(4)]
    for i, point in enumerate(points):
        lo_i, hi_i = diagonals[i]
        for j, other in enumerate(points[:i]):
            lo_j, hi_j = diagonals[j]
            lo_sum, hi_sum = canonical_height_log_two(add(point, other))
            matrix[i][j] = matrix[j][i] = ((lo_sum - hi_i - hi_j) / 2, (hi_sum - lo_i - lo_j) / 2)

    lower = Fraction(0)
    for permutation in permutations(range(4)):
        inversions = sum(i > j for k, i in enumerate(permutation) for j in permutation[k + 1:])
        lo = hi = Fraction((-1) ** inversions)
        for i, j in enumerate(permutation):
            left, right = matrix[i][j]
            endpoints = (lo * left, lo * right, hi * left, hi * right)
            lo, hi = min(endpoints), max(endpoints)
        lower += lo
    return lower / 16  # Use log(2) > 1/2 for each of the four factors.


def cyclotomic_height_data(p):
    points = tuple(tuple(map(Fraction, point)) for point in POINTS)
    order = p + 1 - prime_coefficient(p)
    if order % 2 or order % p == 0:
        raise ArithmeticError("the reduction order must clear the bad components and be a unit")
    heights, logarithms = zip(*(height_and_log(point, p, order) for point in points))

    # Use the cyclotomic generator 1+p and the Stein–Wuthrich height convention.
    # On dividing that convention by log(1+p), the comparison factor is -2 mod p.
    matrix = [[0 for _ in points] for _ in points]
    for i, point in enumerate(points):
        matrix[i][i] = -2 * heights[i] % p
        for j, other in enumerate(points[:i]):
            sum_height, _ = height_and_log(add(point, other), p, order)
            matrix[i][j] = matrix[j][i] = (heights[i] + heights[j] - sum_height) % p

    det = determinant(matrix) % p
    if det == 0:
        raise ArithmeticError("the computed height determinant is zero modulo p")

    # Cramer's rule computes the height dual of the divided formal logarithm.
    dual = tuple(
        determinant([[logarithms[i] if k == j else entry for k, entry in enumerate(row)]
                     for i, row in enumerate(matrix)]) * pow(det, -1, p) % p
        for j in range(len(points))
    )
    if not any(dual):
        raise ArithmeticError("the divided logarithm must be nonzero modulo p")
    return matrix, det, logarithms, dual


if __name__ == "__main__":
    for prime in (11, 13):
        height_matrix, discriminant, formal_logarithm, height_dual = cyclotomic_height_data(prime)
        print(f"p = {prime}")
        print(f"height matrix = {height_matrix}")
        print(f"determinant = {discriminant}")
        print(f"divided logarithm = {formal_logarithm}")
        print(f"height dual = {height_dual}")
    if real_regulator_lower() <= Fraction(1, 100):
        raise ArithmeticError("the real regulator lower bound was not certified")
    print("Real regulator of the subgroup generated by the four points > 1/100.")
