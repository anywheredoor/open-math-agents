"""Certify independence of four rational points on 234446.a1 by good reductions.

The original integral model is y² + xy = x³ - x² - 79x + 289. At odd
primes the substitution X = 4x and Y = 8y + 4x is invertible, giving
Y² = X³ - 3X² - 1264X + 18496. Only 2 and 117223 divide the original
model's discriminant.

For an odd-order cofactor m with #E(F_p) = 2m, [m] maps E(F_p) to its
unique group of order two. Combining four such characters separates all
nonzero binary sums of the points. The good reduction at 3 has odd order,
so rational 2-torsion is trivial by injectivity on prime-to-3 torsion.
Any integral relation can then be divided by 2 indefinitely.
"""

from itertools import product
from math import isqrt


POINTS = ((-9, 19), (-8, 23), (-7, 25), (4, -7))
DISCRIMINANT = 468892
CHARACTER_PRIMES = (5, 11, 23, 73)


def add(p, left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % p == 0:
            return None
        slope = (3 * x**2 - 6 * x - 1264) * pow(2 * y, -1, p)
    else:
        slope = (v - y) * pow(u - x, -1, p)
    result_x = (slope**2 + 3 - x - u) % p
    return result_x, (slope * (x - result_x) - y) % p


def multiple(p, scalar, point):
    result = None
    while scalar:
        if scalar % 2:
            result = add(p, result, point)
        point = add(p, point, point)
        scalar //= 2
    return result


def good_reduction_points(p):
    if p < 3 or p % 2 == 0 or DISCRIMINANT % p == 0:
        raise ArithmeticError(f"{p} is outside the odd good-reduction primes")
    if any(p % divisor == 0 for divisor in range(3, isqrt(p) + 1, 2)):
        raise ArithmeticError(f"{p} is composite")
    points = {
        (x, y) for x, y in product(range(p), repeat=2)
        if (y**2 - x**3 + 3 * x**2 + 1264 * x - 18496) % p == 0
    }
    return points | {None}


def character_row(p):
    group = good_reduction_points(p)
    if len(group) % 4 != 2:
        raise ArithmeticError(f"#E(F_{p}) must be twice an odd number")
    torsion = {point for point in group if add(p, point, point) is None}
    if len(torsion) != 2:
        raise ArithmeticError(f"unexpected group of points killed by doubling at {p}")
    projections = []
    for x, y in POINTS:
        point = (4 * x % p, (8 * y + 4 * x) % p)
        if point not in group:
            raise ArithmeticError(f"the reduction of {(x, y)} is off the curve at {p}")
        image = multiple(p, len(group) // 2, point)
        if image not in torsion:
            raise ArithmeticError(f"projection failed at {p}")
        projections.append(int(image is not None))
    return len(group), tuple(projections)


def main():
    for x, y in POINTS:
        if y**2 + x * y != x**3 - x**2 - 79 * x + 289:
            raise ArithmeticError(f"{(x, y)} is off the rational curve")
    orders = {p: len(good_reduction_points(p)) for p in (3, 5)}
    if orders != {3: 7, 5: 10}:
        raise ArithmeticError("unexpected reduction orders for the rational torsion check")
    print(f"Good-reduction orders for the torsion check: {orders}")

    rows = []
    for p in CHARACTER_PRIMES:
        order, row = character_row(p)
        rows.append(row)
        print(f"p={p:2}  #E(F_p)={order:2}  character={row}")
    coefficient_vectors = product((0, 1), repeat=len(POINTS))
    for coefficients in coefficient_vectors:
        if any(coefficients) and not any(
            sum(a * b for a, b in zip(row, coefficients)) % 2 for row in rows
        ):
            raise ArithmeticError(f"the characters missed binary coefficients {coefficients}")
    print("All fifteen nonzero binary combinations are detected.")


if __name__ == "__main__":
    main()
