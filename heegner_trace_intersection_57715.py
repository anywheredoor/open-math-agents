"""Replay four independent anticyclotomic cross-heights for E_57715."""

from fractions import Fraction
from math import gcd, isqrt, prod

import congruent_heights_57715 as rational
import heegner_cross_heights_57715 as cross


def class_number(discriminant):
    count = 0
    for a in range(1, isqrt(-discriminant // 3) + 1):
        for b in range(-a + 1, a + 1):
            quotient, remainder = divmod(b * b - discriminant, 4 * a)
            if remainder == 0 and (a < quotient or a == quotient and b >= 0):
                count += gcd(a, b, quotient) == 1
    return count


def cross_row(discriminant, companion, root, expected_class_number):
    assert class_number(discriminant) == expected_class_number
    assert (root * root - discriminant) % 13 == 0
    old_cross = cross.DISCRIMINANT, cross.FIELD_CONSTANT, cross.CLASS_NUMBER
    old_parameter = rational.D
    try:
        cross.DISCRIMINANT = discriminant
        cross.FIELD_CONSTANT = (discriminant - 1) // 4
        cross.CLASS_NUMBER = expected_class_number
        multiplier = 20
        points = [rational.multiply(multiplier, point) for point in rational.POINTS]
        rational.D = -old_parameter * discriminant
        x, y = companion
        assert y * y == x * (x * x - rational.D**2)
        twist = rational.multiply(multiplier, companion)
        opposite = twist[0], -twist[1]
        residues = cross.Residues(13, root, 3)
        row = [cross.cross_height(point, twist, residues, multiplier) for point in points]
        for point, value in zip(points, row):
            assert (value + cross.cross_height(point, opposite, residues, multiplier)) % 169 == 0
        return row
    finally:
        cross.DISCRIMINANT, cross.FIELD_CONSTANT, cross.CLASS_NUMBER = old_cross
        rational.D = old_parameter


def scaled_companion(parameter, x, y):
    scale = rational.D // gcd(rational.D, parameter)
    return x * scale**2, y * scale**3


def main():
    point37 = Fraction(-1764, 21025), Fraction(-32672766, 3048625)
    cases = (
        (-2135455, scaled_companion(37, *point37), 4, 656),
        (-11543, scaled_companion(5, Fraction(25, 4), Fraction(75, 8)), 1, 100),
        (-24735, scaled_companion(21, Fraction(28), Fraction(98)), 2, 96),
        (cross.DISCRIMINANT, cross.COMPANION, 3, 3560),
    )
    rows = []
    for discriminant, point, root, count in cases:
        row = cross_row(discriminant, point, root, count)
        print(f"{discriminant}: {row}", flush=True)
        rows.append(row)
    determinant = sum(
        sign * prod(rows[i][j] for i, j in enumerate(order))
        for order, sign in rational.signed_permutations(4)
    )
    assert determinant % 169 == 58 and determinant % 13 == 6
    print("determinant = 58 mod 169 = 6 mod 13", flush=True)

    old_parameter = rational.D
    try:
        rational.D = 37
        unit_log, formal_log = rational.local_height(rational.multiply(20, point37), 13, 20, 2)
        height = -2 * unit_log % 169
        assert height == 18 and formal_log == 51
        print(f"Companion 37 cyclotomic height and divided logarithm mod 169: {height}, {formal_log}")
    finally:
        rational.D = old_parameter


if __name__ == "__main__":
    main()
