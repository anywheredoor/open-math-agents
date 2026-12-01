"""Exact mixed p-adic height pencils for E_57715 over Q(sqrt(-11543))."""

from fractions import Fraction
from math import prod

import congruent_heights_57715 as rational
import heegner_cross_heights_57715 as cross
from heegner_trace_intersection_57715 import class_number, scaled_companion


DISCRIMINANT = -11543
COMPANION = (Fraction(25, 4), Fraction(75, 8))
CLASS_NUMBER = 100
MULTIPLIER = 20


def determinant(matrix, modulus):
    return sum(
        sign * prod(matrix[i][j] for i, j in enumerate(order))
        for order, sign in rational.signed_permutations(len(matrix))
    ) % modulus


def height_coefficients(prime, root):
    """Return the ordinary height data modulo p squared in the chosen coordinates."""
    modulus = prime**2
    assert (root * root - DISCRIMINANT) % prime == 0
    saved_parameter = rational.D
    saved_field = cross.DISCRIMINANT, cross.FIELD_CONSTANT, cross.CLASS_NUMBER
    try:
        cross.DISCRIMINANT = DISCRIMINANT
        cross.FIELD_CONSTANT = (DISCRIMINANT - 1) // 4
        cross.CLASS_NUMBER = CLASS_NUMBER
        twist_generator = scaled_companion(5, *COMPANION)
        rational_multiples = [rational.multiply(MULTIPLIER, point) for point in rational.POINTS]
        matrix, det, _ = rational.cyclotomic_height_matrix(rational_multiples, prime, MULTIPLIER, 2)

        rational.D = -saved_parameter * DISCRIMINANT
        twist_multiple = rational.multiply(MULTIPLIER, twist_generator)
        residues = cross.Residues(prime, root, 3)
        row = [cross.cross_height(point, twist_multiple, residues, MULTIPLIER)
               for point in rational_multiples]

        rational.D = 5
        companion_multiple = rational.multiply(MULTIPLIER, COMPANION)
        unit_log, _ = rational.local_height(companion_multiple, prime, MULTIPLIER, 2)
        companion_height = -2 * unit_log % modulus
    finally:
        rational.D = saved_parameter
        cross.DISCRIMINANT, cross.FIELD_CONSTANT, cross.CLASS_NUMBER = saved_field

    bordered = [entries + [value] for entries, value in zip(matrix, row, strict=True)] + [row + [0]]
    contraction = -determinant(bordered, modulus) * pow(det, -1, modulus) % modulus
    slope_square = contraction * pow(companion_height, -1, modulus) % modulus
    return matrix, det, row, companion_height, contraction, slope_square


def main():
    assert class_number(DISCRIMINANT) == CLASS_NUMBER
    for prime, root, expected in (
        (13, 1, (57, [39, 57, 63, 106], 129, 85, 19)),
        (29, 12, (49, [233, 38, 772, 235], 23, 322, 14)),
    ):
        matrix, det, row, height, contraction, slope = height_coefficients(prime, root)
        assert (det, row, height, contraction, slope) == expected
        assert pow(slope % prime, (prime - 1) // 2, prime) == prime - 1
        print(f"p={prime} H={matrix}")
        print(f"det H={det}, v={row}, h_-= {height}, v H^-1 v^t={contraction}, lambda={slope} mod p^2")
        print(f"lambda is a nonsquare modulo {prime}.")


if __name__ == "__main__":
    main()
