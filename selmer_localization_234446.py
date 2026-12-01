"""Replay the four 13-primary reduction maps for 234446.a1."""

from itertools import permutations
from math import isqrt, prod

from mellin_signs_234446 import prime_coefficient
from rank4_local_certificate import DISCRIMINANT, multiple


SELMER_PRIME = 13
AUXILIARY_PRIMES = (443, 677, 859, 2237)
POINTS = ((4, 3), (5, -2), (6, -1), (8, 7))


def localization_row(ell):
    if DISCRIMINANT % ell == 0 or any(ell % d == 0 for d in range(2, isqrt(ell) + 1)):
        raise ArithmeticError(f"{ell} must be a good-reduction prime")
    order = ell + 1 - prime_coefficient(ell)
    cofactor, remainder = divmod(order, SELMER_PRIME)
    if remainder or cofactor % SELMER_PRIME == 0:
        raise ArithmeticError(f"#E(F_{ell}) must have 13-adic valuation one")
    # The group law in the reused helper uses X=4x and Y=8y+4x.
    images = tuple(
        multiple(ell, cofactor, (4 * x % ell, (8 * y + 4 * x) % ell))
        for x, y in POINTS
    )
    generator = next((point for point in images if point is not None), None)
    if generator is None:
        raise ArithmeticError(f"all four projections at {ell} are zero")
    residues = {multiple(ell, i, generator): i for i in range(SELMER_PRIME)}
    if len(residues) != SELMER_PRIME or multiple(ell, SELMER_PRIME, generator) is not None:
        raise ArithmeticError(f"the proposed generator at {ell} has unexpected order")
    return order, tuple(residues[point] for point in images)


def determinant(rows):
    n = len(rows)
    result = 0
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = prod(rows[i][perm[i]] for i in range(n))
        result += (-1) ** inversions * term
    return result


def main():
    for x, y in POINTS:
        if y**2 + x * y != x**3 - x**2 - 79 * x + 289:
            raise ArithmeticError(f"{(x, y)} is off the curve")
    rows = []
    for ell in AUXILIARY_PRIMES:
        order, row = localization_row(ell)
        rows.append(row)
        print(f"ell={ell}: #E(F_ell)={order}, 13-primary row={row}")
    residue = determinant(rows) % SELMER_PRIME
    if residue == 0:
        raise ArithmeticError("the combined localization is singular modulo 13")
    print(f"Determinant modulo 13: {residue}")


if __name__ == "__main__":
    main()
