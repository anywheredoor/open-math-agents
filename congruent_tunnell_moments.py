"""Exact tests of polynomial derivatives of Tunnell's signed counts."""

from math import gcd

from congruent_57715_counts import D, nonnegative_representations


# The Left to Solve list supplies test indices. The replay verifies the signed
# counts independently and uses no assumed complex analytic order at these indices.
TEST_INDICES = (
    29274, 46274, 46754, 57715, 328321, 330881, 377122, 526921, 540474,
    601154, 609770, 648091, 752115, 780626, 782690, 804601, 903154, 918769,
)
EXPONENTS = tuple(
    (x_power, degree - x_power)
    for degree in range(1, 5)
    for x_power in range(degree, -1, -1)
)


def signed_shell(
    d: int,
) -> tuple[int, list[tuple[int, int, int]]]:
    """Return the radius and triples (X, Z, signed orbit size)."""
    radius, x_coefficient = (d, 2) if d % 2 else (d // 2, 4)
    shell = [
        (x_coefficient * x * x, 8 * z * z, (-1)**z * multiplicity)
        for x, _, z, multiplicity in nonnegative_representations(radius, x_coefficient, 8)
    ]
    return radius, shell


def determinant_mod(rows: list[list[int]], prime: int) -> int:
    matrix = [[entry % prime for entry in row] for row in rows]
    determinant = 1
    for column in range(len(matrix)):
        pivot_row = next(
            (row for row in range(column, len(matrix)) if matrix[row][column]), None
        )
        if pivot_row is None:
            return 0
        if pivot_row != column:
            matrix[column], matrix[pivot_row] = matrix[pivot_row], matrix[column]
            determinant = -determinant
        pivot = matrix[column][column]
        determinant = determinant * pivot % prime
        inverse = pow(pivot, -1, prime)
        for row in range(column + 1, len(matrix)):
            multiple = matrix[row][column] * inverse % prime
            matrix[row][column:] = [
                (entry - multiple * above) % prime
                for entry, above in zip(matrix[row][column:], matrix[column][column:])
            ]
    return determinant


def report() -> None:
    radii = {}
    moments = {}
    for d in TEST_INDICES + (41,):
        radius, shell = signed_shell(d)
        assert sum(weight for _, _, weight in shell) == 0
        radii[d] = radius
        moments[d] = {
            (a, b): sum(weight * x**a * z**b for x, z, weight in shell)
            for a, b in EXPONENTS
        }

    for d in (41, D, 648091):
        moment = moments[d]
        x_linear, z_linear = moment[1, 0], moment[0, 1]
        divisor = gcd(x_linear, z_linear)
        a, b = z_linear // divisor, -x_linear // divisor
        tangent_second = (
            a * a * moment[2, 0] + 2 * a * b * moment[1, 1] + b * b * moment[0, 2]
        )
        assert tangent_second != 0
        print(
            f"d={d}: moments {tuple(moment[power] for power in EXPONENTS[:5])}, "
            f"tangent {(a, b)}, second moment {tangent_second}"
        )

    expected = {
        101: (97, 81, 93, 44, 10),
        1009: (90, 207, 277, 859, 621),
    }
    odd = tuple(d for d in TEST_INDICES if d % 2)
    even = tuple(d for d in TEST_INDICES if d % 2 == 0)
    for prime, residues in expected.items():
        normalized = [
            [moments[d][a, b] * pow(radii[d], -a-b, prime) for a, b in EXPONENTS]
            for d in TEST_INDICES[:14]
        ]
        radius_dependent = [
            [
                moments[d][a, b] * radii[d]**k
                for a, b in EXPONENTS if a + b <= 3
                for k in range(4 - a - b)
            ]
            for d in TEST_INDICES[:16]
        ]
        all_linear = [
            [
                [moments[d][a, b] * d**k for k in range(degree + 1) for a, b in EXPONENTS[:2]]
                for d in indices
            ]
            for indices, degree in ((TEST_INDICES, 8), (odd, 3), (even, 4))
        ]
        determinants = tuple(
            determinant_mod(matrix, prime)
            for matrix in [normalized, radius_dependent] + all_linear
        )
        assert determinants == residues
        print(f"Modulo {prime}: determinants {determinants}")

    harmonic = {}
    for n in (1, 9, 11, 99):
        radius, shell = signed_shell(n)
        harmonic[n] = (
            sum(weight * (2*x + z - radius) for x, z, weight in shell),
            sum(weight * (x + 2*z - radius) for x, z, weight in shell),
        )
    assert harmonic == {1: (-2, -2), 9: (14, -50), 11: (-36, -92), 99: (4, -1540)}
    print(f"Quadratic harmonic coefficients (X - Y, Z - Y): {harmonic}")


if __name__ == "__main__":
    report()
