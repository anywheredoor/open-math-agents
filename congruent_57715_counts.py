"""Exact Tunnell representation counts for the rank-four test curve at 57715."""

from collections.abc import Iterator
from math import isqrt


D = 57715


def nonnegative_representations(
    target: int, x_coefficient: int, z_coefficient: int
) -> Iterator[tuple[int, int, int, int]]:
    """Yield nonnegative representations and the size of their sign orbits."""
    for z in range(isqrt(target // z_coefficient) + 1):
        after_z = target - z_coefficient * z * z
        z_signs = 1 if z == 0 else 2
        for x in range(isqrt(after_z // x_coefficient) + 1):
            after_x = after_z - x_coefficient * x * x
            y = isqrt(after_x)
            if y * y == after_x:
                x_signs = 1 if x == 0 else 2
                y_signs = 1 if y == 0 else 2
                yield x, y, z, x_signs * y_signs * z_signs


def count_representations(z_coefficient: int, *, target: int = D) -> int:
    """Count integer solutions to 2*x*x + y*y + z_coefficient*z*z = target."""
    return sum(
        multiplicity for _, _, _, multiplicity in
        nonnegative_representations(target, 2, z_coefficient)
    )


if __name__ == "__main__":
    count_a = count_representations(32)
    count_b = count_representations(8)
    assert (count_a, count_b) == (192, 384)
    print(f"A = {count_a}, B = {count_b}, 2A - B = {2 * count_a - count_b}")
