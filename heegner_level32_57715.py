"""An exact level-32 coordinate check at the first candidate residue prime."""

from collections import Counter
from dataclasses import dataclass


ELL = 103


@dataclass(frozen=True)
class Gaussian:
    real: int
    imag: int = 0

    def __post_init__(self):
        object.__setattr__(self, "real", self.real % ELL)
        object.__setattr__(self, "imag", self.imag % ELL)

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Gaussian(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    def __truediv__(self, other):
        norm_inverse = pow((other.real**2 + other.imag**2) % ELL, -1, ELL)
        return self * Gaussian(other.real * norm_inverse, -other.imag * norm_inverse)

    def conjugate(self):
        return Gaussian(self.real, -self.imag)


ZERO = Gaussian(0)
TWO = Gaussian(2)
FOUR = Gaussian(4)
SIX = Gaussian(6)


def level32_path_coordinates(roots):
    """Return the modular point from the four chosen signed square roots."""
    u, v, w = (later / (TWO * earlier) for earlier, later in zip(roots, roots[1:]))
    x = (u + TWO) / v
    y = x * (v + TWO) / w
    return x, y


def kernel_paths(a, b, square_roots, roots=()):
    """Enumerate the cyclic 32-isogenies beginning with kernel (0, 0)."""
    if len(roots) == 4:
        yield level32_path_coordinates(roots)
        return
    for root in square_roots[b]:
        next_a = a + SIX * root
        next_b = FOUR * root * (a + TWO * root)
        yield from kernel_paths(next_a, next_b, square_roots, (*roots, root))


def j_from_coordinates(x):
    x_squared = x * x
    t = x_squared * x_squared / FOUR - TWO
    t_squared = t * t
    numerator = t_squared - Gaussian(3)
    return Gaussian(256) * numerator * numerator * numerator / (t_squared - FOUR)


def square_root_table():
    points_by_square = {}
    for real in range(ELL):
        for imag in range(ELL):
            value = Gaussian(real, imag)
            points_by_square.setdefault(value * value, []).append(value)
    return points_by_square


def gaussian_square_roots(value):
    """Solve (a+bi)^2=value over F_ELL² without a table of the field."""
    if value == ZERO:
        return (ZERO,)
    exponent = (ELL + 1) // 4
    a, b = value.real, value.imag
    if b == 0:
        root = pow(a, exponent, ELL)
        if root * root % ELL == a:
            return Gaussian(root), Gaussian(-root)
        return Gaussian(0, root), Gaussian(0, -root)
    norm = (a * a + b * b) % ELL
    norm_root = pow(norm, exponent, ELL)
    if norm_root * norm_root % ELL != norm:
        return ()
    inverse_two = (ELL + 1) // 2
    for sign in (1, -1):
        a_squared = (a + sign * norm_root) * inverse_two % ELL
        real = pow(a_squared, exponent, ELL)
        if real and real * real % ELL == a_squared:
            root = Gaussian(real, b * pow(2 * real, -1, ELL))
            assert root * root == value
            return root, ZERO - root
    return ()


def main():
    points_by_square = square_root_table()

    # Start on y² = x³ - x and shift each of its three 2-torsion points to (0, 0).
    coordinates = Counter()
    for root in (-1, 0, 1):
        a = Gaussian(3 * root)
        b = Gaussian(3 * root**2 - 1)
        coordinates.update(kernel_paths(a, b, points_by_square))
    assert sum(coordinates.values()) == 48
    assert len(coordinates) == 24 and set(coordinates.values()) == {2}
    for x, y in coordinates:
        assert y * y == x * (x * x + FOUR)
        assert j_from_coordinates(x) == Gaussian(1728)

    # Independently enumerate this j-fiber on the genus-one model.
    fiber = set()
    for real in range(ELL):
        for imag in range(ELL):
            x = Gaussian(real, imag)
            x_squared = x * x
            if x == ZERO or x_squared * x_squared == Gaussian(16):
                continue
            if j_from_coordinates(x) == Gaussian(1728):
                fiber.update((x, y) for y in points_by_square.get(x * (x_squared + FOUR), ()))
    assert fiber == set(coordinates)
    print(f"F_{ELL}²: all 48 cyclic subgroups give the 24 distinct points in the j=1728 fiber.")


if __name__ == "__main__":
    main()
