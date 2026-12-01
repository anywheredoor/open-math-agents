"""Exact Kummer indices over Q(i), the real biquadratic field, and their composite."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


D = 57715
POINTS = ((-56644, 2633946), (-37485, 8496600),
          (-19600, 7599900), (91035, 21241500))
TORSION = ((0, 0), (D, 0))
REAL_RADICANDS = (1, 1649, 70, 115430)


@dataclass(frozen=True)
class Gaussian:
    real: Fraction = Fraction(0)
    imag: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "real", Fraction(self.real))
        object.__setattr__(self, "imag", Fraction(self.imag))

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    def __truediv__(self, other):
        norm = other.real**2 + other.imag**2
        return self * Gaussian(other.real / norm, -other.imag / norm)

    def __str__(self):
        return f"({self.real}, {self.imag})"


ZERO, ONE, TWO, THREE = (Gaussian(n) for n in range(4))
I = Gaussian(0, 1)
ROOTS = (ZERO, Gaussian(-D), Gaussian(D))


def rational_sqrt(value):
    if value < 0:
        return None
    num, den = isqrt(value.numerator), isqrt(value.denominator)
    if num**2 == value.numerator and den**2 == value.denominator:
        return Fraction(num, den)
    return None


def gaussian_sqrt(value):
    a, b = value.real, value.imag
    if b == 0:
        root = rational_sqrt(abs(a))
        if root is None:
            return None
        return Gaussian(root) if a >= 0 else Gaussian(0, root)
    norm_root = rational_sqrt(a**2 + b**2)
    if norm_root is None:
        return None
    real = rational_sqrt((a + norm_root) / 2)
    if not real:
        return None
    root = Gaussian(real, b / (2 * real))
    assert root * root == value
    return root


def point_add(point, other):
    if point is None or other is None:
        return other if point is None else point
    x, y = point
    xx, yy = other
    if x != xx:
        slope = (yy - y) / (xx - x)
    elif y == -yy:
        return None
    else:
        slope = (THREE * x * x - Gaussian(D**2)) / (TWO * y)
    new_x = slope * slope - x - xx
    return new_x, slope * (x - new_x) - y


def half(point):
    x, y = point
    r, s, t = (gaussian_sqrt(x - root) for root in ROOTS)
    assert None not in (r, s, t)
    if r * s * t != -y:
        t = -t
    assert r * s * t == -y
    cross = r * s + r * t + s * t
    result = x + cross, -y - (r + s + t) * cross
    assert point_add(result, result) == point
    return result


def kummer(point):
    if point is None:
        return ONE, ONE
    x, _ = point
    values = []
    for root in ROOTS[:2]:
        others = tuple(other for other in ROOTS if other != root)
        values.append(x - root if x != root else (root - others[0]) * (root - others[1]))
    return tuple(values)


def subset_products(pairs):
    products = [(ONE, ONE)]
    for x, y in pairs:
        products += [(u * x, v * y) for u, v in products]
    return products


def square_in_composite(value):
    return any(gaussian_sqrt(value * Gaussian(d)) is not None for d in REAL_RADICANDS)


def main():
    points = tuple((Gaussian(x), Gaussian(y)) for x, y in POINTS)
    torsion = tuple((Gaussian(x), Gaussian(y)) for x, y in TORSION)
    imaginary = tuple((-x, I * y) for x, y in points)
    rational_pairs = tuple(map(kummer, (*points, *torsion)))
    rational_products = subset_products(rational_pairs)
    real_kernel = [mask for mask, values in enumerate(rational_products)
                   if all(any(rational_sqrt(value.real * d) is not None
                              for d in REAL_RADICANDS) for value in values)]
    assert real_kernel == [0, 20, 45, 57]
    assert all(any(rational_sqrt(value.real * d) is not None for d in (1, 1649))
               for mask in real_kernel for value in rational_products[mask])
    print("Real biquadratic field: kernel masks", real_kernel)

    base = (*points, *imaginary, *torsion)
    base_products = subset_products(tuple(map(kummer, base)))
    base_kernel = [mask for mask, values in enumerate(base_products)
                   if all(gaussian_sqrt(value) is not None for value in values)]
    half_masks = (17, 39, 68, 140)
    expected = {0}
    for mask in half_masks:
        expected |= {v ^ mask for v in expected}
    assert set(base_kernel) == expected
    print("Q(i): kernel generators", half_masks, "index", len(base_kernel))

    halves = []
    for mask in half_masks:
        total = None
        for index, point in enumerate(base):
            if (mask >> index) & 1:
                total = point_add(total, point)
        halves.append(half(total))
    enlarged_products = subset_products(tuple(map(kummer, (*points, *halves, *torsion))))
    composite_kernel = [mask for mask, values in enumerate(enlarged_products)
                        if all(square_in_composite(value) for value in values)]
    assert composite_kernel == [0, 260, 525, 777]
    assert all(any(gaussian_sqrt(value * Gaussian(d)) is not None for d in (1, 1649))
               for mask in composite_kernel for value in enlarged_products[mask])
    print("Composite over Q(i): kernel masks", composite_kernel, "index", len(composite_kernel))
    for half_point in halves:
        print("Half-point Kummer pair:", *(str(value) for value in kummer(half_point)))


if __name__ == "__main__":
    main()
