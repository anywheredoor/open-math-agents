"""Transport the two CM 32-level structures on a conductor-169 orbit."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import cache
from math import comb
from random import Random

from heegner_cm_seed_57715 import (
    CM_COEFFICIENTS, DISCRIMINANT, add, conductor_orbit, imaginary_class_number,
    j_invariant, multiply, on_curve, quotient_image, velu,
)
from heegner_level32_57715 import (
    ELL, Gaussian, ZERO, j_from_coordinates, level32_path_coordinates, square_root_table,
)


ETA = Gaussian(2, 1)
DEGREE = 8
FIELD_ORDER = ELL ** (2 * DEGREE)


def gaussian_power(value, exponent):
    result = Gaussian(1)
    while exponent:
        if exponent % 2:
            result *= value
        value *= value
        exponent //= 2
    return result


@cache
def frobenius_terms(degree, exponent):
    field_order = ELL**2
    root_order_bound = degree * (field_order - 1)
    power = pow(field_order, exponent, root_order_bound)
    terms = []
    for j in range(degree):
        quotient, remainder = divmod(j * power, degree)
        terms.append((remainder, gaussian_power(ETA, quotient % (field_order - 1))))
    assert len({index for index, _ in terms}) == degree
    return tuple(terms)


@dataclass(frozen=True)
class Extension:
    """Coefficients for the binomial extension with u^degree equal to ETA."""

    coefficients: tuple

    @classmethod
    def constant(cls, value, degree=DEGREE):
        return cls((value,) + (ZERO,) * (degree - 1))

    def base(self):
        assert all(coefficient == ZERO for coefficient in self.coefficients[1:])
        return self.coefficients[0]

    def __add__(self, other):
        return Extension(tuple(a + b for a, b in zip(self.coefficients, other.coefficients)))

    def __sub__(self, other):
        return Extension(tuple(a - b for a, b in zip(self.coefficients, other.coefficients)))

    def __mul__(self, other):
        degree = len(self.coefficients)
        assert degree == len(other.coefficients)
        if all(c == ZERO for c in other.coefficients[1:]):
            return Extension(tuple(a * other.coefficients[0] for a in self.coefficients))
        if all(c == ZERO for c in self.coefficients[1:]):
            return Extension(tuple(self.coefficients[0] * b for b in other.coefficients))
        size = 2 * degree - 1
        if degree < 12:
            real, imag = [0] * size, [0] * size
            for j, a in enumerate(self.coefficients):
                for k, b in enumerate(other.coefficients):
                    real[j + k] += a.real * b.real - a.imag * b.imag
                    imag[j + k] += a.real * b.imag + a.imag * b.real
        else:
            # Each coefficient in the packed product is less than 4 * degree * ELL^2.
            width = ((4 * degree * ELL**2).bit_length() + 7) // 8

            def pack(values):
                return int.from_bytes(b"".join(value.to_bytes(width, "little") for value in values),
                                      "little")

            def unpack(number):
                raw = number.to_bytes(width * size, "little")
                return [int.from_bytes(raw[j:j + width], "little")
                        for j in range(0, len(raw), width)]

            a, b = self.coefficients, other.coefficients
            ac = unpack(pack(c.real for c in a) * pack(c.real for c in b))
            bd = unpack(pack(c.imag for c in a) * pack(c.imag for c in b))
            both = unpack(pack(c.real + c.imag for c in a) * pack(c.real + c.imag for c in b))
            real = [x - y for x, y in zip(ac, bd)]
            imag = [z - x - y for x, y, z in zip(ac, bd, both)]
        for j in range(degree, 2 * degree - 1):
            real[j - degree] += ETA.real * real[j] - ETA.imag * imag[j]
            imag[j - degree] += ETA.imag * real[j] + ETA.real * imag[j]
        return Extension(tuple(Gaussian(real[j], imag[j]) for j in range(degree)))

    def __pow__(self, exponent):
        result, factor = integer(1, len(self.coefficients)), self
        while exponent:
            if exponent % 2:
                result *= factor
            factor *= factor
            exponent //= 2
        return result

    def frobenius_pair(self, exponent):
        degree = len(self.coefficients)
        result = [ZERO] * degree
        for a, (index, scale) in zip(self.coefficients, frobenius_terms(degree, exponent)):
            result[index] = a * scale
        return Extension(tuple(result))

    def __truediv__(self, other):
        degree = len(self.coefficients)
        adjugate = other.frobenius_pair(1).conjugate_product(degree - 1)
        norm = (other * adjugate).base()
        return self * adjugate * Extension.constant(Gaussian(1) / norm, degree)

    def conjugate_product(self, length):
        if length == 1:
            return self
        half = self.conjugate_product(length // 2)
        result = half * half.frobenius_pair(length // 2)
        if length % 2:
            result *= self.frobenius_pair(length - 1)
        return result


def integer(n, degree=DEGREE):
    return Extension.constant(Gaussian(n), degree)


U = Extension((ZERO, Gaussian(1)) + (ZERO,) * (DEGREE - 2))


def square_root(value):
    degree = len(value.coefficients)
    one = integer(1, degree)
    if value == integer(0, degree):
        return value
    field_order = ELL ** (2 * degree)
    if value ** ((field_order - 1) // 2) != one:
        return None
    order_exponent = ((field_order - 1) & (1 - field_order)).bit_length() - 1
    odd_part = (field_order - 1) >> order_exponent
    root = value ** ((odd_part + 1) // 2)
    residue = value ** odd_part
    field_generator = Extension((ZERO, Gaussian(1)) + (ZERO,) * (degree - 2))
    correction = field_generator ** odd_part
    while residue != one:
        exponent, squared = 0, residue
        while squared != one:
            exponent += 1
            squared *= squared
        assert exponent < order_exponent
        factor = correction ** (2 ** (order_exponent - exponent - 1))
        correction = factor * factor
        root *= factor
        residue *= correction
        order_exponent = exponent
    assert root * root == value
    return root


def torsion_basis(order=64):
    """Choose points of the given power-of-two order with independent endpoints."""
    rng = Random(57715)
    degree = next(d for d in range(1, order + 1) if pow(-ELL, d, order) == 1)
    a = integer(-1, degree)
    group_exponent = abs((-ELL)**degree - 1)
    assert group_exponent % (2 * order) == order
    endpoints, basis = set(), []
    for _ in range(30):
        x = Extension(tuple(Gaussian(rng.randrange(ELL), rng.randrange(ELL))
                            for _ in range(degree)))
        y = square_root(x * x * x - x)
        if y is None:
            continue
        generator = multiply(a, group_exponent // order, (x, y))
        endpoint = multiply(a, order // 2, generator)
        if endpoint is not None and endpoint not in endpoints:
            assert add(a, endpoint, endpoint) is None
            basis.append(generator)
            endpoints.add(endpoint)
        if len(basis) == 2:
            return basis
    raise ValueError(f"Could not find both order-{order} generators within the sample limit")


def xi_action(point, coefficients):
    """Evaluate ξ on the j=1728 seed curve in the point's field."""
    ci, cpi, cipi = coefficients
    x, y = point
    degree = len(x.coefficients)
    a, i = integer(-1, degree), Extension.constant(Gaussian(0, 1), degree)
    zero = integer(0, degree)
    image_i = (zero - x, i * y)
    frobenius = (x**ELL, y**ELL)
    image_i_frobenius = (zero - frobenius[0], i * frobenius[1])
    result = add(a, multiply(a, ci, image_i), multiply(a, cpi, frobenius))
    return add(a, result, multiply(a, cipi, image_i_frobenius))


def cm_generators(discriminant, coefficients, order=32):
    basis = torsion_basis(2 * order)
    a = integer(-1, len(basis[0][0].coefficients))
    coefficients = tuple(c % (2 * order) for c in coefficients)
    doubled = [(add(a, point, point), add(a, point, xi_action(point, coefficients)))
               for point in basis]
    roots = [r for r in range(order) if (r * r - r + (1 - discriminant) // 4) % order == 0]
    assert len(roots) == 2 and (roots[1] - roots[0]) % 2 == 1
    for root, other in (roots, roots[::-1]):
        for point, omega in doubled:
            generator = add(a, omega, multiply(a, order - other, point))
            if multiply(a, order // 2, generator) is not None:
                assert multiply(a, order, generator) is None
                yield root, generator
                break
        else:
            raise ValueError("The CM projector did not yield a generator")


def x_quotient(a, b, x, line):
    """The x-coordinate in Vélu's isogeny, grouped by pairs of kernel points."""
    counts = Counter(point[0] for point in line if point is not None)
    assert set(counts.values()) == {2}
    result = x
    for cx in counts:
        t = Gaussian(2) * (Gaussian(3) * cx * cx + a)
        u = Gaussian(4) * (cx * cx * cx + a * cx + b)
        inverse = integer(1) / (x - Extension.constant(cx))
        result += (Extension.constant(t) + Extension.constant(u) * inverse) * inverse
    return result


def level32_chain(a, xs):
    """Recover the rational kernel chain from x(P), x(2P), …, x(16P)."""
    root = xs[-1]
    degree = len(root.coefficients)
    initial = root.base()
    two, three, four, six = (integer(n, degree) for n in (2, 3, 4, 6))
    b = three * root * root + Extension.constant(a, degree)
    a = three * root
    xs = [x - root for x in xs[:-1]]
    signed_roots = []
    for _ in range(4):
        images = [x + a + b / x for x in xs]
        forward = images[-1]
        r = (forward - a) / two
        assert r * r == b
        signed_roots.append(r.base())
        a, b = a + six * r, four * r * (a + two * r)
        xs = [x - forward for x in images[:-1]]
    return initial, tuple(signed_roots)


def level32_from_powers(a, xs):
    """Recover the level-32 coordinates from x(P), x(2P), …, x(16P)."""
    _, signed_roots = level32_chain(a, xs)
    return level32_path_coordinates(signed_roots)


def e1_image(x, y):
    """Prime-13 component of the two-isogeny image of the level-32 point."""
    if x == ZERO:
        return None
    four = Gaussian(4)
    image = (x + four / x) / four, y * (Gaussian(1) - four / (x * x)) / Gaussian(8)
    assert on_curve(Gaussian(-1), ZERO, image)
    return multiply(Gaussian(-1), (ELL + 1) // 13, image)


def lifted_line(line):
    return {None if point is None else tuple(Extension.constant(c) for c in point)
            for point in line}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--genus-field", action="store_true",
                        help="use the discriminant -57715*37 and the genus-character route")
    args = parser.parse_args()
    discriminant, coefficients = DISCRIMINANT, CM_COEFFICIENTS
    if args.genus_field:
        discriminant, coefficients = -57715 * 37, (33, 29, 141)
        assert imaginary_class_number(discriminant) == 656
        assert discriminant % 8 == 1 and discriminant % 13 == 4**2 % 13
        assert pow(discriminant % ELL, (ELL - 1) // 2, ELL) == ELL - 1
    ci, cpi, cipi = coefficients
    assert ci**2 + ELL * (cpi**2 + cipi**2) == -discriminant
    assert (ci + cipi) % 2 == 0 and cpi % 2 == 1
    assert gaussian_power(ETA, (ELL**2 - 1) // 2) == Gaussian(-1)
    assert U**8 == Extension.constant(ETA) and U**((FIELD_ORDER - 1) // 2) == integer(-1)
    orbit = conductor_orbit(square_root_table(), discriminant, coefficients)
    a0, b0 = Gaussian(-1), ZERO
    a1, b1 = orbit.first_model
    for eigenvalue, generator in cm_generators(discriminant, coefficients):
        xs = [multiply(integer(-1), 2**j, generator)[0] for j in range(5)]
        base_coordinates = level32_from_powers(a0, xs)
        assert j_from_coordinates(base_coordinates[0]) == Gaussian(1728)
        first_xs = [x_quotient(a0, b0, x, orbit.first_line) for x in xs]
        first_image = quotient_image(integer(-1), generator, lifted_line(orbit.first_line))
        assert first_image[0] == first_xs[0]
        first_coordinates = level32_from_powers(a1, first_xs)
        assert j_from_coordinates(first_coordinates[0]) == j_invariant(a1, b1)
        rows, weighted = [], None
        for exponent, line in enumerate(orbit.second_lines):
            a2, b2 = velu(a1, b1, line)
            second_xs = [x_quotient(a1, b1, x, line) for x in first_xs]
            second_image = quotient_image(Extension.constant(a1), first_image, lifted_line(line))
            assert second_image[0] == second_xs[0]
            x, y = level32_from_powers(a2, second_xs)
            assert on_curve(Gaussian(4), ZERO, (x, y))
            assert j_from_coordinates(x) == j_invariant(a2, b2)
            rows.append(((x.real, x.imag), (y.real, y.imag)))
            component = multiply(a0, comb(exponent, 3) % 13, e1_image(x, y))
            weighted = add(a0, weighted, component)
        assert len(set(rows)) == len(rows)
        assert multiply(a0, 13, weighted) is None
        print(f"CM eigenvalue {eigenvalue} modulo 32, level-32 coordinates by orbit label:")
        print(rows)
        print(f"cubic sum of the level-32 images on this orbit, before any class-group trace: "
              f"{weighted}")


if __name__ == "__main__":
    main()
