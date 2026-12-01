"""Compute the first cubic trace over the ramified-ideal subgroup at 103."""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import comb
from random import Random

import heegner_cross_heights_57715 as ideals
from heegner_cm_seed_57715 import add, conductor_orbit, j_invariant, multiply, on_curve, velu
from heegner_level32_57715 import ELL, Gaussian, ZERO, square_root_table
from heegner_transport_57715 import (
    ETA, Extension, cm_generators, e1_image, gaussian_power, integer, level32_from_powers,
    square_root, xi_action,
)


D = -57715 * 37
XI = (33, 29, 141)
RAMIFIED_PRIMES = (5, 7, 17, 37)
SPLIT_DATA = ((79, 3, 51), (137, 17, 85), (313, 26, 301))
BASE_CURVE = Gaussian(-1), ZERO
ONE = Gaussian(1)


def split_generators(prime, degree, b):
    """The two split CM generators labelled by the odd ideal root b or -b."""
    assert (b*b - D) % (4 * prime) == 0 and D % prime != 0
    a = integer(-1, degree)
    exponent = abs((-ELL)**degree - 1)
    assert exponent % prime == 0
    cofactor = exponent
    while cofactor % prime == 0:
        cofactor //= prime
    coefficients = tuple(c % prime for c in XI)
    rng = Random(prime)
    for _ in range(20):
        x = Extension(tuple(Gaussian(rng.randrange(ELL), rng.randrange(ELL))
                            for _ in range(degree)))
        y = square_root(x * x * x - x)
        if y is None:
            continue
        point = multiply(a, cofactor, (x, y))
        if point is None:
            continue
        while (multiple := multiply(a, prime, point)) is not None:
            point = multiple
        image = xi_action(point, coefficients)
        generators = {root: add(a, image, multiply(a, -root % prime, point))
                      for root in (b, (-b) % (2 * prime))}
        if all(generator is not None for generator in generators.values()):
            for root, generator in generators.items():
                assert multiply(a, prime, generator) is None
                assert xi_action(generator, coefficients) == multiply(a, -root % prime, generator)
            return generators
    raise ValueError(f"Could not find both split {prime}-kernels")


def ramified_generators():
    """Generate the four unique ramified CM kernels on the seed."""
    rng = Random(10191)
    result = {}
    for prime in RAMIFIED_PRIMES:
        assert D % prime == 0
        degree = next(d for d in range(2, 2 * prime) if pow(-ELL, d, prime) == 1)
        assert (ELL**2 - 1) % degree == 0
        a = integer(-1, degree)
        cofactor = abs((-ELL)**degree - 1)
        while cofactor % prime == 0:
            cofactor //= prime
        for _ in range(20):
            x = Extension(tuple(Gaussian(rng.randrange(ELL), rng.randrange(ELL))
                                for _ in range(degree)))
            y = square_root(x * x * x - x)
            if y is None:
                continue
            torsion = multiply(a, cofactor, (x, y))
            if torsion is None:
                continue
            while (multiple := multiply(a, prime, torsion)) is not None:
                torsion = multiple
            generator = xi_action(torsion, tuple(c % prime for c in XI))
            if generator is None:
                continue
            assert multiply(a, prime, generator) is None
            assert xi_action(generator, tuple(c % prime for c in XI)) is None
            result[prime] = generator
            break
        else:
            raise ValueError(f"Could not find a generator for the ramified {prime}-kernel")
    return result


def kernel_poly(a, generator, prime):
    """Return the monic polynomial of the x-coordinates of the nonzero kernel."""
    x = generator[0]
    if isinstance(x, Extension):
        degree = len(x.coefficients)
        lift = lambda c: Extension.constant(c, degree)
    else:
        lift = lambda c: c
    coefficients = [lift(ONE)]
    ca = lift(a)
    point = generator
    for _ in range((prime - 1) // 2):
        c = point[0]
        next_coefficients = [lift(ZERO)] * (len(coefficients) + 1)
        for j, val in enumerate(coefficients):
            next_coefficients[j] -= c * val
            next_coefficients[j + 1] += val
        coefficients = next_coefficients
        point = add(ca, point, generator)
    if isinstance(x, Extension):
        return tuple(c.base() for c in coefficients)
    return tuple(coefficients)


@dataclass(frozen=True)
class Isogeny:
    a: Gaussian
    b: Gaussian
    kernel: tuple

    def kernel_sums(self):
        leading = list(reversed(self.kernel)) + [ZERO] * 3
        e1, e2, e3 = ZERO - leading[1], leading[2], ZERO - leading[3]
        s2 = e1 * e1 - Gaussian(2) * e2
        s3 = e1 * s2 - e2 * e1 + Gaussian(3) * e3
        return e1, s2, s3

    def target(self):
        size = Gaussian(len(self.kernel) - 1)
        s1, s2, s3 = self.kernel_sums()
        t = Gaussian(2) * (Gaussian(3) * s2 + size * self.a)
        w = Gaussian(2) * (Gaussian(5) * s3 + Gaussian(3) * self.a * s1 +
                           Gaussian(2) * size * self.b)
        return self.a - Gaussian(5) * t, self.b - Gaussian(7) * w

    def evaluate(self, x, y=None):
        """Use a normalized isogeny over any field containing the kernel coefficients."""
        if isinstance(x, Extension):
            degree = len(x.coefficients)
            convert = lambda c: Extension.constant(c, degree)
        else:
            convert = lambda c: c
        one, two = convert(ONE), convert(Gaussian(2))
        m = convert(Gaussian(len(self.kernel) - 1))
        s1 = convert(self.kernel_sums()[0])
        f = (x * x + convert(self.a)) * x + convert(self.b)
        derivative = convert(Gaussian(3)) * x * x + convert(self.a)
        h = hp = hpp = hppp = convert(ZERO)
        for coefficient in reversed(self.kernel):
            if y is not None:
                hppp = hppp * x + convert(Gaussian(3)) * hpp
            hpp = hpp * x + two * hp
            hp = hp * x + h
            h = h * x + convert(coefficient)
        inverse = one / h
        s = hp * inverse
        t = s * s - hpp * inverse
        out_x = x + convert(Gaussian(4)) * f * t - two * derivative * s + two * (m * x - s1)
        if y is None:
            return out_x
        twice_cube_sum = hppp * inverse - convert(Gaussian(3)) * s * hpp * inverse + two * s * s * s
        out_y = y * (one + two * m + convert(Gaussian(6)) * derivative * t -
                     convert(Gaussian(12)) * x * s - convert(Gaussian(4)) * f * twice_cube_sum)
        return out_x, out_y


def ramified_classes():
    """Check that the selected ideals are independent classes of order two."""
    old_discriminant, old_constant = ideals.DISCRIMINANT, ideals.FIELD_CONSTANT
    ideals.DISCRIMINANT, ideals.FIELD_CONSTANT = D, (D - 1) // 4
    try:
        reducer = ideals.Residues(13, 4, 2)
        classes = {(): (1, 1)}
        for prime in RAMIFIED_PRIMES:
            ideal = (prime, prime)
            assert reducer.reduce(ideals.multiply_ideals(ideal, ideal))[0] == (1, 1)
            classes.update({(*qs, prime): reducer.reduce(ideals.multiply_ideals(c, ideal))[0]
                            for qs, c in classes.items()})
        assert len(set(classes.values())) == 16
    finally:
        ideals.DISCRIMINANT, ideals.FIELD_CONSTANT = old_discriminant, old_constant
    return classes


def ramified_sign(primes):
    sign = 1
    for prime in primes:
        numerator = 37 if prime != 37 else -57715
        residue = pow(numerator % prime, (prime - 1) // 2, prime)
        assert residue in (1, prime - 1)
        if residue != 1:
            sign = -sign
    return sign


def second_level_generators(root_mod_13=4):
    """Enumerate one tame representative for each of the twelve first kernels."""
    degree, modulus = 13, 169
    a = integer(-1, degree)
    exponent = ELL**degree + 1
    assert exponent % modulus == 0 and exponent % (13 * modulus) != 0
    assert gaussian_power(ETA, (ELL**2 - 1) // 13) != ONE
    rng = Random(2135455)
    for _ in range(20):
        x = Extension(tuple(Gaussian(rng.randrange(ELL), rng.randrange(ELL))
                            for _ in range(degree)))
        y = square_root(x * x * x - x)
        if y is None:
            continue
        point = multiply(a, exponent // modulus, (x, y))
        lower = multiply(a, 13, point)
        if lower is None:
            continue
        lower_line = {multiply(a, j, lower) for j in range(13)}
        if xi_action(lower, tuple(c % 13 for c in XI)) not in lower_line:
            break
    else:
        raise ValueError("Could not find a non-horizontal conductor-169 kernel")

    root = next(r for r in range(root_mod_13, modulus, 13) if (r*r - D) % modulus == 0)
    zeta = pow(2, 13, modulus)
    assert pow(zeta, 12, modulus) == 1
    assert pow(zeta, 6, modulus) != 1 and pow(zeta, 4, modulus) != 1
    left = (zeta + 1) * pow(2, -1, modulus) % modulus
    right = (zeta - 1) * pow(2 * root, -1, modulus) % modulus
    for _ in range(12):
        lower = multiply(a, 13, point)
        wild = xi_action(lower, tuple(c % 13 for c in XI))
        assert wild is not None
        yield point, tuple(c.base() for c in lower), wild
        point = add(a, multiply(a, left, point),
                    multiply(a, right, xi_action(point, tuple(c % modulus for c in XI))))


def complete_local_trace():
    """Sum all 156 conductor-169 inputs over one maximal-order CM point."""
    a0, b0 = BASE_CURVE
    directions = {root: tuple(multiply(integer(-1), 2**j, point)[0] for j in range(5))
                  for root, point in cm_generators(D, XI)}
    totals = {root: [None] * 4 for root in directions}
    first_kernels = set()
    for point, lower, wild in second_level_generators():
        first = Isogeny(a0, b0, kernel_poly(a0, lower, 13))
        first_kernels.add(first.kernel)
        a1, b1 = first.target()
        levels = {root: tuple(first.evaluate(x) for x in xs) for root, xs in directions.items()}
        second_point = tuple(c.base() for c in first.evaluate(*point))
        second_wild = tuple(c.base() for c in first.evaluate(*wild))
        assert on_curve(a1, b1, second_point) and on_curve(a1, b1, second_wild)
        second_kernels = set()
        for exponent in range(13):
            generator = add(a1, second_point, multiply(a1, exponent, second_wild))
            second = Isogeny(a1, b1, kernel_poly(a1, generator, 13))
            second_kernels.add(second.kernel)
            a2, _ = second.target()
            for root, xs in levels.items():
                x, y = level32_from_powers(a2, [second.evaluate(x) for x in xs])
                image = e1_image(x, y)
                for k in range(4):
                    totals[root][k] = add(a0, totals[root][k],
                                           multiply(a0, comb(exponent, k) % 13, image))
        assert len(second_kernels) == 13
    assert len(first_kernels) == 12
    return totals


def partial_trace():
    assert gaussian_power(ETA, (ELL**2 - 1) // 2) != ONE
    assert gaussian_power(ETA, (ELL**2 - 1) // 3) != ONE
    classes = ramified_classes()
    orbit = conductor_orbit(square_root_table(), D, XI)
    a0, b0 = BASE_CURVE
    first_iso = Isogeny(a0, b0, kernel_poly(a0, orbit.first_generator, 13))
    assert first_iso.target() == orbit.first_model
    q_markers = {q: first_iso.evaluate(*point) for q, point in ramified_generators().items()}
    p_markers = tuple(next(p for p in line if p is not None) for line in orbit.second_lines)
    orientations = {root: tuple(first_iso.evaluate(multiply(integer(-1), 2**j, point)[0])
                                for j in range(5))
                    for root, point in cm_generators(D, XI)}

    totals = {root: [None] * 4 for root in orientations}
    states = {(): (orbit.first_model, q_markers, p_markers, orientations)}
    for primes in classes:
        if primes:
            parent, q = primes[:-1], primes[-1]
            model, qs, ps, levels = states[parent]
            iso = Isogeny(*model, kernel_poly(model[0], qs[q], q))
            model = iso.target()
            qs = {r: iso.evaluate(*point) for r, point in qs.items() if r > q}
            ps = tuple(iso.evaluate(*point) for point in ps)
            levels = {root: tuple(iso.evaluate(x) for x in xs) for root, xs in levels.items()}
            states[primes] = model, qs, ps, levels
        model, _, ps, levels = states[primes]
        sign = ramified_sign(primes)
        assert len({kernel_poly(model[0], point, 13) for point in ps}) == 13
        for exponent, point in enumerate(ps):
            assert on_curve(*model, point)
            iso = Isogeny(*model, kernel_poly(model[0], point, 13))
            a2, _ = iso.target()
            if not primes:
                assert iso.target() == velu(*model, orbit.second_lines[exponent])
            for root, xs in levels.items():
                x, y = level32_from_powers(a2, [iso.evaluate(x) for x in xs])
                image = e1_image(x, y)
                for k in range(4):
                    scalar = sign * comb(exponent, k) % 13
                    totals[root][k] = add(a0, totals[root][k], multiply(a0, scalar, image))
    return totals


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--split-kernels", action="store_true",
                        help="check both split seed kernels for the short class-group paths")
    if parser.parse_args().split_kernels:
        for prime, degree, root in SPLIT_DATA:
            for b, generator in split_generators(prime, degree, root).items():
                kernel = kernel_poly(BASE_CURVE[0], generator, prime)
                assert len(kernel) == (prime + 1) // 2
                print(prime, b, j_invariant(*Isogeny(*BASE_CURVE, kernel).target()))
    else:
        for label, trace in (("16 ramified classes × 13 inputs", partial_trace),
                             ("one maximal class × 156 inputs", complete_local_trace)):
            for root, moments in trace().items():
                print(f"CM root {root} modulo 32. Binomial moments for {label}:")
                print([None if p is None else tuple((c.real, c.imag) for c in p) for p in moments])
