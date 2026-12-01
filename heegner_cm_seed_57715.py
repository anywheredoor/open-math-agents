"""Construct a conductor-169 CM reduction from a maximal-order seed at 103."""

from dataclasses import dataclass
from math import isqrt, prod

from heegner_level32_57715 import ELL, ZERO, Gaussian, gaussian_square_roots, square_root_table


DISCRIMINANT = -10191
CM_COEFFICIENTS = (32, 5, 8)
P = 13


def add(a, left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if y + v == y - y:
            return None
        x_squared = x * x
        slope = (x_squared + x_squared + x_squared + a) / (y + y)
    else:
        slope = (v - y) / (u - x)
    new_x = slope * slope - x - u
    return new_x, slope * (x - new_x) - y


def multiply(a, n, point):
    result = None
    while n:
        if n % 2:
            result = add(a, result, point)
        n //= 2
        point = add(a, point, point)
    return result


def p_torsion(a, b, squares=None):
    for imag in range(ELL):
        for real in range(ELL):
            x = Gaussian(real, imag)
            rhs = x * x * x + a * x + b
            roots = (sorted(gaussian_square_roots(rhs), key=lambda z: (z.real, z.imag))
                     if squares is None else squares.get(rhs, ()))
            for y in roots:
                point = multiply(a, (ELL + 1) // P, (x, y))
                if point is not None:
                    assert multiply(a, P, point) is None
                    yield point


def cm_action(a, point, coefficients):
    ci, cpi, cipi = coefficients
    x, y = point
    i = Gaussian(0, 1)
    i_point = (ZERO - x, i * y)
    frobenius = (x.conjugate(), y.conjugate())
    i_frobenius = (ZERO - frobenius[0], i * frobenius[1])
    return add(a, multiply(a, ci, i_point),
               add(a, multiply(a, cpi, frobenius), multiply(a, cipi, i_frobenius)))


def cyclic_line(a, point):
    return {multiply(a, n, point) for n in range(P)}


def velu(a, b, line):
    t, w = ZERO, ZERO
    for point in line - {None}:
        x, _ = point
        t += Gaussian(3) * x * x + a
        w += Gaussian(5) * x * x * x + Gaussian(3) * a * x + Gaussian(2) * b
    return a - Gaussian(5) * t, b - Gaussian(7) * w


def quotient_image(a, point, line):
    if point in line:
        return None
    x, y = point
    for kernel_point in line - {None}:
        kx, ky = kernel_point
        tx, ty = add(a, point, kernel_point)
        x += tx - kx
        y += ty - ky
    return x, y


def on_curve(a, b, point):
    x, y = point
    return y * y == x * x * x + a * x + b


def j_invariant(a, b):
    cube = a * a * a
    return Gaussian(1728) * Gaussian(4) * cube / (Gaussian(4) * cube + Gaussian(27) * b * b)


def imaginary_class_number(discriminant):
    """Count reduced forms for a negative odd fundamental discriminant."""
    result = 0
    for a in range(1, isqrt((-discriminant) // 3) + 1):
        for b in range((-a + 1) | 1, a + 1, 2):
            c, remainder = divmod(b**2 - discriminant, 4 * a)
            if remainder == 0 and (c > a or (c == a and b >= 0)):
                result += 1
    return result


def verify_field():
    assert DISCRIMINANT == -3 * 43 * 79 and DISCRIMINANT % 8 == 1
    splitting = {5: 2, 7: 1, 17: 3, 97: 24, P: 1}
    assert all((root**2 - DISCRIMINANT) % prime == 0 for prime, root in splitting.items())
    class_number = imaginary_class_number(DISCRIMINANT)
    assert class_number == 96 and class_number % P != 0
    assert class_number * P * (P - 1) == 14976

    primes = (5, 7, 17, 97, 3, 43, 79)
    twist = prod(primes)
    assert twist == 57715 * -DISCRIMINANT and twist % 8 == 5

    def nonsquare(a, q):
        return int(pow(a % q, (q - 1) // 2, q) == q - 1)

    top, bottom = [], []
    for i, q in enumerate(primes):
        row = sum(nonsquare(r, q) << j for j, r in enumerate(primes) if j != i)
        row |= (row.bit_count() % 2) << i
        two = nonsquare(2, q)
        top.append(row ^ (nonsquare(-2, q) << i) ^ (two << (7 + i)))
        bottom.append((two << i) ^ ((row ^ (two << i)) << 7))

    pivots = {}
    for row in top + bottom:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    assert len(pivots) == 13
    print(f"auxiliary field class number {class_number}, conductor-169 class count 14976, "
          f"companion Monsky rank {len(pivots)}")


@dataclass
class ConductorOrbit:
    first_generator: tuple
    first_line: set
    first_model: tuple
    second_generator: tuple
    dual_generator: tuple
    second_lines: list


def conductor_orbit(squares, discriminant=DISCRIMINANT, coefficients=CM_COEFFICIENTS):
    a, b = Gaussian(-1), ZERO
    first = next(point for point in p_torsion(a, b, squares)
                 if cm_action(a, point, coefficients) not in cyclic_line(a, point))
    first_line = cyclic_line(a, first)
    assert cm_action(a, cm_action(a, first, coefficients), coefficients) == \
        multiply(a, discriminant % P, first)
    a1, b1 = velu(a, b, first_line)
    independent = next(point for point in p_torsion(a, b, squares) if point not in first_line)
    dual = quotient_image(a, independent, first_line)
    assert on_curve(a1, b1, dual)
    dual_line = cyclic_line(a1, dual)
    assert len(dual_line) == P and multiply(a1, P, dual) is None
    dual_a, dual_b = velu(a1, b1, dual_line)
    assert (dual_a, dual_b) == (Gaussian(P**4) * a, Gaussian(P**6) * b)

    second = next(point for point in p_torsion(a1, b1, squares) if point not in dual_line)
    # On E1[p], the endomorphism p*sqrt(D) factors through the two isogenies.
    x, y = quotient_image(a1, second, dual_line)
    dual_image = x / Gaussian(P**2), y / Gaussian(P**3)
    assert on_curve(a, b, dual_image)
    nilpotent_image = quotient_image(a, cm_action(a, dual_image, coefficients), first_line)
    assert nilpotent_image is not None and nilpotent_image in dual_line
    orbit = []
    for exponent in range(P):
        kernel = cyclic_line(a1, add(a1, second, multiply(a1, exponent, nilpotent_image)))
        assert kernel != dual_line
        orbit.append(frozenset(kernel))
    assert len(set(orbit)) == P
    return ConductorOrbit(first, first_line, (a1, b1), second, dual, orbit)


def main():
    verify_field()
    ci, cpi, cipi = CM_COEFFICIENTS
    assert ci**2 + ELL * (cpi**2 + cipi**2) == -DISCRIMINANT
    assert pow(DISCRIMINANT % ELL, (ELL - 1) // 2, ELL) == ELL - 1
    assert DISCRIMINANT % P == 1
    orbit = conductor_orbit(square_root_table())
    a1, b1 = orbit.first_model
    a2, b2 = velu(a1, b1, orbit.second_lines[0])
    print(f"maximal order: j={j_invariant(Gaussian(-1), ZERO)}")
    print(f"first kernel generator {orbit.first_generator}, j={j_invariant(a1, b1)}")
    print(f"dual kernel generator {orbit.dual_generator}")
    print(f"second kernel generator {orbit.second_generator}, j={j_invariant(a2, b2)}")
    print(f"conductor-169 curve: a={a2}, b={b2}")
    j_values = [j_invariant(*velu(a1, b1, line)) for line in orbit.second_lines]
    print(f"the 13 second kernels form a free orbit, with j-values "
          f"{[(j.real, j.imag) for j in j_values]}")


if __name__ == "__main__":
    main()
