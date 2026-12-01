"""Verify the finite-field detectors for the first Heegner tower layer."""

from math import isqrt, prod

from heegner_cross_heights_57715 import DISCRIMINANT, rational


# Each row gives an inert prime and the four expected discrete logarithms.
CERTIFICATES = {
    13: ((2, 8, 0, 3), 5, (
        (311, (1, 7, 2, 1)),
        (1039, (1, 2, 11, 8)),
        (1091, (1, 4, 4, 12)),
    )),
    29: ((19, 18, 6, 22), 26, (
        (2203, (1, 13, 3, 3)),
        (3943, (1, 3, 26, 27)),
        (4523, (1, 10, 22, 0)),
    )),
}

GENUS_CERTIFICATES = {
    -2135455: ((12, 7, 8, 4), 8, (
        (103, (1, 9, 5, 2)), (467, (1, 0, 1, 12)), (883, (1, 9, 1, 9)),
    )),
    -11543: ((0, 5, 11, 2), 7, (
        (103, (1, 9, 5, 2)), (467, (1, 0, 1, 12)), (883, (1, 9, 1, 9)),
    )),
    -24735: ((0, 8, 5, 11), 3, (
        (103, (1, 9, 5, 2)), (1039, (1, 2, 11, 8)), (2131, (1, 10, 1, 10)),
    )),
}


def add(left, right, ell):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % ell == 0:
            return None
        slope = (3 * x**2 - rational.D**2) * pow(2 * y, -1, ell)
    else:
        slope = (v - y) * pow(u - x, -1, ell)
    x_out = (slope**2 - x - u) % ell
    return x_out, (slope * (x - x_out) - y) % ell


def multiply(n, point, ell):
    result = None
    while n:
        if n % 2:
            result = add(result, point, ell)
        n //= 2
        point = add(point, point, ell)
    return result


def reduction_row(prime, ell):
    # At ell inert in Q(i), the CM curve has trace zero.
    multiplier = (ell + 1) // prime
    values = [multiply(multiplier, (rational.reduce_fraction(x, ell),
                                    rational.reduce_fraction(y, ell)), ell)
              for x, y in rational.POINTS]
    generator = values[0]
    table = {multiply(i, generator, ell): i for i in range(prime)}
    assert len(table) == prime and multiply(prime, generator, ell) is None
    return generator, tuple(table[value] for value in values)


def verify_certificate(discriminant, prime, certificate, require_rational_twist=False):
    cross, expected_determinant, reductions = certificate
    rows = [cross]
    for ell, expected in reductions:
        assert ell % 4 == 3 and all(ell % i for i in range(3, isqrt(ell) + 1, 2))
        assert rational.D % ell and ell % prime == prime - 1 and (ell + 1) % prime**2
        assert pow(discriminant % ell, (ell - 1) // 2, ell) == ell - 1
        if require_rational_twist:
            assert pow(-rational.D % ell, (ell - 1) // 2, ell) == 1
        generator, row = reduction_row(prime, ell)
        assert row == expected
        rows.append(row)
        print(f"D={discriminant}, p={prime}, ell={ell}: generator {generator}, reduction row {row}")
    determinant = sum(sign * prod(rows[i][j] for i, j in enumerate(permutation))
                      for permutation, sign in rational.signed_permutations(4)) % prime
    assert determinant == expected_determinant
    print(f"determinant modulo {prime}: {determinant}")


def main():
    for prime, certificate in CERTIFICATES.items():
        verify_certificate(DISCRIMINANT, prime, certificate)
    for discriminant, certificate in GENUS_CERTIFICATES.items():
        verify_certificate(discriminant, 13, certificate, require_rational_twist=True)


if __name__ == "__main__":
    main()
