"""Exact finite computations for the ordinary sign-change counterexample at 13."""

from fractions import Fraction
from math import comb, factorial

from mellin_signs_234446 import arctan_bounds


P = 13
COMMON_LEVEL = 256
CONTROLS = [(-1, 32, 7), (1, 64, -8), (2, 256, 12)]


def frobenius_trace(coefficient, prime):
    squares = {y * y % prime for y in range(1, prime)}
    trace = 0
    for x in range(prime):
        residue = (x**3 + coefficient * x) % prime
        trace += int(residue != 0) - 2 * int(residue in squares)
    return trace


def add_scaled(row, vector, scale=1):
    for index, entry in vector.items():
        updated = (row.get(index, 0) + scale * entry) % P
        if updated:
            row[index] = updated
        else:
            row.pop(index, None)


def insert_relation(echelon, row):
    while row:
        pivot = min(row)
        if pivot not in echelon:
            inverse = pow(row[pivot], -1, P)
            echelon[pivot] = {index: inverse * entry % P for index, entry in row.items()}
            return
        add_scaled(row, echelon[pivot], -row[pivot])


def principal_exponent(integer):
    """Exponent of 1 + P in the principal quotient modulo P squared."""
    return (-(pow(integer, P - 1, P**2) - 1) // P) % P


def normalized_symbol_buckets(level, coefficient):
    """Solve the plus Hecke equations over F_13 with symbol at 0 equal to one."""
    representatives = [(1, d) for d in range(level)] + [(c, 1) for c in range(0, level, 2)]
    indices = {pair: index for index, pair in enumerate(representatives)}

    def manin_index(c, d):
        if c % 2:
            return indices[1, d * pow(c, -1, level) % level]
        return indices[c * pow(d, -1, level) % level, 1]

    def path_to(cusp):
        # Consecutive convergents give oriented paths starting at infinity.
        row = {}
        numerator, denominator = cusp.as_integer_ratio()
        previous_n, previous_d, current_n, current_d = 0, 1, 1, 0
        while denominator:
            digit, remainder = divmod(numerator, denominator)
            next_n = digit * current_n + previous_n
            next_d = digit * current_d + previous_d
            determinant = next_n * current_d - current_n * next_d
            assert abs(determinant) == 1
            add_scaled(row, {manin_index(next_d, determinant * current_d): 1})
            previous_n, previous_d = current_n, current_d
            current_n, current_d = next_n, next_d
            numerator, denominator = denominator, remainder
        return row

    relations = {}
    for c, d in representatives:
        forward = manin_index(c, d)
        reversed_path = {forward: 1}
        add_scaled(reversed_path, {manin_index(d, -c): 1})
        insert_relation(relations, reversed_path)

        triangle = {forward: 1}
        add_scaled(triangle, {manin_index(d, -c - d): 1})
        add_scaled(triangle, {manin_index(-c - d, c): 1})
        insert_relation(relations, triangle)

        reflection = {forward: 1}
        add_scaled(reflection, {manin_index(-c, d): 1}, -1)
        insert_relation(relations, reflection)

    hecke_primes = []
    for prime in (3, 5):
        if len(relations) == len(representatives) - 1:
            break
        hecke_primes.append(prime)
        eigenvalue = frobenius_trace(coefficient, prime)
        for index, (c, d) in enumerate(representatives):
            if c == 1:
                left, right = (Fraction(-1, d) if d else None), Fraction(0)
            else:
                left, right = Fraction(0), (Fraction(1, c) if c else None)
            row = {}
            for endpoint, sign in ((right, 1), (left, -1)):
                if endpoint is None:
                    continue
                add_scaled(row, path_to(prime * endpoint), sign)
                for shift in range(prime):
                    add_scaled(row, path_to((endpoint + shift) / prime), sign)
            add_scaled(row, {index: 1}, -eigenvalue)
            insert_relation(relations, row)

    assert len(relations) == len(representatives) - 1
    values = [0] * len(representatives)
    for index in reversed(range(len(representatives))):
        values[index] = (-sum(entry * values[j] for j, entry in relations[index].items()
                              if j != index) if index in relations else 1) % P

    def value(cusp):
        return sum(entry * values[index] for index, entry in path_to(cusp).items()) % P

    inverse_central_symbol = pow(value(Fraction(0)), -1, P)
    buckets = [0] * P
    for unit in range(1, P**2):
        if unit % P:
            exponent = principal_exponent(unit)
            buckets[exponent] += inverse_central_symbol * value(Fraction(unit, P**2))
    return hecke_primes, [bucket % P for bucket in buckets]


def exp_bounds(x):
    partial = sum(x**n / factorial(n) for n in range(13))
    return partial, partial + x**13 / factorial(13) / (1 - x / 14)


def certify_positive_mellin_center(level, coefficient):
    """Check the Fricke sign at its fixed point and then bound the split Mellin sum."""
    low5, high5 = arctan_bounds(5, 8)
    low239, high239 = arctan_bounds(239, 4)
    pi_low, pi_high = 16 * low5 - 4 * high239, 16 * high5 - 4 * low239
    if level == 32:
        sqrt_low, sqrt_high = Fraction(565685, 100000), Fraction(565686, 100000)
    else:
        sqrt_low = sqrt_high = Fraction(8 if level == 64 else 16)
    assert sqrt_low**2 <= level <= sqrt_high**2
    exponent_low, exponent_high = 2 * pi_low / sqrt_high, 2 * pi_high / sqrt_low
    q_low, q_high = 1 / exp_bounds(exponent_high)[1], 1 / exp_bounds(exponent_low)[0]
    q_low = Fraction(int(q_low * 1000), 1000)
    q_high = Fraction(int(q_high * 1000) + 1, 1000)

    def fourier_coefficient(n):
        if n == 1:
            return 1
        prime = next(divisor for divisor in range(2, n + 1) if n % divisor == 0)
        if prime == 2:
            return 0
        value = frobenius_trace(coefficient, prime) * fourier_coefficient(n // prime)
        if n % prime**2 == 0:
            value -= prime * fourier_coefficient(n // prime**2)
        return value

    first_omitted = 22
    ratio_bound = Fraction(first_omitted + 1, first_omitted)
    tails = [first_omitted**k * q_high**first_omitted / (1 - q_high * ratio_bound**k)
             for k in (1, 2)]
    elliptic_center = fourier_center = 0
    for n in range(1, first_omitted):
        coefficient_n = fourier_coefficient(n)
        term = coefficient_n * (q_low if coefficient_n >= 0 else q_high)**n
        fourier_center += term
        elliptic_center += term / n
    assert fourier_center - tails[1] > Fraction(3, 10)
    assert 2 * (elliptic_center - tails[0]) > Fraction(3, 5)


def main():
    sum_jet = [0, 0, 0]
    for coefficient, level, weight in CONTROLS:
        certify_positive_mellin_center(level, coefficient)
        hecke_primes, buckets = normalized_symbol_buckets(level, coefficient)
        ordinary_root = frobenius_trace(coefficient, P) % P
        jet = [pow(ordinary_root, -2, P) * sum(comb(t, k) * entry
               for t, entry in enumerate(buckets)) % P for k in range(3)]
        exponent = -principal_exponent(COMMON_LEVEL // level)
        half = pow(2, -1, P)
        symmetrizing_jet = [1, half * exponent, half * (exponent * (exponent - 1) // 2)]
        symmetric_jet = [sum(symmetrizing_jet[i] * jet[k - i]
                             for i in range(k + 1)) % P for k in range(3)]
        sum_jet = [(x + weight * y) % P for x, y in zip(sum_jet, symmetric_jet)]
        print(f"N={level} Hecke primes={hecke_primes} buckets={buckets} symmetric jet={symmetric_jet}")
    fourth_coefficient = sum_jet[2] * pow(2, -1, P) * principal_exponent(2)**2 % P
    assert sum_jet == [0, 0, 10] and fourth_coefficient == 6
    print(f"Combined jet={sum_jet}, shifted fourth coefficient={fourth_coefficient}")
    assert pow(10, 4, 73) == 72 and pow(31, 4, 73) == 71
    assert all(frobenius_trace(coefficient, 73) == -6 for coefficient, _, _ in CONTROLS)
    print("At 73 all three controls have the same Frobenius trace -6.")


if __name__ == "__main__":
    main()
