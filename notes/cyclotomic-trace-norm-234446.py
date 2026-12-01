"""Replay the normalized norm of the conductor-81 packet modulo 729."""


# These are the exact directed masses also recorded as supersingularMassThree.
MASSES = (
    8, 4, -4, -8, -4, 4, 4, -4, -8, -4, 4, 8, 8, 0, -4, 0, 4, 0,
    -4, -8, -4, 0, 4, 0, -4, 0, 8,
)


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return coefficients


def uniformizer_polynomial(depth):
    polynomial = [3, 1]
    for _ in range(depth):
        composition = [polynomial[-1]]
        for coefficient in reversed(polynomial[:-1]):
            composition = multiply(composition, [0, 9, 6, 1])
            composition[0] += coefficient
        polynomial = composition
    return polynomial


def multiply_by_x(element, relation, modulus):
    degree = len(relation) - 1
    top = element[-1]
    return [(-top * relation[0]) % modulus] + [
        (element[i - 1] - top * relation[i]) % modulus for i in range(1, degree)
    ]


def packet_polynomial(relation, modulus):
    degree = len(relation) - 1
    conductor = 3 * degree
    weights = {}
    for j, mass in enumerate(MASSES):
        exponent = pow(4, j, conductor)
        weights[min(exponent, conductor - exponent)] = mass
    previous = [2] + [0] * (degree - 1)
    current = [2, 1] + [0] * (degree - 2)
    packet = [0] * degree
    for exponent in range(1, max(weights) + 1):
        if exponent in weights:
            packet = [(a + weights[exponent] * b) % modulus
                      for a, b in zip(packet, current, strict=True)]
        shifted = multiply_by_x(current, relation, modulus)
        previous, current = current, [(2 * a + b - c) % modulus
                                      for a, b, c in zip(current, shifted, previous, strict=True)]
    return packet


def unit_norm(element, relation, modulus):
    degree = len(relation) - 1
    coefficients = [c % modulus for c in element] + [0] * max(0, degree - len(element))
    for j in range(len(coefficients) - 1, degree - 1, -1):
        for i in range(degree):
            position = j - degree + i
            coefficients[position] = (coefficients[position] - coefficients[j] * relation[i]) % modulus
    columns = [coefficients[:degree]]
    for _ in range(degree - 1):
        columns.append(multiply_by_x(columns[-1], relation, modulus))
    rows = [list(row) for row in zip(*columns, strict=True)]
    determinant = 1
    for i in range(degree):
        pivot_row = next(j for j in range(i, degree) if rows[j][i] % 3)
        if pivot_row != i:
            rows[i], rows[pivot_row] = rows[pivot_row], rows[i]
            determinant = -determinant
        pivot = rows[i][i]
        determinant = determinant * pivot % modulus
        inverse = pow(pivot, -1, modulus)
        for j in range(i + 1, degree):
            factor = rows[j][i] * inverse % modulus
            for k in range(i + 1, degree):
                rows[j][k] = (rows[j][k] - factor * rows[i][k]) % modulus
    return determinant


def main():
    modulus = 729
    exponent = 21
    relation = uniformizer_polynomial(3)
    degree = len(relation) - 1
    packet = packet_polynomial(relation, 3 * modulus)
    assert relation[0] == 3 and all(c % 3 == 0 for c in relation[:-1])
    assert all(c % 3 == 0 for c in packet[:exponent]) and packet[exponent] % 3

    unit = [c // 3 for c in relation[:-1]]
    numerator = multiply(packet[exponent:], unit)
    for i, coefficient in enumerate(packet[:exponent]):
        numerator[degree - exponent + i] -= coefficient // 3
    norm = (-1)**exponent * unit_norm(numerator, relation, modulus) % modulus
    assert norm == 406 and norm % 243 != 1
    print(f"Conductor 81: normalized norm {norm} modulo {modulus}.")


if __name__ == "__main__":
    main()
