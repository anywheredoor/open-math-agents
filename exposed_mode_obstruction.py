import argparse
from fractions import Fraction as F
from pathlib import Path

from frequency_profile import potential_and_swirl
from full_profile_residual import ZERO_VECTOR, curl, residual_coefficient
from length_scale_fit import curl_evaluations
from trace_profile_fit import read_checkpoint


def trim(polynomial):
    while polynomial and not polynomial[-1]:
        polynomial.pop()
    return polynomial


def interpolation_basis(count):
    result = []
    for node in range(count):
        polynomial = [F(1)]
        for other in range(count):
            if other == node:
                continue
            updated = [F(0)] * (len(polynomial) + 1)
            for index, coefficient in enumerate(polynomial):
                quotient = coefficient / (node - other)
                updated[index] -= other * quotient
                updated[index + 1] += quotient
            polynomial = updated
        result.append(polynomial)
    return result


def polynomial_gcd(left, right):
    while right:
        remainder = left[:]
        while len(remainder) >= len(right):
            offset = len(remainder) - len(right)
            factor = remainder[-1] / right[-1]
            for index, coefficient in enumerate(right):
                remainder[index + offset] -= factor * coefficient
            trim(remainder)
        left, right = right, remainder
    return [coefficient / left[-1] for coefficient in left] if left else []


def exposed_frequency_obstruction(modes, direction, reference):
    support = [index for index, field in modes.items() if field != ZERO_VECTOR]
    weight = max(m * direction[0] + n * direction[1] for m, n in support)
    exposed = [(m, n) for m, n in support if m * direction[0] + n * direction[1] == weight]
    if weight <= 0 or len(exposed) != 1 or exposed[0][0] <= 0:
        raise ValueError("choose a direction exposing one Fourier mode of positive azimuthal order")
    index = exposed[0]
    output = (2 * index[0], 2 * index[1])
    potential, swirl = potential_and_swirl(modes[index], index, reference)
    assert swirl == ZERO_VECTOR

    # The velocity is affine in frequency. The two curls and the product give degree at most four.
    samples = {}
    for node in range(5):
        frequency = F(node)
        field = curl(potential, index, frequency)
        force = residual_coefficient({index: field}, output, frequency, scale_squared=F(0), amplitude=F(1))
        for label, value in curl_evaluations(curl(force, output, frequency)):
            samples.setdefault(label, []).append(value)
        print("exact exposed-mode curl samples at interpolation node", frequency, flush=True)

    basis = interpolation_basis(5)
    gcd = []
    used = []
    for label, values in samples.items():
        polynomial = trim([sum(coefficient * value for coefficient, value in zip(column, values))
                           for column in zip(*basis)])
        if polynomial:
            used.append((label, len(polynomial) - 1))
            gcd = polynomial_gcd(gcd, polynomial)
            if len(gcd) == 1:
                print("exposed input", index, "output mode", output, "witness polynomials", used, flush=True)
                print("constant exact gcd excludes every frequency in the fixed potential family", flush=True)
                return True
    print("no constant gcd found, degree", len(gcd) - 1, flush=True)
    return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, required=True)
    parser.add_argument("--direction", nargs=2, type=int, default=(1, 1), metavar=("AZIMUTHAL", "TEMPORAL"))
    args = parser.parse_args()
    if args.frequency <= 0:
        parser.error("the reference frequency must be positive")
    try:
        exposed_frequency_obstruction(read_checkpoint(args.checkpoint), args.direction, args.frequency)
    except ValueError as error:
        parser.error(str(error))
