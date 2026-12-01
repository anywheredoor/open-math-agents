"""Bound completed derivatives of the eight exceptional twists of 234446.a1."""

from fractions import Fraction
from math import ceil, factorial

from mellin_second_derivative_234446 import (
    SCALE, alpha_interval, fixed_interval, negative_exp, product_nonnegative, small_exp,
)
from mellin_signs_234446 import CONDUCTOR, ceil_div, first_coefficients, polynomial_bounds
from ordinary_packet_234446 import cosine_bounds, fast_trace, pi_bounds


NODES_PER_UNIT = 10
LAST_NODE = 13 * NODES_PER_UNIT
FOURIER_THRESHOLD = 80
MAX_INVERSE_SCALE = 80 * 27
CUTOFF = FOURIER_THRESHOLD * MAX_INVERSE_SCALE
ORDERS = (1, 2)
ZERO = (0, 0)


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def multiply(left, right):
    products = [a * b for a in left for b in right]
    return min(products) // SCALE, ceil_div(max(products), SCALE)


def divide_positive(bounds, denominator):
    return bounds[0] // denominator, ceil_div(bounds[1], denominator)


def complex_add(left, right):
    return add(left[0], right[0]), add(left[1], right[1])


def complex_multiply(left, right):
    real = subtract(multiply(left[0], right[0]), multiply(left[1], right[1]))
    imag = add(multiply(left[0], right[1]), multiply(left[1], right[0]))
    return real, imag


def conjugate(value):
    return value[0], (-value[1][1], -value[1][0])


def cosine_turn(numerator, denominator, pi):
    residue = numerator % denominator
    residue = min(residue, denominator - residue)
    if not residue:
        return SCALE, SCALE
    if 2 * residue == denominator:
        return -SCALE, -SCALE
    lo = 2 * residue * pi[0] / denominator
    hi = 2 * residue * pi[1] / denominator
    if hi > pi[0]:
        raise ArithmeticError("cosine angle not certified in the decreasing interval")
    return fixed_interval(cosine_bounds(hi)[0], cosine_bounds(lo)[1])


def roots_of_unity(order, pi):
    return [
        (cosine_turn(k, order, pi), cosine_turn(order - 4 * k, 4 * order, pi))
        for k in range(order)
    ]


def residue_integrals(modulus, coefficients):
    """Bound the retained positive-node sum separately in each unit residue."""
    alpha = alpha_interval()
    step = Fraction(1, NODES_PER_UNIT)
    growth = small_exp(fixed_interval(step, step))
    residues = {a: [ZERO for _ in ORDERS] for a in range(1, modulus) if a % 3}
    t = (SCALE, SCALE)
    for k in range(1, LAST_NODE + 1):
        t = product_nonnegative(t, growth)
        alpha_t = product_nonnegative(alpha, t)
        c_t = divide_positive(alpha_t, modulus)
        if c_t[0] == 0:
            raise ArithmeticError("positive node lost in fixed-point arithmetic")
        first_omitted = ceil_div(FOURIER_THRESHOLD * SCALE, c_t[0])
        if first_omitted > len(coefficients):
            raise ArithmeticError("insufficient Fourier coefficients")
        base = negative_exp(alpha_t)
        first_power = negative_exp(c_t)
        power = (SCALE, SCALE)
        for a in range(1, min(modulus, first_omitted)):
            power = product_nonnegative(power, first_power)
            if a % 3:
                polynomial = polynomial_bounds(coefficients[a:first_omitted:modulus], *base,
                                              scale=SCALE)
                term = multiply(multiply(polynomial, power), t)
                for i, order in enumerate(ORDERS):
                    weight = k**order
                    residues[a][i] = add(residues[a][i], (weight * term[0], weight * term[1]))
    return {
        a: [divide_positive(value, NODES_PER_UNIT**(order + 1))
            for order, value in zip(ORDERS, values, strict=True)]
        for a, values in residues.items()
    }


def derivative_error(order):
    """Bound absolute error after multiplying by the conjugate Gauss sum."""
    e_lower = Fraction(8, 3)
    strip = 24 * factorial(order) * (2 * MAX_INVERSE_SCALE)**3 / (e_lower**60 - 1)
    discrete = 16 * 2**(order + 1) * factorial(order) * MAX_INVERSE_SCALE**2
    fourier = discrete / e_lower**(FOURIER_THRESHOLD // 2)
    if e_lower**13 <= 120 * MAX_INVERSE_SCALE:
        raise ArithmeticError("insufficient real nodes for the tail estimate")
    real_tail = discrete / e_lower**60
    return ceil(6 * (strip + fourier + real_tail) * SCALE)


def twist_derivatives(modulus, exponents, coefficients):
    residue_values = residue_integrals(modulus, coefficients)
    pi = pi_bounds()
    gauss_roots = roots_of_unity(modulus, pi)
    group_order = modulus // 3
    character_roots = roots_of_unity(group_order, pi)
    group_exponents = {}
    for j in range(group_order):
        power = pow(4, j, modulus)
        group_exponents[power] = group_exponents[-power % modulus] = j

    for exponent in exponents:
        character = {a: character_roots[exponent * j % group_order]
                     for a, j in group_exponents.items()}
        gauss = (ZERO, ZERO)
        for a, value in character.items():
            gauss = complex_add(gauss, complex_multiply(value, gauss_roots[a]))
        dual_phase = complex_multiply(character[-CONDUCTOR % modulus], gauss)
        derivatives = []
        for i, order in enumerate(ORDERS):
            integrals = (ZERO, ZERO)
            for a, value in character.items():
                weighted = tuple(multiply(component, residue_values[a][i])
                                 for component in value)
                integrals = complex_add(integrals, weighted)
            direct = complex_multiply(conjugate(gauss), integrals)
            dual = complex_multiply(dual_phase, conjugate(integrals))
            if order % 2:
                total = subtract(direct[0], dual[0]), subtract(direct[1], dual[1])
            else:
                total = complex_add(direct, dual)
            error = derivative_error(order)
            derivatives.append(tuple((a - error, b + error) for a, b in total))
        yield exponent, derivatives


def main():
    coefficients = first_coefficients(CUTOFF, fast_trace)
    for modulus, exponents in ((9, (1,)), (27, (1, 2, 4))):
        required_order = 2 if modulus == 9 else 1
        for exponent, derivatives in twist_derivatives(modulus, exponents, coefficients):
            for order, derivative in zip(ORDERS, derivatives, strict=True):
                denominator = 10**9
                real, imag = [(a * denominator // SCALE, ceil_div(b * denominator, SCALE))
                              for a, b in derivative]
                print(f"q={modulus}, exponent={exponent}, order={order}, in units of 1/{denominator}:"
                      f" real={real}, imaginary={imag}")
                if order == required_order and not any(a > 0 or b < 0 for a, b in (real, imag)):
                    raise ArithmeticError(f"derivative enclosure contains zero at {modulus}, {exponent}")


if __name__ == "__main__":
    main()
