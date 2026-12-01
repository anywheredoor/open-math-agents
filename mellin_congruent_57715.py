"""Directed enclosures of normalized completed derivatives for odd congruent twists."""

from fractions import Fraction
from math import factorial, isqrt, prod

from congruent_57715_counts import D, count_representations
from mellin_second_derivative_234446 import (
    block_polynomial_bounds,
    fixed_interval,
    negative_exp,
    product_nonnegative,
    small_exp,
)
from mellin_signs_234446 import arctan_bounds, ceil_div


CONDUCTOR = 32 * D**2
TWIST_PRIMES = (5, 7, 17, 97)
ALPHA_INVERSE_BOUND = 60000
THRESHOLD = 20
MESH_DENOMINATOR = 12
SCALE = 2**128


def gaussian_twist_coefficients(limit: int, twist_primes=TWIST_PRIMES) -> list[int]:
    """Sum the real parts of the primary generators of the odd ideals."""
    coefficients = [0] * (limit + 1)
    for a in range(1, isqrt(limit) + 1, 2):
        a_squared = a * a
        for b in range(0, isqrt(limit - a_squared) + 1, 2):
            signed_a = a if (a + b) % 4 == 1 else -a
            coefficients[a_squared + b * b] += signed_a if b == 0 else 2 * signed_a

    modulus = 1
    for p in twist_primes:
        modulus *= p
    twist = [1] * modulus
    for p in twist_primes:
        legendre = [-1] * p
        for a in range(1, p):
            legendre[a * a % p] = 1
        legendre[0] = 0
        for n in range(modulus):
            twist[n] *= legendre[n % p]
    for n in range(1, limit + 1, 4):
        coefficients[n] *= twist[n % modulus]
    return coefficients


def alpha_interval(conductor=CONDUCTOR, inverse_alpha_bound=ALPHA_INVERSE_BOUND) -> tuple[int, int]:
    low5, high5 = arctan_bounds(5, 28)
    low239, high239 = arctan_bounds(239, 28)
    root = isqrt(conductor * SCALE**2)
    lower = Fraction(2 * SCALE, root + 1) * (16 * low5 - 4 * high239)
    upper = Fraction(2 * SCALE, root) * (16 * high5 - 4 * low239)
    interval = fixed_interval(lower, upper, SCALE)
    assert inverse_alpha_bound * interval[0] > SCALE and interval[1] < SCALE
    return interval


def normalized_derivative_interval(
    order: int, *, twist_primes=TWIST_PRIMES, inverse_alpha_bound=ALPHA_INVERSE_BOUND,
    threshold=THRESHOLD, mesh_denominator=MESH_DENOMINATOR,
) -> tuple[Fraction, Fraction]:
    """Enclose the indicated derivative when its parity matches the Fricke sign."""
    if order not in (1, 2, 4):
        raise ValueError("only the first, second, and fourth derivatives are used")
    parameter = prod(twist_primes)
    even_fricke_sign = parameter % 8 in (1, 3)
    if (order % 2 == 0) != even_fricke_sign:
        raise ValueError("the derivative order must match the Fricke parity")
    alpha = alpha_interval(32 * parameter**2, inverse_alpha_bound)
    h = Fraction(1, mesh_denominator)
    step = small_exp(fixed_interval(h, h, SCALE), SCALE)
    t = (SCALE, SCALE)
    # Odd Gaussian norms in this sum are 1 modulo 4, so f(q) = q P(q^4).
    coefficients = gaussian_twist_coefficients(threshold * inverse_alpha_bound, twist_primes)[1::4]
    lower = upper = 0
    node = 0
    while True:
        t = product_nonnegative(t, step, SCALE)
        node += 1
        w = product_nonnegative(alpha, t, SCALE)
        if w[0] >= threshold * SCALE:
            break
        assert w[1] <= 2 * w[0]
        first_omitted = ceil_div(threshold * SCALE, w[0])
        count = ceil_div(first_omitted - 1, 4)
        assert 0 < count <= len(coefficients)
        q_low, q_high = negative_exp(w, SCALE)
        p_low, p_high = block_polynomial_bounds(
            coefficients, count, negative_exp((4 * w[0], 4 * w[1]), SCALE), SCALE
        )
        f_low = p_low * (q_high if p_low < 0 else q_low) // SCALE
        f_high = ceil_div(p_high * (q_low if p_high < 0 else q_high), SCALE)
        lower += node**order * (t[1 if f_low < 0 else 0] * f_low // SCALE)
        upper += node**order * ceil_div(t[0 if f_high < 0 else 1] * f_high, SCALE)

    weight = 2 * h**(order + 1) / SCALE**2
    low_product = alpha[1 if lower < 0 else 0] * lower
    high_product = alpha[0 if upper < 0 else 1] * upper
    moment = factorial(order)
    strip = Fraction(2**14 * inverse_alpha_bound**4 * moment, 2 ** (8 * mesh_denominator))
    decay = Fraction(3, 8) ** threshold
    terms = 52 * inverse_alpha_bound * threshold**2 * moment * (1 + h) * decay
    nodes = 16 * moment * inverse_alpha_bound * (threshold**2 + threshold + 1) * decay
    error = strip + terms + nodes
    return weight * low_product - error, weight * high_product + error


if __name__ == "__main__":
    lower, upper = normalized_derivative_interval(4)
    outward_lower = lower.numerator // lower.denominator
    outward_upper = ceil_div(upper.numerator, upper.denominator)
    assert outward_lower > 0
    print(f"Certified normalized fourth completed derivative in [{outward_lower}, {outward_upper}].")
    second_lower, second_upper = normalized_derivative_interval(2, threshold=75, mesh_denominator=20)
    second_bound = Fraction(1, 10**20)
    assert -second_bound < second_lower <= second_upper < second_bound
    print("Certified |L''(E_57715, 1)| < 10^-20 using exact central vanishing.")
    companion_lower, companion_upper = normalized_derivative_interval(1, twist_primes=(5,), inverse_alpha_bound=5)
    assert Fraction(2226, 1000) < companion_lower <= companion_upper < Fraction(2228, 1000)
    print("Certified normalized first completed derivative of E_5 in (2.226, 2.228).")
    assert (count_representations(32, target=371), count_representations(8, target=371)) == (48, 96)
    control_lower, control_upper = normalized_derivative_interval(2, twist_primes=(7, 53), inverse_alpha_bound=371)
    assert 28 < control_lower <= control_upper < 29
    print("Certified E_371 control: exact Tunnell cancellation and 28 < L''(1) < 29.")
