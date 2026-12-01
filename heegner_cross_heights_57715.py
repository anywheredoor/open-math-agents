"""Exact low-precision cross-heights for the auxiliary Heegner field."""

from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, lcm

import congruent_heights_57715 as rational

DISCRIMINANT = -4825799
CLASS_NUMBER = 3560
FIELD_CONSTANT = (DISCRIMINANT - 1) // 4
COMPANION = (Fraction(1032045374140), Fraction(1009549365097183350))


def bezout(a, b):
    """Return a nonnegative gcd with its two Bezout coefficients."""
    if not b:
        return abs(a), 1 if a >= 0 else -1, 0
    old_r, r, old_s, s, old_t, t = a, b, 1, 0, 0, 1
    while r:
        q, remainder = divmod(old_r, r)
        old_r, r = r, remainder
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return (old_r, old_s, old_t) if old_r >= 0 else (-old_r, -old_s, -old_t)


def primitive_ideal(vectors):
    """Represent a nonzero integral ideal up to rational scaling by (a, (b+sqrt(D))/2)."""
    y_gcd, x_lift = 0, 0
    for x, y in vectors:
        new_gcd, u, v = bezout(y_gcd, y)
        y_gcd, x_lift = new_gcd, u * x_lift + v * x
    a = gcd(*(x - y // y_gcd * x_lift for x, y in vectors))
    assert a % y_gcd == x_lift % y_gcd == 0
    a //= y_gcd
    b = (2 * (x_lift // y_gcd) + 1) % (2 * a)
    assert (b * b - DISCRIMINANT) % (4 * a) == 0
    return a, b


def multiply_ideals(left, right):
    a, b = left
    c, d = right
    b, d = (b - 1) // 2, (d - 1) // 2
    return primitive_ideal(((a * c, 0), (a * d, a), (b * c, c),
                            (b * d + FIELD_CONSTANT, b + d + 1)))


def quadratic_multiply(left, right):
    a, b = left
    c, d = right
    return a * c + DISCRIMINANT * b * d, a * d + b * c


def sum_point(plus, twist):
    """Return coordinates in the basis 1, sqrt(D) after transporting the twist."""
    x_plus, y_plus = plus
    x_minus, y_twist = twist
    x_minus /= DISCRIMINANT
    y_minus = y_twist / DISCRIMINANT**2
    denominator = x_minus - x_plus
    slope = -y_plus / denominator, y_minus / denominator
    x_real, x_imag = quadratic_multiply(slope, slope)
    x = x_real - x_plus - x_minus, x_imag
    y_real, y_imag = quadratic_multiply(slope, (x_plus - x[0], -x[1]))
    return x, (y_real - y_plus, y_imag)


class Residues:
    """Track the two p-adic evaluations modulo p ** digits after removing p-powers."""

    def __init__(self, prime, root, digits):
        self.prime = prime
        self.root = root
        self.precision = 1
        self.power = prime
        self.digits = digits
        self.modulus = prime**digits

    def extend(self):
        correction = (DISCRIMINANT - self.root**2) // self.power
        lift = correction * pow(2 * self.root, -1, self.prime) % self.prime
        self.root += self.power * lift
        self.power *= self.prime
        self.precision += 1

    def unit_ratio(self, real, imaginary):
        """Return the signed valuation difference and unit quotient at the two roots."""
        entries = []
        for sign in (1, -1):
            while True:
                value = (real + sign * self.root * imaginary) % self.power
                valuation = 0
                while value and value % self.prime == 0:
                    value //= self.prime
                    valuation += 1
                if value and valuation + self.digits <= self.precision:
                    entries.append((valuation, value % self.modulus))
                    break
                self.extend()
        (vp, up), (vm, um) = entries
        return vp - vm, up * pow(um, -1, self.modulus) % self.modulus

    def reduce(self, ideal):
        a, b = ideal
        x_valuation, x_unit = 0, 1
        while True:
            b = (b + a - 1) % (2 * a) - a + 1
            c = (b*b - DISCRIMINANT) // (4*a)
            if a < c or (a == c and b >= 0):
                return (a, b), x_valuation, x_unit
            valuation, unit = self.unit_ratio(b, 1)
            x_valuation += valuation
            x_unit = x_unit * unit % self.modulus
            a, b = c, -b

    def principalization(self, ideal):
        """Evaluate a generator of ideal ** CLASS_NUMBER, up to rational factors."""
        base, v_base, u_base = self.reduce(ideal)
        result, valuation, unit = (1, 1), 0, 1
        exponent = CLASS_NUMBER
        while exponent:
            if exponent % 2:
                result, v, u = self.reduce(multiply_ideals(result, base))
                valuation += v_base + v
                unit = unit * u_base * u % self.modulus
            exponent //= 2
            if exponent:
                base, v, u = self.reduce(multiply_ideals(base, base))
                v_base = 2 * v_base + v
                u_base = u_base**2 * u % self.modulus
        assert result == (1, 1)
        return valuation, unit


def integral_vector(pair):
    m = lcm(*(value.denominator for value in pair))
    a, b = (int(value * m) for value in pair)
    return a, b, m


def cross_height(plus, twist, residues, multiplier):
    x, y = sum_point(plus, twist)
    x_real, x_imag, x_den = integral_vector(x)
    y_real, y_imag, _ = integral_vector(y)
    vx, ux = residues.unit_ratio(x_real, x_imag)
    vy, uy = residues.unit_ratio(y_real, y_imag)
    a, b = x_real - x_imag, 2 * x_imag
    ideal = primitive_ideal(((x_den, 0), (0, x_den), (a, b),
                             (b * FIELD_CONSTANT, a + b)))
    vd, ud = residues.principalization(ideal)
    assert vd == 2 * CLASS_NUMBER * (vy - vx)
    modulus = residues.modulus
    # J=(denominator, integral numerator); its conjugate is the denominator ideal
    # up to rational scaling. Thus its contribution has positive log sign here.
    sigma_ratio = ux * pow(uy, -1, modulus) % modulus
    depth, prime = residues.digits - 1, residues.prime
    log = rational.normalized_unit_log
    height = log(sigma_ratio, prime, depth)
    height += log(ud, prime, depth) * pow(2 * CLASS_NUMBER, -1, modulus)
    return -height * pow(multiplier**2, -1, modulus) % prime**depth


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify-conjugates", action="store_true",
                        help="independently principalize the conjugate point ideals too")
    args = parser.parse_args()
    # Full rational 2-torsion bounds each reduction exponent by half its order.
    # Twenty also clears the component groups at the bad primes.
    for prime, root, multiplier in ((13, 3, 20), (29, 2, 20)):
        points = [rational.multiply(multiplier, point) for point in rational.POINTS]
        parameter = rational.D
        rational.D *= -DISCRIMINANT
        try:
            twist = rational.multiply(multiplier, COMPANION)
        finally:
            rational.D = parameter
        residues = Residues(prime, root, digits=3)
        values = [cross_height(point, twist, residues, multiplier) for point in points]
        if args.verify_conjugates:
            opposite = twist[0], -twist[1]
            assert all((value + cross_height(point, opposite, residues, multiplier)) % prime**2 == 0
                       for point, value in zip(points, values))
        print(f"p={prime}, cross-height row modulo {prime**2}: {values}", flush=True)


if __name__ == "__main__":
    main()
