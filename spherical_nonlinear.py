"""Exact spherical harmonic couplings for the velocity-vorticity cross product."""

from fractions import Fraction as F
from functools import cache

from radial_profile_pressure import angular_mode, angular_norm
from wave_energy_probe import spherical_weight


def polynomial_derivative_with_weight(polynomial, order):
    derivative = {}
    for degree, value in polynomial.items():
        if degree:
            derivative[degree-1] = derivative.get(degree-1, F(0)) + degree*value
        derivative[degree+1] = derivative.get(degree+1, F(0)) - (degree+order)*value
    return derivative


def angular_triple(first, second, third, sine_power):
    total = F(0)
    for a, x in first.items():
        for b, y in second.items():
            for c, z in third.items():
                power = a+b+c
                if power % 2 == 0:
                    total += x*y*z*spherical_weight(power//2, sine_power)
    return total


@cache
def scalar_interactions(left, right, output):
    """Return the Gaunt coefficient and the Poisson bracket coefficient divided by i.

    Use monic associated Legendre amplitudes and the azimuthal factors exp(i m phi).
    Both coefficients divide the triple integral by the squared norm of the output.
    """
    lp, mp = left
    lq, mq = right
    degree, order = output
    if order != mp+mq or not abs(lp-lq) <= degree <= lp+lq:
        return F(0), F(0)
    if any(abs(m) > l for l, m in (left, right, output)):
        return F(0), F(0)
    p = angular_mode(abs(mp), lp-abs(mp))
    q = angular_mode(abs(mq), lq-abs(mq))
    answer = angular_mode(abs(order), degree-abs(order))
    norm = angular_norm(abs(order), degree-abs(order))
    sine_power = (abs(mp)+abs(mq)+abs(order))//2
    if (lp+lq+degree) % 2 == 0:
        return angular_triple(p, q, answer, sine_power)/norm, F(0)
    if not sine_power:
        return F(0), F(0)
    # The bracket in mu=cos(theta) is i(m_p F_p F'_q - m_q F'_p F_q).
    p_prime = polynomial_derivative_with_weight(p, abs(mp))
    q_prime = polynomial_derivative_with_weight(q, abs(mq))
    bracket = (mp*angular_triple(p, q_prime, answer, sine_power-1)
               - mq*angular_triple(p_prime, q, answer, sine_power-1))
    return F(0), bracket/norm


def cross_mode(left, left_values, right, right_values, output):
    """Project one ordered cross product in the radial, gradient and toroidal bases."""
    lp, lq, degree = left[0], right[0], output[0]
    jp, jq, j = lp*(lp+1), lq*(lq+1), degree*(degree+1)
    gaunt, poisson = scalar_interactions(left, right, output)
    poisson = 1j*float(poisson)
    fp, gp, hp = left_values
    fq, gq, hq = right_values
    dot = (jp+jq-j)/2 * float(gaunt)
    radial = (gp*gq+hp*hq)*poisson + (gp*hq-hp*gq)*dot
    if not j:
        return radial, 0j, 0j
    gradient_pq = (jq+j-jp)/(2*j)*float(gaunt)
    gradient_qp = (jp+j-jq)/(2*j)*float(gaunt)
    toroidal_pq = -poisson/j
    toroidal_qp = poisson/j
    gradient = fp*(-gq*toroidal_pq-hq*gradient_pq) - fq*(-gp*toroidal_qp-hp*gradient_qp)
    toroidal = fp*(gq*gradient_pq-hq*toroidal_pq) - fq*(gp*gradient_qp-hp*toroidal_qp)
    return radial, gradient, toroidal
