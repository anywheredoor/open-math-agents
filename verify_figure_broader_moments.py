"""Check the broader four-moment augmentation and its Laplacian cost."""

from fractions import Fraction as F

from corrected_axisymmetric_seed import Interval, interval
from exact_mean_swirl_balance import report
from verify_figure_augmented_kinetic import (
    I, L, PI_INTERVAL, add, axial_dissipation, axial_energy, base_D, base_E,
    broad, derivative, gap_term, integrate, multiply, norm, shift, times, x_ax,
    x_b, x_n, x_up,
)


M = 19
HEIGHT = F(3, 4)
BROAD_WIDTH = F(1, 5)
UPPER_AXIAL_WIDTH = F(9, 20)
AXIAL_RADIAL = {(20, 26): F(1)}


def width_power(width, exponent):
    if exponent < 0:
        return interval(1) / width_power(width, -exponent)
    return Interval(width.low**exponent, width.high**exponent)


def envelope_norms(width, upper=False, odd=False):
    if upper:
        z = {(0, 0): HEIGHT, (1, 0): width}
        trans = {(0, 0): 2*HEIGHT, (1, 0): width}
        flank = {(0, 0): F(1), (1, 0): -3*width/HEIGHT}
        numerator = times(1/(4*HEIGHT**4), multiply(multiply(z, z), multiply(multiply(trans, trans), flank)))
    else:
        flank = {(0, 0): F(1), (2, 0): -width_power(width/HEIGHT, 2)}
        numerator = multiply(flank, flank)
    g = {(k+int(odd), b+24): c*width if odd else c for (k, b), c in numerator.items()}
    norms = []
    for order in range(4):
        norms.append(width_power(width, 1-2*order) * norm(g, whole=True))
        g = derivative(g)
    return norms


def equatorial_strengths():
    s = I("4387.446058320", "4387.446058321") - I("4.576726515922", "4.576726515923")
    c = -I("188.9192349469", "188.9192349470")
    sb = I("55.62146176", "55.62146177")
    cb = I("-4502.95897087", "-4502.95897086")
    se, ce = 2*norm(AXIAL_RADIAL), 2*norm(AXIAL_RADIAL, -1)
    determinant = sb*ce - se*cb
    return (s*ce-se*c)/determinant, (sb*c-s*cb)/determinant


def kinetic(width, radial_strength, axial_strength):
    z, z1, _, _ = envelope_norms(interval(BROAD_WIDTH))
    q, q1, q2, _ = envelope_norms(interval(width), odd=True)
    e = radial_strength*broad[0]*z + axial_strength*(axial_energy[0]*q+axial_energy[1]*q1)
    d = (radial_strength*(broad[1]*z+broad[0]*z1)
         + axial_strength*(axial_dissipation[0]*q+axial_dissipation[1]*q1+axial_dissipation[2]*q2))
    return (4*base_D-L*base_E + gap_term(BROAD_WIDTH, "upper radial")
            + gap_term(UPPER_AXIAL_WIDTH, "upper axial") + interval(4)/PI_INTERVAL*(4*d-L*e))


def radial_lap(a, shift_coefficient):
    ar = derivative(a)
    return add(derivative(ar), shift(ar, -1), times(-shift_coefficient, shift(a, -2)))


def radial_wave_laplacian(k, b, radius, width, upper=False):
    a = {(k, b): F(2**b)}
    x, y = times(M, shift(a, -1)), times(-1, derivative(a))
    rx = add(radial_lap(x, M*M+1), times(-2*M, shift(y, -2)))
    ry = add(radial_lap(y, M*M+1), times(-2*M, shift(x, -2)))
    z, z1, z2, _ = envelope_norms(width, upper=upper)
    return (z*(norm(rx, 1)+norm(ry, 1))/radius**4
            - 2*z1*(integrate(multiply(rx, x), 1)+integrate(multiply(ry, y), 1))/radius**2
            + z2*(norm(x, 1)+norm(y, 1)))


def axial_wave_laplacian(width, upper):
    a = AXIAL_RADIAL
    x = times(M, shift(a, -1))
    ry, rz = radial_lap(a, M*M+1), radial_lap(x, M*M)
    z, z1, z2, z3 = envelope_norms(width, upper=upper, odd=not upper)
    return (4*M*M*norm(a, -3)*z1 + norm(ry, 1)*z1 - 2*integrate(multiply(ry, a), 1)*z2 + norm(a, 1)*z3
            + norm(rz, 1)*z - 2*integrate(multiply(rz, x), 1)*z1 + norm(x, 1)*z2)


def main():
    radial, axial = equatorial_strengths()
    assert min(radial.low, axial.low) > 0
    report("equatorial radial strength squared", radial, 8)
    report("equatorial axial strength squared scaled by 2^-52", axial/F(2**52), 8)
    lo, hi = F(804425, 2097152), F(402213, 1048576)
    lower, upper = kinetic(lo, radial, axial), kinetic(hi, radial, axial)
    assert lower.high < 0 < upper.low
    print("broader width bracket", float(lo), float(hi), flush=True)
    report("broader lower-end kinetic gap", lower, 7)
    report("broader upper-end kinetic gap", upper, 7)

    upper_cost = (2*x_up*radial_wave_laplacian(19, 14, F(1, 2), interval(BROAD_WIDTH), upper=True)
                  + 2*x_ax*axial_wave_laplacian(interval(UPPER_AXIAL_WIDTH), upper=True))
    narrow_width = I("0.08785456568", "0.08785457276")
    narrow_cost = (x_b*radial_wave_laplacian(19, 14, F(1, 2), narrow_width)
                   + x_n*radial_wave_laplacian(801, 801, F(1), narrow_width))
    broad_cost = (radial*radial_wave_laplacian(19, 14, F(1, 2), interval(BROAD_WIDTH))
                  + axial*axial_wave_laplacian(Interval(lo, hi), upper=False))
    for name, cost in (("narrow", narrow_cost), ("broader", broad_cost)):
        report(name+" added Laplacian square", interval(4)/PI_INTERVAL*(cost+upper_cost), 2)


if __name__ == "__main__":
    main()
