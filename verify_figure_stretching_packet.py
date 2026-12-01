"""Certify a compact positive enstrophy direction for the figure-based trial."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from sys import argv

from exact_mean_swirl_balance import report
from exact_profile_quadrature_nodes import PI, UNIT, add, enclosing, mul, neg, scaled, sqrt_interval
from corrected_axisymmetric_seed import Interval
from full_profile_residual import derivative
from fundamental_wave_fit import gauss_legendre_grid
from interval_enstrophy_quadrature import powers, reciprocal
from trace_profile_fit import read_checkpoint


ZERO = (0, 0)
ORDER = 19
AMPLITUDE = 40
LENGTH = F("440.6444141")
ENVELOPE = [F((-1)**(j // 2) * comb(4, j // 2) if j % 2 == 0 else 0) for j in range(9)]


def isum(values):
    out = ZERO
    for x in values:
        out = add(out, x)
    return out


def cadd(a, b):
    return add(a[0], b[0]), add(a[1], b[1])


def csum(values):
    out = ZERO, ZERO
    for x in values:
        out = cadd(out, x)
    return out


def cneg(a):
    return neg(a[0]), neg(a[1])


def cscale(a, n):
    return mul(a[0], n), mul(a[1], n)


def cmul(a, b):
    return add(mul(a[0], b[0]), neg(mul(a[1], b[1]))), add(mul(a[0], b[1]), mul(a[1], b[0]))


def real_pair(a, b):
    return add(mul(a[0], b[0]), mul(a[1], b[1]))


def poly_value(coeffs, x):
    out = ZERO
    for c in reversed(coeffs):
        out = add(mul(out, x), c)
    return out


def legendre_pair(x, n):
    prev, value = enclosing(1), x
    for k in range(1, n):
        prev, value = value, scaled(add(scaled(mul(x, value), 2*k+1), scaled(prev, -k)), 1, k+1)
    return prev, value


def positive_gauss_nodes(n):
    def sign(x):
        _, v = legendre_pair(enclosing(x), n)
        return 1 if v[0] > 0 else -1 if v[1] < 0 else 0

    nodes = []
    for approximation, _ in gauss_legendre_grid(n):
        if approximation == 0:
            assert n % 2
            node = enclosing(0)
        else:
            center = F(approximation)
            lo, hi = center-F(1, 10**9), center+F(1, 10**9)
            left, right = sign(lo), sign(hi)
            assert -1 < lo < hi < 1 and left*right == -1
            for _ in range(155):
                mid = (lo+hi)/2
                current = sign(mid)
                if not current:
                    break  # The previously checked bracket remains valid.
                if current == left:
                    lo = mid
                else:
                    hi = mid
            node = enclosing(lo)[0], enclosing(hi)[1]

        prev, _ = legendre_pair(node, n)
        factor = add(enclosing(1), neg(mul(node, node)))
        weight = mul(scaled(factor, 2), reciprocal(scaled(mul(prev, prev), n*n)))
        assert weight[0] > 0
        nodes.append((node, weight))

    # A degree-n polynomial with n distinct certified roots has exactly these roots.
    assert all(a[0][1] < b[0][0] for a, b in zip(nodes, nodes[1:]))
    return nodes


def packet_polynomials(width, frequency):
    out = []
    for j in range(4):
        re, im = [F(0)] * 9, [F(0)] * 9
        for k in range(j + 1):
            diff = j - k
            phase = frequency**diff * (-1)**(diff // 2)
            coeffs = im if diff % 2 else re
            for d in range(k, 9):
                coeffs[d - k] += comb(j, k) * phase * prod(range(d - k + 1, d + 1)) * ENVELOPE[d] / width**k
        out.append((re, im))
    return out


def differentiated(terms, radial):
    out = []
    for c, imag, p, i, j in terms:
        if radial and p:
            out.append((c * p, imag, p - 1, i, j))
        out.append((c, imag, p, i + int(radial), j + int(not radial)))
    return out


def angular(vec):
    turn = (cneg(vec[1]), vec[0], (ZERO, ZERO))
    return tuple(cadd(cscale((neg(v[1]), v[0]), enclosing(ORDER)), w) for v, w in zip(vec, turn))


def vorticity(grads):
    r, t, z = grads
    return cadd(t[2], cneg(z[1])), cadd(z[0], cneg(r[2])), cadd(r[1], cneg(t[0]))


def packet_fields(expressions, rf, zf, ri):
    reciprocal_powers = powers(ri, 3)

    def value(terms):
        return csum(cscale(cmul((ZERO, c) if imag else (c, ZERO), cmul(rf[i], zf[j])), reciprocal_powers[-p])
                    for c, imag, p, i, j in terms)

    v, vr, vz, vrr, vzz = (tuple(value(terms) for terms in vec) for vec in expressions)
    a = angular(v)
    grad = vr, tuple(cscale(v, ri) for v in a), vz
    lap = tuple(csum((rr, cscale(r, ri), zz, cscale(at, reciprocal_powers[2])))
                for rr, r, zz, at in zip(vrr, vr, vzz, angular(a)))
    return v, grad, lap


def radial_mean_row(polys, r):
    rpow = powers(r, 28)

    def separate(terms):
        groups = defaultdict(lambda: ZERO)
        for b, k, j, c in terms:
            groups[b, j] = add(groups[b, j], mul(c, rpow[k]))
        return groups

    return tuple(tuple(separate(terms) for terms in vec) for vec in polys)


def mean_gradients(polys, r, z, ri):
    q = add((UNIT, UNIT), add(mul(r, r), mul(z, z)))
    u = powers(sqrt_interval(reciprocal(q)), 32)
    zpow = powers(z, 28)

    def value(terms):
        return isum(mul(c, mul(u[b], zpow[j])) for (b, j), c in terms.items())

    v, vr, vz = (tuple(value(terms) for terms in vec) for vec in polys)
    vt = (neg(mul(v[1], ri)), mul(v[0], ri), ZERO)
    return tuple(tuple((x, ZERO) for x in col) for col in (vr, vt, vz))


def action(matrix, vector):
    return tuple(csum(cmul(x, y) for x, y in zip(row, vector)) for row in zip(*matrix))


def inner(a, b):
    return isum(real_pair(x, y) for x, y in zip(a, b))


def integrands(packet, mean, r):
    v, gradients, lap = packet
    w, omega = vorticity(gradients), vorticity(mean)
    conjugate_w = tuple((x, neg(y)) for x, y in w)
    production = isum((inner(action(mean, w), w), inner(action(gradients, omega), w),
                       inner(action(gradients, conjugate_w), omega)))
    e, d, d2 = inner(v, v), inner(w, w), inner(lap, lap)
    kinetic = add(scaled(d, 4), neg(mul(enclosing(LENGTH), e)))
    enstrophy = isum((scaled(production, AMPLITUDE), neg(d2), neg(mul(enclosing(LENGTH / 4), d))))
    return mul(r, kinetic), mul(r, enstrophy)


def analytic_majorants(wave, packet_r, packet_z, mean, center, halfwidth, semimajor):
    # Bounds hold on the complex polydisk and for both reflected coefficient sets.
    r0, z0 = center
    hr, hz = halfwidth
    rho_r, rho_z = hr*semimajor, hz*semimajor
    rmax, zmax = r0 + rho_r, z0 + rho_z
    rmin = r0 - rho_r
    assert rmin > 0 and 1 - rho_r**2 - rho_z**2 > F(1, 2)
    # Re(1+r^2+z^2)>1/2, so each half power in its reciprocal has modulus below 2.
    fit = max(sum(abs(c) * 2**int(2*b) * rmax**k * zmax**j for (b, k, j), c in p.items())
              for vec in mean for p in vec)
    g = fit * max(1, 1/rmin)

    def factor_bound(poly, normalized_radius):
        return [sum((abs(a) + abs(b)) * normalized_radius**k for k, (a, b) in enumerate(zip(re, im)))
                for re, im in poly]

    rf, zf = factor_bound(packet_r, semimajor), factor_bound(packet_z, semimajor)
    v, vr, vz, rr, zz = (
        max(sum(abs(c) * rmin**p * rf[i] * zf[j] for c, _, p, i, j in terms) for terms in vec)
        for vec in wave
    )
    grad = max(vr, vz, (ORDER + 1) * v / rmin)
    lap = rr + vr/rmin + zz + (ORDER + 1)**2 * v/rmin**2
    e, d, d2 = 3*v**2, 12*grad**2, 3*lap**2
    production = 108*g*grad**2
    return rmax * (4*d + LENGTH*e), rmax * (AMPLITUDE*production + d2 + LENGTH*d/4)


def certify(name):
    if name == "lower":
        r0, z0, hr, hz = F("0.43"), F("0.19"), F("0.17"), F("0.18")
        cr, ct, cz = (F(x, 10**6) for x in (-116782, -541582, -832497))
        kr, kz = F(0), F(0)
        assert cr*cz > 0  # The two factors determining the mixed stress have opposite signs.
    elif name == "upper":
        r0, z0, hr, hz = F("0.42"), F("0.55"), F("0.16"), F("0.19")
        cr, ct, cz = (F(x, 10**6) for x in (708026, 251137, -660023))
        kr, kz = (-ORDER * ct * c / (r0 * (cr**2 + cz**2)) for c in (cr, cz))
        assert cz < 0 < ct and 0 < kz and kr < 0 < cr  # Both factors are negative.
    else:
        raise ValueError("choose lower or upper")
    assert 0 < z0-hz and z0+hz < F(3, 4)

    mean = read_checkpoint(Path(__file__).with_name("published-plot-enstrophy-half-step.json"))[0, 0]
    assert all(not p[1] for p in mean)
    polys = tuple(tuple(p[0] for p in vec) for vec in (mean, *(tuple(derivative(p, 0, a) for p in mean)
                                                             for a in ("radial", "vertical"))))
    assert all(0 <= 2*b <= 32 and (2*b).denominator == 1 and 0 <= k <= 28 and 0 <= j <= 28
               for vec in polys for p in vec for b, k, j in p)
    mean_evaluable = tuple(tuple([(int(2*b), k, j, enclosing(c)) for (b, k, j), c in p.items()]
                                 for p in vec) for vec in polys)

    # Cylindrical curl of the potential, with its spatial phase factored out.
    v = ([(ORDER*cz, True, -1, 0, 0), (-ct, False, 0, 0, 1)],
         [(cr, False, 0, 0, 1), (-cz, False, 0, 1, 0)],
         [(ct, False, 0, 1, 0), (ct, False, -1, 0, 0), (-ORDER*cr, True, -1, 0, 0)])
    vr, vz = (tuple(differentiated(terms, rad) for terms in v) for rad in (True, False))
    rr, zz = (tuple(differentiated(terms, rad) for terms in vec)
              for vec, rad in ((vr, True), (vz, False)))
    wave = (v, vr, vz, rr, zz)
    wave_evaluable = tuple(tuple([(enclosing(c), imag, p, i, j) for c, imag, p, i, j in terms]
                                 for terms in vec) for vec in wave)
    packet_r, packet_z = packet_polynomials(hr, kr), packet_polynomials(hz, kz)
    ellipse = F(9, 2)
    semimajor = (ellipse + 1/ellipse)/2
    bounds = analytic_majorants(wave, packet_r, packet_z, polys, (r0, z0), (hr, hz), semimajor)

    def error(n, majorant):
        # Apply Cauchy to the Laurent series after t=(w+w^-1)/2 in each
        # variable. Group the sign pairs to bound a Chebyshev coefficient by
        # 4*majorant*ellipse^(-k-l). Each Chebyshev factor is bounded by one
        # on the real segment. The integral and positive cubature both have
        # norm 4*HR*HZ and agree on degree at most n in each direction.
        a = 1 / ellipse
        tail = 8*a**(n+1) / (1-a)**2
        return 8*hr*hz * majorant * tail

    count = next(j for j in range(10, 81) if error(2*j-1, bounds[0]) < 100 and error(2*j-1, bounds[1]) < 100000)
    degree = 2*count-1
    print("certifying", name, "packet with", count, "nodes per direction", flush=True)
    nodes = positive_gauss_nodes(count)

    def grid(poly, center, halfwidth):
        enc = [(list(map(enclosing, re)), list(map(enclosing, im))) for re, im in poly]
        return [(add(enclosing(center), mul(enclosing(halfwidth), node)), weight,
                 [(poly_value(re, node), poly_value(im, node)) for re, im in enc]) for node, weight in nodes]

    rgrid = grid(packet_r, r0, hr)
    zgrid = grid(packet_z, z0, hz)
    sums = [ZERO, ZERO]
    for row, (r, rw, rf) in enumerate(rgrid, 1):
        ri = reciprocal(r)
        mean_row = radial_mean_row(mean_evaluable, r)
        for z, zw, zf in zgrid:
            weight = mul(rw, zw)
            p = packet_fields(wave_evaluable, rf, zf, ri)
            g = mean_gradients(mean_row, r, z, ri)
            for j, value in enumerate(integrands(p, g, r)):
                sums[j] = add(sums[j], mul(weight, value))
        if row % 8 == 0:
            print("completed radial row", row, flush=True)

    normalization = scaled(reciprocal(PI), 4)
    for label, raw, majorant in zip(("kinetic direction", "enstrophy direction"), sums, bounds):
        err = enclosing(error(degree, majorant))[1]
        integral = mul(raw, enclosing(hr*hz))
        L, U = mul((integral[0]-err, integral[1]+err), normalization)
        report(label, Interval(F(L, UNIT), F(U, UNIT)), 4)
        assert L > 0


if __name__ == "__main__":
    for name in argv[1:] or ("lower", "upper"):
        certify(name)
