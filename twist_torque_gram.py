"""Enclose the two mean-torque Gram forms for a rigid order-seven checkpoint."""

import argparse
from fractions import Fraction
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report
from exact_profile_quadrature_nodes import (
    PI,
    UNIT,
    add,
    angular_nodes,
    mul,
    radial_nodes,
    scaled,
)
from full_profile_residual import (
    ZERO,
    conjugate,
    add as polyadd,
    derivative,
    shift,
    times,
)
from interval_enstrophy_quadrature import (
    ZERO as Z,
    evaluate_fields,
    field_groups,
    powers,
    reciprocal,
)
from trace_profile_fit import read_checkpoint


def degrees(group, parity, wave_coefficients):
    radial = []
    angular = []
    for (m, _), vector in group.items():
        for i, pair in enumerate(vector):
            if i == 1:
                continue
            for poly in pair:
                for b, k, j in poly:
                    expected = (m + (i == 0)) % 2 if wave_coefficients else int(i == 2)
                    if (
                        min(k, j) < 0
                        or (2 * b - k - j) % 2 != parity
                        or k % 2 != expected
                    ):
                        raise ArithmeticError("incompatible Gram degree or parity")
                    radial.append(int(2 * b))
                    angular.append(k + j)
    return max(radial), max(angular)


def torque_gram(velocity, cylindrical_weight=False):
    if any(m != 7 * n for m, n in velocity):
        raise ValueError("expected a rigid order-seven checkpoint")
    if any(velocity.get((-m, -n)) != conjugate(v) for (m, n), v in velocity.items()):
        raise ValueError("conjugate pairs must be exact")
    waves = {
        index: (wave[0], ZERO, wave[2])
        for index, wave in velocity.items()
        if index[0] > 0
    }
    swirl = velocity[0, 0][1]
    fr, fz = (derivative(swirl, 0, axis)[0] for axis in ("radial", "vertical"))
    tests = {}
    for k in (3, 8):
        tr = polyadd(
            shift(fr, exponent=k),
            times(-1, shift(swirl[0], exponent=k, r_power=-1)),
            times(-2 * k, shift(swirl[0], exponent=k + 1, r_power=1)),
        )
        tz = polyadd(
            shift(fz, exponent=k),
            times(-2 * k, shift(swirl[0], exponent=k + 1, z_power=1)),
        )
        tests[k, k] = ((tr, {}), ZERO, (tz, {}))

    wr, wa = degrees(waves, 1, True)
    tr, ta = degrees(tests, 0, False)
    rd, ad = 2 * (wr + tr) - 4, 2 * (wa + ta) + 2 * cylindrical_weight
    nr, na = 2 * ((rd + 4) // 4), ad
    print("exact Gram degrees and node counts", rd, ad, nr, na, flush=True)
    groups = tuple(field_groups(g, 1) for g in (waves, tests))
    keys = {
        key
        for g in groups
        for vector in g.values()
        for pair in vector
        for poly in pair
        for key in poly
    }
    radial_exponent = max(
        exponent
        for g in groups
        for vector in g.values()
        for pair in vector
        for poly in pair
        for coefficients in poly.values()
        for exponent, _ in coefficients
    )
    angular = {key: [] for key in keys}
    angular_weights = []
    angular_scale = scaled(reciprocal(PI), 4)
    for mu, sine, weight in angular_nodes(na):
        powers_mu = powers(mu, max(j for _, j in keys))
        powers_sine = powers(sine, max(k for k, _ in keys))
        for k, j in keys:
            angular[k, j].append(mul(powers_mu[j], powers_sine[k]))
        angular_weights.append(mul(weight, angular_scale))
        if cylindrical_weight:
            angular_weights[-1] = mul(angular_weights[-1], mul(sine, sine))
    result = [Z, Z, Z]
    for i, (u, sine, weight) in enumerate(radial_nodes(nr), start=1):
        pu = powers(u, radial_exponent)
        ps = powers(sine, max(k + j for k, j in keys))
        wave, test = [evaluate_fields(g, pu, ps, angular) for g in groups]
        shell = [Z, Z, Z]
        for index in waves:
            vector = wave[index]
            for l, mass in enumerate(angular_weights):
                for part in range(2):
                    dot = [
                        add(
                            mul(vector[0][part][l], test[k, k][0][0][l]),
                            mul(vector[2][part][l], test[k, k][2][0][l]),
                        )
                        for k in (3, 8)
                    ]
                    for j, (x, y) in enumerate(((0, 0), (0, 1), (1, 1))):
                        shell[j] = add(shell[j], mul(mass, mul(dot[x], dot[y])))
        if cylindrical_weight:
            weight = mul(weight, mul(mul(sine, sine), reciprocal(mul(u, u))))
        result = [add(a, mul(weight, b)) for a, b in zip(result, shell)]
        if not i % 8:
            print("radial nodes", i, "of", nr // 2, flush=True)
    return tuple(Interval(Fraction(lo, UNIT), Fraction(hi, UNIT)) for lo, hi in result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument(
        "--cylindrical-weight",
        action="store_true",
        help="include another factor of r squared",
    )
    args = parser.parse_args()
    gram = torque_gram(read_checkpoint(args.checkpoint), args.cylindrical_weight)
    for k, item in zip(("G33", "G38", "G88"), gram):
        report(k, item, 17)


if __name__ == "__main__":
    main()
