"""Compute the conductor-5 genus branch over Q(sqrt(-11543)) at p=13."""

from argparse import ArgumentParser
from itertools import product
import json
from math import isqrt
from pathlib import Path
from random import Random
from time import sleep

import heegner_cross_heights_57715 as ideals
import heegner_genus_full_trace_57715 as trace
from heegner_genus_full_trace_57715 import Gaussian, genus, transport
from heegner_trace_intersection_57715 import class_number


D = -11543
CLASS_NUMBER = 100
RAMIFIED = (7, 17)
PRIMES = (3, 19)
DETECTORS = {
    103: ((25, 5, 9), (2, 1), (2, 3, 13, 17)),
    467: ((103, 1, 1), (2, 1), (2, 3, 13, 233)),
    883: ((8, 3, 2), (5, 1), (2, 3, 7, 13, 17)),
    10867: ((26, 1, 0), (8, 1), (2, 3, 11, 13, 19, 1811)),
}
REDUCTION_ROWS = {
    103: (1, 9, 5, 2),
    467: (1, 0, 1, 12),
    883: (1, 9, 1, 9),
    10867: (1, 8, 3, 9),
}


def configure(ell):
    seed, radicand, factors = DETECTORS[ell]
    assert all(ell % q for q in range(3, isqrt(ell) + 1, 2))
    assert pow(-57715 % ell, (ell - 1) // 2, ell) == 1
    assert pow(5, (ell - 1) // 2, ell) == ell - 1
    assert trace.reduction_row(13, ell)[1] == REDUCTION_ROWS[ell]
    split_data = []
    for q in PRIMES:
        degree = next(j for j in range(2, 2*q) if pow(-ell, j, q) == 1)
        root = next(b for b in range(1, q, 2) if (b*b - D) % (4*q) == 0)
        split_data.append((q, degree, root))
    trace.D = genus.D = ideals.DISCRIMINANT = D
    genus.RAMIFIED_PRIMES = RAMIFIED
    ideals.FIELD_CONSTANT = (D - 1) // 4
    ideals.CLASS_NUMBER = CLASS_NUMBER
    trace.DETECTORS[ell] = seed, radicand, factors, tuple(split_data), 2
    return trace.configure_detector(ell)


def class_cover(mark):
    assert class_number(D) == CLASS_NUMBER
    reducer = ideals.Residues(13, 1, 2)

    def multiply(a, b):
        return reducer.reduce(ideals.multiply_ideals(a, b))[0]

    assert all(multiply((q, q), (q, q)) == (1, 1) for q in RAMIFIED)
    subgroup = ((), (7,), (17,), RAMIFIED)
    representatives = ((1, 1), (7, 7), (17, 17), multiply((7, 7), (17, 17)))
    assert len(set(representatives)) == len(subgroup)
    two = (2, 3 if mark == 10 else 1)
    pairs = [tuple((q, root) for root in range(1, 2*q, 2) if (root*root - D) % (4*q) == 0)
             for q in PRIMES]
    candidates, offsets = {}, {}
    for ideal in (two, *(a for pair in pairs for a in pair)):
        valuation, unit = reducer.principalization(ideal)
        assert valuation == 0
        fermat = (pow(unit, 12, 169) - 1) // 13
        offsets[ideal] = fermat * pow(CLASS_NUMBER * 12 * 2, -1, 13) % 13
    for j, *tail in product(range(3), *((None, *pair) for pair in pairs)):
        path = (two,) * j + tuple(a for a in tail if a is not None)
        representative = (1, 1)
        for ideal in path:
            representative = multiply(representative, ideal)
        key = min(multiply(representative, a) for a in representatives)
        if key not in candidates or (len(path), path) < (len(candidates[key]), candidates[key]):
            candidates[key] = path
    assert len(candidates) * len(subgroup) == CLASS_NUMBER
    return [(path, sum(offsets[a] for a in path) % 13)
            for _, path in sorted(candidates.items())], subgroup


def quadratic_sign(q):
    if q == 2:
        return -1
    return 1 if q % 5 in (1, 4) else -1


def conductor_five_kernels(ell):
    # Squared Frobenius is [-ell]. It is scalar of order four modulo five.
    assert pow(-ell, 2, 5) == 4
    degree = 4
    exponent = (-ell)**degree - 1
    assert exponent % 25 != 0
    a = transport.integer(-1, degree)
    rng = Random(11543)
    for _ in range(20):
        x = transport.Extension(tuple(Gaussian(rng.randrange(ell), rng.randrange(ell))
                                      for _ in range(degree)))
        y = transport.square_root(x*x*x-x)
        if y is None:
            continue
        point = trace.multiply(a, exponent // 5, (x, y))
        if point is not None:
            break
    else:
        raise ValueError("Could not find a point of order five")
    assert trace.multiply(a, 5, point) is None
    # 2 + sqrt(D) has nonsquare norm modulo five and acts transitively on the six lines.
    assert ((4 - D) % 5)**2 % 5 == 4
    matrix = tuple(c % 5 for c in genus.XI)
    points, lines = {}, set()
    for j in range(6):
        points[(5, j)] = point
        lines.add(trace.kernel_poly(Gaussian(-1), point, 5))
        point = trace.add(a, trace.multiply(a, 2, point), transport.xi_action(point, matrix))
    assert len(lines) == 6
    return points


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--ell", type=int, choices=tuple(DETECTORS), default=103)
    parser.add_argument("--root", type=int, choices=(10, 23), default=23)
    parser.add_argument("--limit", type=int, default=25)
    parser.add_argument("--state", type=Path)
    parser.add_argument("--cooldown", type=float, default=1.0)
    args = parser.parse_args()
    trace.verify_thermal_state()
    split_data, steps = configure(args.ell)
    cover, subgroup = class_cover(args.root)
    previous = {}
    if args.state and args.state.exists():
        saved = json.loads(args.state.read_text())
        assert (saved["ell"], saved["root"]) == (args.ell, args.root)
        previous = saved["cosets"]
    todo = [(j, path, offset) for j, (path, offset) in enumerate(cover[:args.limit])
            if str(j) not in previous]
    graph, states = trace.LevelGraph(), {}
    if todo:
        seed = trace.genus_seed(args.root, split_data, steps, root_mod_13=1)
        seed.odd.update(conductor_five_kernels(args.ell))
        states[()] = seed
        print(f"Initialized six conductor-five kernels at {args.ell}.", flush=True)

    def at_path(path):
        if path not in states:
            states[path] = at_path(path[:-1]).step(path[-1])
        return states[path]

    for j, path, offset in todo:
        trace.verify_thermal_state()
        sums = [[0, 0] for _ in range(4)]
        ramified = {(): at_path(path)}
        for ramified_path in subgroup:
            if ramified_path:
                ramified[ramified_path] = ramified[ramified_path[:-1]].step(
                    (ramified_path[-1], ramified_path[-1]))
            sign = 1
            for q in [*(q for q, _ in path), *ramified_path]:
                sign *= quadratic_sign(q)
            trace.verify_thermal_state()
            for i in range(6):
                target = ramified[ramified_path].step((5, i))
                contribution = graph.vertical_trace(target, sign * (-1)**i, offset)
                for total, pair in zip(sums, contribution, strict=True):
                    total[0] = (total[0] + pair[0]) % 13
                    total[1] = (total[1] + pair[1]) % 13
        previous[str(j)] = sums
        print(f"Coset {j + 1}/{len(cover)}, moments {sums}", flush=True)
        if args.state:
            temporary = args.state.with_suffix(".tmp")
            temporary.write_text(json.dumps({"ell": args.ell, "root": args.root, "cosets": previous}))
            temporary.replace(args.state)
        sleep(args.cooldown)
    inverse = {value: point for point, value in graph.coordinates.items()}
    totals = [tuple(sum(entry[k][j] for entry in previous.values()) % 13 for j in range(2))
              for k in range(4)]
    images = [inverse[moment] for moment in totals]
    print(f"{len(previous)} cosets, moments {totals}, E1 images {images}")
    if len(previous) == len(cover):
        assert images[:3] == [None] * 3
        print(f"Cubic reduction log modulo 13 up to sign: "
              f"{trace.cubic_reduction_log(images[3], args.ell)}")


if __name__ == "__main__":
    main()
