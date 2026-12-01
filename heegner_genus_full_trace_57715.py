"""Evaluate the genus-character first-layer moments over the full class group."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from math import comb
from pathlib import Path
from subprocess import check_output
from time import sleep
import json

import heegner_cm_seed_57715 as cm
import heegner_genus_trace_57715 as genus
import heegner_level32_57715 as level
import heegner_transport_57715 as transport
from heegner_cm_seed_57715 import add, j_invariant, multiply, on_curve, p_torsion
from heegner_finite_layer_57715 import multiply as multiply_rational_residue, reduction_row
from heegner_genus_class_cover_57715 import path_cover
from heegner_genus_trace_57715 import (
    D, SPLIT_DATA, Isogeny, kernel_poly, ramified_classes,
    ramified_generators, ramified_sign, second_level_generators, split_generators,
)
from heegner_level32_57715 import Gaussian, ZERO, gaussian_square_roots, level32_path_coordinates
from heegner_transport_57715 import (
    Extension, cm_generators, e1_image, gaussian_power, integer, level32_chain,
)


ONE = Gaussian(1)

DETECTORS = {
    103: ((33, 29, 141), (2, 1), (2, 3, 13, 17), SPLIT_DATA, 3),
    467: ((1461, 1, 1), (2, 1), (2, 3, 13, 233), ((43, 3, 21), (79, 78, 51)), 6),
    883: ((864, 33, 22), (5, 1), (2, 3, 7, 13, 17),
          ((79, 13, 51), (239, 34, 201), (307, 34, 61)), 3),
    13103: ((113, 9, 9), (6, 1), (2, 3, 7, 13, 6551),
            ((67, 3, 61), (71, 7, 15), (257, 8, 27)), 3),
}


def configure_detector(ell):
    xi, radicand, factors, split_data, two_steps = DETECTORS[ell]
    assert ell % 4 == 3 and (ell + 1) % 169 != 0 and (ell + 1) % 13 == 0
    assert pow(D % ell, (ell - 1) // 2, ell) == ell - 1
    ci, cpi, cipi = xi
    assert ci * ci + ell * (cpi * cpi + cipi * cipi) == -D
    assert cpi % 2 == 1 and (ci + cipi) % 2 == 0
    for module in (level, cm, transport, genus):
        module.ELL = ell
    eta = Gaussian(*radicand)
    remaining = ell**2 - 1
    for q in factors:
        assert gaussian_power(eta, (ell**2 - 1) // q) != ONE
        while remaining % q == 0:
            remaining //= q
    assert remaining == 1
    transport.ETA = genus.ETA = eta
    transport.frobenius_terms.cache_clear()
    genus.XI = xi
    genus.BASE_CURVE = Gaussian(-1), ZERO
    return split_data, two_steps


def lift(c, like):
    if isinstance(like, Extension):
        return Extension.constant(c, len(like.coefficients))
    return c


@dataclass(frozen=True)
class TwoIsogeny:
    a: Gaussian
    b: Gaussian
    root: Gaussian

    def shifted(self):
        r = self.root
        first, second = Gaussian(3) * r, Gaussian(3) * r * r + self.a
        return first, second, ZERO - Gaussian(2) * first, first * first - Gaussian(4) * second

    def target(self):
        _, _, u, v = self.shifted()
        return v - u*u / Gaussian(3), Gaussian(2)*u*u*u / Gaussian(27) - u*v / Gaussian(3)

    def evaluate(self, x, y=None):
        first, second, u, _ = self.shifted()
        coord = x - lift(self.root, x)
        x_out = coord + lift(first + u / Gaussian(3), x) + lift(second, x) / coord
        if y is None:
            return x_out
        return x_out, y * (lift(ONE, x) - lift(second, x)/(coord*coord))


@dataclass
class MarkedCurve:
    model: tuple
    level: tuple
    at_two: tuple
    odd: dict
    vertical: tuple

    def step(self, ideal):
        q, b = ideal
        if q == 2:
            iso = TwoIsogeny(*self.model, self.at_two[0].base())
            at_two = tuple(iso.evaluate(x) for x in self.at_two[1:])
        else:
            iso = Isogeny(*self.model, kernel_poly(self.model[0], self.odd[ideal], q))
            at_two = ()
        model = iso.target()
        level = tuple(iso.evaluate(x) for x in self.level)
        odd = {key: iso.evaluate(*point) for key, point in self.odd.items() if key[0] != q}
        vertical = tuple(tuple(iso.evaluate(*point) for point in chain)
                         for chain in self.vertical)
        return MarkedCurve(model, level, at_two, odd, vertical)


def genus_seed(root, split_data, two_steps, root_mod_13=4):
    order = 2**max(5, two_steps)
    markings = {r % 32: point for r, point in cm_generators(D, genus.XI, order)}
    degree = len(markings[root][0].coefficients)
    a = integer(-1, degree)
    xs = [multiply(a, (order // 32) * 2**j, markings[root])[0] for j in range(5)]
    level_degree = next(d for d in range(1, degree + 1) if pow(-genus.ELL, d, 32) == 1)
    stride = degree // level_degree
    assert all(all(c == ZERO for j, c in enumerate(x.coefficients) if j % stride) for x in xs)
    level_structure = tuple(Extension(x.coefficients[::stride]) for x in xs)
    other = markings[33 - root]
    at_two = tuple(multiply(a, order // 2**j, other)[0] for j in range(1, two_steps + 1))
    verify_thermal_state()
    odd = {(q, q): point for q, point in ramified_generators().items()}
    for q, degree, b in split_data:
        verify_thermal_state()
        odd.update({(q, r): point for r, point in split_generators(q, degree, b).items()})
    verify_thermal_state()
    vertical = tuple((top, lower, tuple(c.base() for c in wild))
                     for top, lower, wild in second_level_generators(root_mod_13))
    return MarkedCurve(genus.BASE_CURVE, level_structure, at_two, odd, vertical)


def order13_coordinates():
    a, b = genus.BASE_CURVE
    first = next(p_torsion(a, b))
    first_line = {multiply(a, j, first) for j in range(13)}
    second = next(point for point in p_torsion(a, b) if point not in first_line)
    table = {add(a, multiply(a, j, first), multiply(a, k, second)): (j, k)
             for j in range(13) for k in range(13)}
    assert len(table) == 169
    return table


class LevelGraph:
    """Reuse the residue-field maps for identical cyclic isogenies."""

    def __init__(self):
        self.coordinates = order13_coordinates()
        self.models, self.markings, self.kernels = {}, {}, {}
        coprime_part = level.ELL**2 - 1
        while coprime_part % 3 == 0:
            coprime_part //= 3
        self.inverse_cube = pow(3, -1, coprime_part)
        third_sylow = gaussian_power(transport.ETA, coprime_part)
        self.cube_corrections = {}
        for j in range((level.ELL**2 - 1) // coprime_part):
            element = gaussian_power(third_sylow, j)
            self.cube_corrections[gaussian_power(element, 3)] = element

    @cache
    def normalize(self, model):
        a, b = model
        j = j_invariant(a, b)
        if j not in self.models:
            self.models[j] = model
        A, B = self.models[j]
        if model == (A, B):
            return model, ONE
        if a == ZERO:
            ratio = B / b
            scale = gaussian_power(ratio, self.inverse_cube)
            scale *= self.cube_corrections[ratio / gaussian_power(scale, 3)]
        elif b == ZERO:
            scale = gaussian_square_roots(A / a)[0]
        else:
            scale = (B / b) / (A / a)
        assert a*scale*scale == A and b*scale*scale*scale == B
        return (A, B), scale

    @cache
    def mark(self, model, xs):
        normalized, scale = self.normalize(model)
        normalized_x = tuple(x * lift(scale, x) for x in xs)
        key = normalized, level32_chain(normalized[0], normalized_x)
        self.markings.setdefault(key, normalized_x)
        return key, scale

    @staticmethod
    @cache
    def kernel_at_scale(kernel, scale):
        if scale == ONE:
            return kernel
        return tuple(c * gaussian_power(scale, len(kernel) - 1 - n)
                     for n, c in enumerate(kernel))

    def vertical_kernel(self, raw_a, normalized, scale, generator):
        key = normalized, generator[0] * scale
        if key not in self.kernels:
            raw = kernel_poly(raw_a, generator, 13)
            kernel = self.kernel_at_scale(raw, scale)
            point = generator
            for _ in range(6):
                self.kernels[normalized, point[0] * scale] = kernel
                point = add(raw_a, point, generator)
        return self.kernels[key]

    @cache
    def advance(self, source, kernel):
        a, b = source[0]
        iso = Isogeny(a, b, kernel)
        xs = tuple(iso.evaluate(x) for x in self.markings[source])
        return iso.target(), xs

    @cache
    def final_image(self, source, kernel):
        model, xs = self.advance(source, kernel)
        _, signed_roots = level32_chain(model[0], xs)
        return self.coordinates[e1_image(*level32_path_coordinates(signed_roots))]

    def vertical_trace(self, curve, sign, offset):
        a, b = curve.model
        source, scale = self.mark(curve.model, curve.level)
        sums = [[0, 0] for _ in range(4)]
        first_kernels = set()
        for top, lower, wild in curve.vertical:
            kernel = self.vertical_kernel(a, source[0], scale, lower)
            first_kernels.add(kernel)
            first = Isogeny(a, b, self.kernel_at_scale(kernel, ONE / scale))
            model = first.target()
            normal_model, xs = self.advance(source, kernel)
            middle, middle_scale = self.mark(normal_model, xs)
            second, direction = (
                tuple(c.base() for c in first.evaluate(*top)), first.evaluate(*wild)
            )
            assert on_curve(*model, second) and on_curve(*model, direction)
            # Normalization is unique generically. At j=0 or 1728 the normalized
            # map from the raw first curve must use the same isomorphism as its mark.
            actual_to_normal = scale * middle_scale
            assert model[0] * actual_to_normal * actual_to_normal == middle[0][0]
            assert model[1] * gaussian_power(actual_to_normal, 3) == middle[0][1]
            gen = second
            second_kernels = set()
            for exponent in range(13):
                kernel = self.vertical_kernel(model[0], middle[0], actual_to_normal, gen)
                second_kernels.add(kernel)
                u, v = self.final_image(middle, kernel)
                label = (exponent + offset) % 13
                for k, total in enumerate(sums):
                    weight = sign * comb(label, k)
                    total[0] += weight * u
                    total[1] += weight * v
                gen = add(model[0], gen, direction)
            assert len(second_kernels) == 13
        assert len(first_kernels) == 12
        return sums


def verify_thermal_state():
    result = check_output(["osascript", "-l", "JavaScript", "-e",
                           'ObjC.import("Foundation"); $.NSProcessInfo.processInfo.thermalState'],
                          text=True).strip()
    if result != "0":
        raise SystemExit(f"Stopped before the next batch because macOS thermal state is {result}.")


def cubic_reduction_log(point, ell):
    """Transport to E_57715 and remove the ordinary cubic scaling, up to sign."""
    if point is None:
        return 0
    x, y = point
    assert x.imag == y.imag == 0
    twist_root = next(t for t in range(1, ell) if (t*t + 57715) % ell == 0)
    square = twist_root * twist_root % ell
    point_on_twist = square * x.real % ell, square * twist_root * y.real % ell
    generator, _ = reduction_row(13, ell)
    logarithm = next(j for j in range(13)
                     if multiply_rational_residue(j, generator, ell) == point_on_twist)
    return -pow(6, -2, 13) * logarithm % 13


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=int, choices=(8, 25), default=25)
    parser.add_argument("--ell", type=int, choices=tuple(DETECTORS), default=103)
    parser.add_argument("--limit", type=int, default=41)
    parser.add_argument("--state", type=Path)
    parser.add_argument("--cooldown", type=float, default=1.0)
    args = parser.parse_args()
    previous = {}
    if args.state and args.state.exists():
        saved = json.loads(args.state.read_text())
        assert saved["root"] == args.root
        assert saved.get("ell", 103) == args.ell
        previous = saved["cosets"]

    verify_thermal_state()
    split_data, two_steps = configure_detector(args.ell)
    cover = path_cover(conjugate_two=args.root == 8, split_data=split_data,
                       two_steps=two_steps)[0]
    subgroup = tuple(ramified_classes())
    graph = LevelGraph()
    targets = [(index, path_data) for index, (_, path_data) in
               enumerate(sorted(cover.items())[:args.limit]) if str(index) not in previous]
    states = {(): genus_seed(args.root, split_data, two_steps)} if targets else {}

    def at_path(path):
        if path not in states:
            states[path] = at_path(path[:-1]).step(path[-1])
        return states[path]

    for index, (path, sign, offset) in targets:
        verify_thermal_state()
        totals = [[0, 0] for _ in range(4)]
        horizontal = at_path(path)
        ramified_states = {(): MarkedCurve(horizontal.model, horizontal.level, (),
                                           {key: point for key, point in horizontal.odd.items()
                                            if key[0] in genus.RAMIFIED_PRIMES}, horizontal.vertical)}
        for primes in subgroup:
            if primes:
                q = primes[-1]
                ramified_states[primes] = ramified_states[primes[:-1]].step((q, q))
            contribution = graph.vertical_trace(ramified_states[primes],
                                                sign * ramified_sign(primes), offset)
            for moment, increment in zip(totals, contribution):
                for j in range(2):
                    moment[j] = (moment[j] + increment[j]) % 13
        previous[str(index)] = totals
        print(f"coset {index + 1}/41, moments {totals}", flush=True)
        if args.state:
            temporary = args.state.with_suffix(".tmp")
            temporary.write_text(json.dumps({"ell": args.ell, "root": args.root, "cosets": previous}))
            temporary.replace(args.state)
        sleep(args.cooldown)
    totals = [[sum(entry[k][j] for entry in previous.values()) % 13 for j in range(2)]
              for k in range(4)]
    inverse = {value: point for point, value in graph.coordinates.items()}
    images = [inverse[tuple(moment)] for moment in totals]
    print(f"{len(previous)} cosets, moments {totals}, E1 images {images}")
    if len(previous) == len(cover):
        assert images[:3] == [None] * 3
        print(f"Genus Heegner cubic reduction log modulo 13, up to sign: "
              f"{cubic_reduction_log(images[3], args.ell)}")


if __name__ == "__main__":
    main()
