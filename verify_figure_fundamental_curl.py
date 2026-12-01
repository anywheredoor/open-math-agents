"""Exclude rescaling a fixed figure-based fundamental momentum mode."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from pathlib import Path

from full_profile_residual import ZERO as ZERO_MODE
from full_profile_residual import curl, derivative, divergence
from trace_profile_fit import read_checkpoint


SPATIAL_CHIRP = F(349, 20)
ZERO = (F(0), F(0))


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(t, a):
    return t*a[0], t*a[1]


def itimes(t, a):
    return -t*a[1], t*a[0]


def multiply(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def csum(values):
    total = ZERO
    for value in values:
        total = add(total, value)
    return total


def angular(v, m):
    return tuple(add(itimes(m, a), b) for a, b in zip(v, (scale(-1, v[1]), v[0], ZERO)))


def fields_at(modes, r, z, root):
    assert root**2 == 1+r*r+z*z

    @cache
    def monomial(b, k, j):
        assert (2*b).denominator == 1
        return root**(-int(2*b))*r**k*z**j

    def evaluate(vector):
        return tuple(tuple(sum(c*monomial(b, k, j) for (b, k, j), c in p.items()) for p in pair)
                     for pair in vector)

    def differentials(vector, index):
        m, n = index
        rad, vert = tuple(tuple(derivative(p, n, axis, SPATIAL_CHIRP) for p in vector)
                          for axis in ("radial", "vertical"))
        val, dr, dz = map(evaluate, (vector, rad, vert))
        dt = tuple(scale(1/r, a) for a in angular(val, m))
        return val, (dr, dt, dz), (rad, vert)

    velocities, vorticities = {}, {}
    mean = modes[0, 0]
    sectors = [(19*j, j) for j in (-3, -2, -1, 1, 2, 3)]
    profiles = {index: (index, modes[index]) for index in sectors}
    profiles["meridional"] = (0, 0), (mean[0], ZERO_MODE, mean[2])
    profiles["swirl"] = (0, 0), (ZERO_MODE, mean[1], ZERO_MODE)
    for name, (index, velocity) in profiles.items():
        assert evaluate((divergence(velocity, index, SPATIAL_CHIRP),))[0] == ZERO
        velocities[name] = differentials(velocity, index)
        vorticities[name] = differentials(curl(velocity, index, SPATIAL_CHIRP), index)

    def action(v, matrix):
        return tuple(csum(multiply(a, b) for a, b in zip(v, row)) for row in zip(*matrix))

    def advect(left, right):
        transport = action(velocities[left][0], vorticities[right][1])
        stretch = action(vorticities[left][0], velocities[right][1])
        return tuple(add(a, scale(-1, b)) for a, b in zip(transport, stretch))

    def interaction(left, right):
        return tuple(add(a, b) for a, b in zip(advect(left, right), advect(right, left)))

    def isolated_mode(j):
        m, n = index = (19*j, j)
        w, (wr, _, wz), (rad, vert) = vorticities[index]
        wrr = evaluate(tuple(derivative(a, n, "radial", SPATIAL_CHIRP) for a in rad))
        wzz = evaluate(tuple(derivative(a, n, "vertical", SPATIAL_CHIRP) for a in vert))
        wtt = angular(angular(w, m), m)
        diffusion = tuple(scale(-1, csum((rr, zz, scale(1/r, dr), scale(1/r**2, tt))))
                          for rr, zz, dr, tt in zip(wrr, wzz, wr, wtt))
        drift = tuple(csum((v, scale(r/2, dr), scale(z/2, dz))) for v, dr, dz in zip(w, wr, wz))
        time = tuple(itimes(n, v) for v in w)
        cols = [diffusion, drift, time, interaction("meridional", index), interaction("swirl", index)]
        if j == 1:
            for left, right in (((38, 2), (-19, -1)), ((57, 3), (-38, -2))):
                product = interaction(left, right)
                cols.extend((product, tuple(itimes(1, v) for v in product)))
        return list(zip(*(tuple(x for pair in v for x in pair) for v in cols)))

    return {j: isolated_mode(j) for j in (1, 2, 3)}


def determinant(rows):
    local = [list(row) for row in rows]
    result = F(1)
    for j in range(len(local)):
        pivot = next((i for i in range(j, len(local)) if local[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            local[j], local[pivot] = local[pivot], local[j]
            result = -result
        factor = local[j][j]
        result *= factor
        for i in range(j+1, len(local)):
            ratio = local[i][j]/factor
            for k in range(j+1, len(local)):
                local[i][k] -= ratio*local[j][k]
    return result


def independent_rows(rows):
    pivots = {}
    indices = []
    for i, entries in enumerate(rows):
        row = list(entries)
        for j, base in sorted(pivots.items()):
            alpha = row[j]
            row = [a-alpha*b for a, b in zip(row, base)]
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is not None:
            pivots[pivot] = [x/row[pivot] for x in row]
            indices.append(i)
    return indices


def main():
    shape = read_checkpoint(Path(__file__).with_name("published-plot-enstrophy-half-step.json"))
    assert set(shape) == {(0, 0)} | {(m*19*j, n*j) for j in (1, 2, 3) for m in (-1, 1) for n in (-1, 1)}
    first = fields_at(shape, F(10, 23), F(10, 23), F(27, 23))
    scale_length, amplitude = F("440.6444141"), F(40)
    rows = [(a, b, c, mer+swirl+low+high) for a, b, c, mer, swirl, low, _, high, _ in first[1]]
    for i, (a, b, c, d) in enumerate(rows):
        print("fundamental curl component", i, "tested residual",
              float(a+scale_length*(b+SPATIAL_CHIRP*c)+amplitude*d), flush=True)
    for indices in combinations(range(len(rows)), 4):
        value = determinant([rows[i] for i in indices])
        if value:
            print("independent rows", indices, "determinant approximately", float(value), flush=True)
            break
    else:
        raise ArithmeticError("the checked minor is singular")

    second = fields_at(shape, F(32, 59), F(16, 59), F(69, 59))
    for j in (1, 2, 3):
        rows = first[j] + second[j]
        indices = independent_rows(rows)
        assert len(indices) == len(rows[0]), (j, indices)
        square = [rows[i] for i in indices]
        value = determinant(square)
        assert value != 0
        print("first retained harmonic", j, "independent rows", indices,
              "determinant approximately", float(value), flush=True)
        cofactors = [determinant([row[1:] for k, row in enumerate(square) if k != i])
                     for i in range(len(square))]
        floor = abs(value) / sum(map(abs, cofactors))
        print("first retained harmonic", j, "curl residual floor per unit coefficient approximately",
              float(floor), flush=True)


if __name__ == "__main__":
    main()
