import argparse
import subprocess
from cmath import exp
from fractions import Fraction as F
from functools import cache
from math import comb, cos, fsum, log, pi, sin, sqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from full_profile_residual import ZERO, add_vectors, conjugate, curl, divergence, real_scale, reflected, times_i
from fundamental_wave_fit import gram_matrix, inner
from swirl_galerkin import solve
from trace_profile_fit import write_checkpoint


def read_ppm(path):
    magic, dimensions, maximum, pixels = path.read_bytes().split(b"\n", 3)
    width, height = map(int, dimensions.split())
    if magic != b"P6" or maximum != b"255" or len(pixels) != 3 * width * height:
        raise ValueError(f"unexpected PDF raster format: {path}")

    def pixel(x, y):
        start = 3 * (width * round(y) + round(x))
        return tuple(pixels[start:start + 3])

    return pixel


def color_decoder(image, column, top, bottom, value):
    rows = {}
    for y in range(top + 2, bottom - 1):
        rows.setdefault(image(column, y), []).append(y)
    levels = {rgb: value((sum(ys) / len(ys) - top) / (bottom - top)) for rgb, ys in rows.items()}

    @cache
    def decode(rgb):
        if rgb in levels:
            return levels[rgb], 0
        closest = min(levels, key=lambda color: sum((a - b)**2 for a, b in zip(color, rgb)))
        return levels[closest], sum((a - b)**2 for a, b in zip(closest, rgb))

    return decode


def meridional_panel(prefix, index, limit):
    image = read_ppm(prefix.with_name(f"{prefix.name}-{index:03}.ppm"))
    bar = read_ppm(prefix.with_name(f"{prefix.name}-{index + 1:03}.ppm"))
    decode = color_decoder(bar, 25, 22, 555, lambda f: limit * (1 - 2 * f))

    def sample(r, z):
        column = 78 + (433 - 78) * r / 75
        value, error = decode(image(column, 52 + (526 - 52) * (50 - z) / 100))
        mirror, mirror_error = decode(image(column, 52 + (526 - 52) * (50 + z) / 100))
        return (value - mirror) / 2, max(error, mirror_error)

    return sample


def harmonic_modulus_panel(prefix):
    image = read_ppm(prefix.with_name(f"{prefix.name}-004.ppm"))
    bar = read_ppm(prefix.with_name(f"{prefix.name}-005.ppm"))
    decode = color_decoder(bar, 25, 22, 555, lambda f: 61 * 10**(-4*f))

    def sample(r, z):
        column = 78 + (433 - 78) * r / 75
        return decode(image(column, 52 + (526 - 52) * (50 - z) / 100))

    return sample


def slice_harmonics(prefix):
    image = read_ppm(prefix.with_name(f"{prefix.name}-006.ppm"))
    decode = color_decoder(image, 784, 14, 830, lambda f: 64.4 * (1 - 2 * f))
    angles = [2 * pi * j / 720 for j in range(720)]
    orders = (19, 38, 57)
    coefficients = {m: [exp(-1j * m * angle) / len(angles) for angle in angles] for m in orders}
    rows = {}
    for r in range(5, 66):
        values = [decode(image(418.5 + 4.680 * r * cos(angle), 422.5 - 4.680 * r * sin(angle)))[0]
                  for angle in angles]
        rows[r] = {m: sum(value * c for value, c in zip(values, coefficients[m])) for m in orders}
    return rows


def mean_basis(degree, *, poloidal):
    leading_power = F(1) if poloidal else F(3, 2)
    for i in range(degree + 1):
        for j in range(degree - i + 1):
            weight = F(comb(degree, i) * comb(degree - i, j))
            pair = ({(leading_power + degree, 2 * i + 1, 2 * j + 1): weight}, {})
            field = ZERO, pair, ZERO
            yield curl(field, (0, 0)) if poloidal else field


def points(panel):
    data = []
    for ri, r in enumerate(range(2, 74, 2)):
        for zi, z in enumerate(range(2, 50, 2)):
            value, color_error = panel(r, z)
            if color_error <= 16:
                data.append((r, z, value, (ri + 2 * zi) % 5 == 0))
    return data


def evaluate(polynomial, r, z):
    t = 1 / (1 + r*r + z*z)
    return fsum(float(value) * t**float(b) * r**k * z**j for (b, k, j), value in polynomial.items())


def fit_columns(columns, target, ridge):
    scales = [sqrt(inner(column, column)) for column in columns]
    active = [j for j, scale in enumerate(scales) if scale > 0]
    normalized = [[value / scales[j] for value in columns[j]] for j in active]
    normal = gram_matrix(normalized)
    for i in range(len(normal)):
        normal[i][i] += ridge
    estimate = solve(normal, [inner(column, target) for column in normalized])
    coefficients = [F(0)] * len(columns)
    for j, value in zip(active, estimate):
        coefficients[j] = F(round(10**8 * value / scales[j]), 10**8)
    return coefficients


def fit_panel(panel, degree, length, ridge, tail_penalty, *, poloidal):
    basis = list(mean_basis(degree, poloidal=poloidal))
    data = points(panel)
    training = [point for point in data if not point[3]]
    target = [value * sqrt(r / 20) for r, _, value, _ in training]
    fields = [curl(vector, (0, 0)) if poloidal else vector for vector in basis]
    conversion = 1 / length if poloidal else 1
    columns = [[conversion * sqrt(r / 20) * evaluate(field[1][0], r / length, z / length)
                for r, z, _, _ in training] for field in fields]
    if tail_penalty:
        components = (0, 2) if poloidal else (1,)
        reference_value = 42 if poloidal else 193
        outside = [(axis, radius * sin(angle) / length, radius * cos(angle) / length,
                    sqrt(tail_penalty) * reference_value * (1 + radius) / 7000)
                   for radius in (85, 120, 180, 300, 800)
                   for angle in (j * pi / 24 for j in range(1, 12)) for axis in components]
        target.extend([0.0] * len(outside))
        for column, vector in zip(columns, basis):
            column.extend(weight * evaluate(vector[axis][0], r, z) for axis, r, z, weight in outside)
    coefficients = fit_columns(columns, target, ridge)
    velocity = add_vectors(*(real_scale(value, vector) for value, vector in zip(coefficients, basis)))
    assert divergence(velocity, (0, 0)) == ZERO
    fitted = (curl(velocity, (0, 0)) if poloidal else velocity)[1][0]
    validation = [(conversion * evaluate(fitted, r / length, z / length) - value)**2
                  for r, z, value, held_out in data if held_out]
    rmse = sqrt(sum(validation) / len(validation))
    print("mean vorticity" if poloidal else "mean swirl", "degree", degree,
          "training samples", len(training), "held-out RMSE", rmse, flush=True)
    return velocity


def wave_basis(index, degree, frequency, height):
    number, _ = index
    decay = F(number + 2, 2) + 1
    for j in range(degree + 1):
        potential = {
            (decay + j + k, number, power): F(comb(degree, j) * (-1)**k * comb(degree - j, k)) * coefficient
            for k in range(degree - j + 1)
            for power, coefficient in enumerate((height**2, 2 * height, 1))
        }
        yield curl((ZERO, ZERO, (potential, {})), index, frequency)


def slice_values(vector, index, frequency, length, height, radii):
    vertical_vorticity = curl(vector, index, frequency)[2]
    z = float(height)
    values = []
    for radius in radii:
        r = radius / length
        t = 1 / (1 + r*r + z*z)
        coefficient = complex(*(evaluate(p, r, z) for p in vertical_vorticity))
        values.append(coefficient * exp(1j * float(index[1] * frequency) * log(t)) / length)
    return values


def fit_wave(rows, harmonic, degree, frequency, length, ridge, time_sign, tail_penalty):
    index = 19 * harmonic, time_sign * harmonic
    height = F("6.5") / F(str(length))
    basis = list(wave_basis(index, degree, frequency, height))
    training = [r for r in rows if r % 5]
    holdout = [r for r in rows if not r % 5]
    weights = [sqrt(r / 45) for r in training]

    def real_rows(values):
        return [component for value, weight in zip(values, weights)
                for component in (weight * value.real, weight * value.imag)]

    target = real_rows([rows[r][index[0]] for r in training])
    exterior = []
    if tail_penalty:
        exterior = [(radius * sin(angle) / length, radius * cos(angle) / length,
                     sqrt(tail_penalty) * (1 + radius) / 200)
                    for radius in (65, 85, 120, 180, 300, 800)
                    for angle in (j * pi / 20 for j in range(1, 20))]
        target.extend([0.0] * (6 * len(exterior)))
    columns = []
    for vector in basis:
        values = slice_values(vector, index, frequency, length, height, training)
        real_column = real_rows(values)
        imag_column = real_rows([1j * value for value in values])
        for r, z, weight in exterior:
            for real, imag in vector:
                a, b = weight * evaluate(real, r, z), weight * evaluate(imag, r, z)
                real_column.extend((a, b))
                imag_column.extend((-b, a))
        columns.extend((real_column, imag_column))
    coefficients = fit_columns(columns, target, ridge)
    velocity = add_vectors(*(add_vectors(real_scale(coefficients[2*j], vector),
                                         tuple(times_i(coefficients[2*j+1], part) for part in vector))
                             for j, vector in enumerate(basis)))
    assert divergence(velocity, index, frequency) == ZERO
    predicted = slice_values(velocity, index, frequency, length, height, holdout)
    rmse = sqrt(sum(abs(value - rows[r][index[0]])**2 for r, value in zip(holdout, predicted)) / len(holdout))
    print("wave", index, "held-out vertical vorticity RMSE", rmse, flush=True)
    return index, velocity


def vector_at(vector, r, z):
    return tuple(complex(*(evaluate(p, r, z) for p in pair)) for pair in vector)


def instantaneous_wave(vector, mirror, index, frequency, r, z):
    t = 1 / (1 + r*r + z*z)
    chirp = exp(1j * float(index[1] * frequency) * log(t))
    return tuple(chirp * a + chirp.conjugate() * b
                 for a, b in zip(vector_at(vector, r, z), vector_at(mirror, r, z)))


def height_and_modulus_directions(index, frequency, height):
    m, _ = index
    for order in (0, 1, 2, 4):
        for vertical in (0, 1):
            poloidal = {(F(m + vertical, 2) + order + 1, m, vertical): F(1)}
            vector = curl(curl((ZERO, ZERO, (poloidal, {})), index, frequency), index, frequency)
            assert curl(vector, index, frequency)[2] == ZERO
            yield vector
            yield tuple(times_i(1, part) for part in vector)
            toroidal = {
                (F(m + vertical + 2, 2) + order + 1, m, vertical): -height**2,
                (F(m + vertical + 2, 2) + order + 1, m, vertical + 2): F(1),
            }
            vector = curl((ZERO, ZERO, (toroidal, {})), index, frequency)
            yield vector
            yield tuple(times_i(1, part) for part in vector)


def fit_wave_modulus(panel, vector, index, frequency, length, ridge):
    data = [(r / length, z / length, value, (r // 3 + z // 3) % 5 == 0)
            for r in range(3, 73, 3) for z in range(3, 48, 3)
            for value, color_error in (panel(r, z),) if color_error <= 16]
    height = F("6.5") / F(str(length))
    directions = list(height_and_modulus_directions(index, frequency, height))
    mirrors = [conjugate(reflected(direction)) for direction in directions]
    wave_mirror = conjugate(reflected(vector))
    floor = 0.25
    values = [instantaneous_wave(vector, wave_mirror, index, frequency, r, z) for r, z, _, _ in data]
    squared_norm = [floor**2 + sum(abs(component)**2 for component in value) for value in values]
    target = [log(max(floor, measured)) for _, _, measured, _ in data]
    residual = [0.5 * log(norm) - expected for norm, expected in zip(squared_norm, target)]
    training = [j for j, row in enumerate(data) if not row[3]]
    validation = [j for j, row in enumerate(data) if row[3]]
    columns = []
    for direction, mirror in zip(directions, mirrors):
        samples = [instantaneous_wave(direction, mirror, index, frequency, data[j][0], data[j][1])
                   for j in training]
        columns.append([sum((a.conjugate() * b).real for a, b in zip(values[j], sample)) / squared_norm[j]
                        for j, sample in zip(training, samples)])
    coefficients = fit_columns(columns, [-residual[j] for j in training], max(ridge, 0.001))
    correction = add_vectors(*(real_scale(value, direction) for value, direction in zip(coefficients, directions)))
    assert divergence(correction, index, frequency) == ZERO
    mirror = conjugate(reflected(correction))
    increment = [instantaneous_wave(correction, mirror, index, frequency, r, z) for r, z, _, _ in data]
    exterior = []
    for radius in (70, 85, 120, 180, 350, 800):
        for angle in (j * pi / 20 for j in range(21)):
            r, z = radius * sin(angle) / length, radius * cos(angle) / length
            exterior.append((1 + radius, vector_at(vector, r, z), vector_at(wave_mirror, r, z),
                             vector_at(correction, r, z), vector_at(mirror, r, z)))

    def exterior_bound(fraction):
        return max(weight * (sqrt(sum(abs(a + float(fraction) * b)**2 for a, b in zip(v, h)))
                             + sqrt(sum(abs(a + float(fraction) * b)**2 for a, b in zip(v_mirror, h_mirror))))
                   for weight, v, v_mirror, h, h_mirror in exterior)

    def errors(fraction):
        defect = [0.5 * log(floor**2 + sum(abs(a + float(fraction) * b)**2 for a, b in zip(v, h))) - t
                  for v, h, t in zip(values, increment, target)]
        return sum(defect[j]**2 for j in training), sqrt(sum(defect[j]**2 for j in validation) / len(validation))

    start = errors(F(0))
    tail_at_start = exterior_bound(F(0))
    outer_limit = max(5000, 1.1 * tail_at_start)
    fractions = [F(0), *(F(1, 2**j) for j in range(11))]
    scored = [(errors(fraction), fraction) for fraction in fractions
              if exterior_bound(fraction) <= outer_limit]
    best, fraction = min(scored, key=lambda row: row[0][0])
    print("fundamental modulus step", fraction, "held-out log error", start[1], "to", best[1], flush=True)
    print("fundamental sampled exterior envelope", tail_at_start, "to", exterior_bound(fraction), flush=True)
    return add_vectors(vector, real_scale(fraction, correction))


def main():
    parser = argparse.ArgumentParser(description="Fit a solenoidal mean seed using Figures 2 and 3 of the preprint.")
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--degree", type=int, default=10)
    parser.add_argument("--length", type=float, default=20)
    parser.add_argument("--ridge", type=float, default=0.0001)
    parser.add_argument("--tail-penalty", type=float, default=0,
                        help="weight of the soft sampled velocity penalty outside the plotted domain")
    parser.add_argument("--wave-degree", type=int, default=0,
                        help="include three counter-rotating wave pairs using this radial degree")
    parser.add_argument("--wave-tail-penalty", type=float, default=0)
    parser.add_argument("--fit-wave-modulus", action="store_true",
                        help="add a fundamental correction using the plotted velocity modulus")
    parser.add_argument("--frequency", type=F, default=F("17.45"))
    parser.add_argument("--upper-time-sign", type=int, choices=(-1, 1), default=-1)
    args = parser.parse_args()
    if args.degree < 1 or args.length <= 0 or args.ridge <= 0 or args.tail_penalty < 0:
        parser.error("expected positive degree, length and ridge and a nonnegative tail penalty")
    if args.wave_degree < 0 or args.frequency <= 0 or args.wave_tail_penalty < 0:
        parser.error("expected a nonnegative wave degree and tail penalty and positive frequency")

    with TemporaryDirectory(prefix="codex-ns-published-plots-") as temporary:
        prefix = Path(temporary) / "panel"
        subprocess.run(["pdfimages", "-f", "71", "-l", "72", str(args.pdf), str(prefix)], check=True)
        swirl = meridional_panel(prefix, 2, 193)
        vorticity = meridional_panel(prefix, 0, 42)
        rows = slice_harmonics(prefix)
        for order in (19, 38, 57):
            print("slice harmonic", order,
                  "peak modulus and radius", max((abs(modes[order]), r) for r, modes in rows.items()), flush=True)
        if args.output is not None:
            velocity = add_vectors(
                fit_panel(swirl, args.degree, args.length, args.ridge, args.tail_penalty, poloidal=False),
                fit_panel(vorticity, args.degree, args.length, args.ridge, args.tail_penalty, poloidal=True),
            )
            assert divergence(velocity, (0, 0)) == ZERO
            modes = {(0, 0): velocity}
            if args.wave_degree:
                for harmonic in (1, 2, 3):
                    (m, n), wave = fit_wave(rows, harmonic, args.wave_degree, args.frequency, args.length,
                                            args.ridge, args.upper_time_sign, args.wave_tail_penalty)
                    if harmonic == 1 and args.fit_wave_modulus:
                        wave = fit_wave_modulus(harmonic_modulus_panel(prefix), wave, (m, n),
                                                args.frequency, args.length, args.ridge)
                    modes[m, n] = wave
                    modes[-m, n] = reflected(wave)
                    modes[-m, -n] = conjugate(wave)
                    modes[m, -n] = conjugate(reflected(wave))
                for (m, n), field in modes.items():
                    assert divergence(field, (m, n), args.frequency) == ZERO
                    assert modes[-m, n] == reflected(field) and modes[-m, -n] == conjugate(field)
            write_checkpoint(args.output, modes)
            print("physical similarity length", args.length, "and unit velocity multiplier", flush=True)


if __name__ == "__main__":
    main()
