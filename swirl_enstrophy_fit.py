import argparse
from fractions import Fraction as F
from math import copysign, gcd, sqrt
from pathlib import Path

from core_profile_fit import (
    MeridionalProjection, add_modes, complex_parts, multiplicity, positive_residual_keys, projected_samples,
    radial_envelope, sampled_linearization, sampled_residual,
)
from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, add_vectors, conjugate, cross, curl, real_scale, spatial_inner
from fundamental_wave_fit import MeridionalQuadrature, gram_matrix, inner
from helicity_profile_probe import rounded_enclosure
from modal_response_fit import enstrophy_inner, sampled_minus_laplacian
from preconditioned_profile_residual import free_action
from rotating_frame_probe import rotating_count, rotating_projector
from rotating_wave_probe import eigensystem, matmul, symmetric_eigensystem, transpose
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis, write_checkpoint
from vertical_wave_probe import mass_orthonormalizer


MEAN = (0, 0)


def swirl_basis(rotating_branch=False):
    for j in (range(6) if rotating_branch else (1, 3, 5)):
        for power, window in ((2, 0), (3, 2), (4, 0), (4, 8), (5, 18)):
            yield ZERO, (radial_envelope(F(power) + F(j, 2), 1, j, window), {}), ZERO


def rational_swirl(fields, coefficients):
    magnitude = max(map(abs, coefficients))
    rounded = [F(round(10**10 * value / magnitude), 10**10) for value in coefficients]
    return add_vectors(*(real_scale(value, field) for value, field in zip(rounded, fields)))


def preferred_swirl(base, samples, frequency, scale_squared, *, rotating_branch=False):
    laplacian = curl(curl(base, MEAN, frequency), MEAN, frequency)
    vr, vz = samples.component(base[0][0]), samples.component(base[2][0])
    qr, qz = samples.component(laplacian[0][0]), samples.component(laplacian[2][0])
    weights = [point[3] for point in samples.points]
    columns, velocities, laplacians, curls, convective_tests, convective_responses = [], [], [], [], [], []
    drift_weight = float(scale_squared) / 4
    for field in swirl_basis(rotating_branch):
        omega = curl(field, MEAN, frequency)
        q = curl(omega, MEAN, frequency)
        u, q_theta = samples.component(field[1][0]), samples.component(q[1][0])
        wr, wz = samples.component(omega[0][0]), samples.component(omega[2][0])
        size = sqrt(inner(q_theta, q_theta) + drift_weight * (inner(wr, wr) + inner(wz, wz)))
        u, q_theta, wr, wz = [[value / size for value in part] for part in (u, q_theta, wr, wz)]
        columns.append((field, size))
        velocities.append(u)
        laplacians.append(q_theta)
        curls.append(wr + wz)
        convective_tests.append([(-r * b + z * a) / w for r, z, a, b, w in zip(qr, qz, wr, wz, weights)])
        convective_responses.append([(r * b - z * a) / w for r, z, a, b, w in zip(vr, vz, wr, wz, weights)])

    indices = range(len(columns))
    dissipation = [[inner(laplacians[i], laplacians[j]) + drift_weight * inner(curls[i], curls[j])
                    for j in indices] for i in indices]
    convection = [[inner(convective_tests[i], velocities[j]) + inner(convective_responses[i], laplacians[j])
                   for j in indices] for i in indices]
    form = [[dissipation[i][j] + float(AMPLITUDE) * (convection[i][j] + convection[j][i]) / 2
             for j in indices] for i in indices]
    whitened = mass_orthonormalizer(dissipation)
    pairs, vectors = eigensystem(matmul(matmul(whitened, form), transpose(whitened)))
    selected = min(indices, key=pairs.__getitem__)
    eigenvalue, imaginary = pairs[selected]
    assert abs(imaginary) < 1e-9
    print("lowest sampled enstrophy quadratic ratio", eigenvalue, flush=True)
    coefficients = [inner(row, vectors[selected]) / size for row, (_, size) in zip(transpose(whitened), columns)]
    return rational_swirl([field for field, _ in columns], coefficients)


def quadratic_crossings(constant, linear, quadratic):
    if not quadratic:
        return (-constant / linear,) if linear else ()
    discriminant = linear**2 - 4 * quadratic * constant
    if discriminant < 0:
        return ()
    root = -(linear + copysign(sqrt(discriminant), linear)) / 2
    return (root / quadratic, constant / root) if root else (0.0,)


def closest_balance(matrix, linear, constant):
    # The constraint is constant + 2 <linear, x> + <x, matrix x> = 0.
    eigenvalues, eigenvectors = symmetric_eigensystem(matrix)
    if constant <= 0 or eigenvalues[0] >= 0:
        return []
    stiffness = -eigenvalues[0]
    ratios = [value / stiffness for value in eigenvalues]
    components = [inner(vector, linear) / stiffness for vector in eigenvectors]

    def coefficients(t):
        return [-t * b / (1 + t * d) for b, d in zip(components, ratios)]

    def defect(x):
        return constant + stiffness * sum(y * (2 * b + d * y)
                                          for y, b, d in zip(x, components, ratios))

    low, high = 0.0, 1.0 - 1e-10
    near_boundary = coefficients(high)
    edge_defect = defect(near_boundary)
    if edge_defect > 0:
        # At the singular limit a null-direction component may be needed.
        shifts = quadratic_crossings(edge_defect, 2 * stiffness * (components[0] - near_boundary[0]), -stiffness)
        solutions = [[near_boundary[0] + shift, *near_boundary[1:]] for shift in shifts]
    else:
        for _ in range(56):
            mid = (low + high) / 2
            if defect(coefficients(mid)) > 0:
                low = mid
            else:
                high = mid
        solutions = [coefficients((low + high) / 2)]
    return [[inner(row, solution) for row in transpose(eigenvectors)] for solution in solutions]


def sampled_model(modes, samples, frequency, scale_squared, *, rotating_branch=False):
    size = len(samples.points)
    background = {index: (complex_parts(samples.vector(v), size),
                          complex_parts(samples.vector(curl(v, index, frequency)), size))
                  for index, v in modes.items()}
    keys = positive_residual_keys(modes)
    pressure = {index: rotating_projector(index, frequency, samples) if rotating_branch
                else MeridionalProjection(trace_pressure_basis(index, frequency), samples) for index in keys}
    return (sampled_residual(modes, samples, frequency, scale_squared), background,
            sampled_minus_laplacian(modes, samples, frequency), keys, pressure)


def momentum_swirl_directions(model, samples, frequency, scale_squared, *, rotating_branch=False):
    initial, background, base_q, keys, pressure = model
    fields = list(swirl_basis(rotating_branch))
    count = rotating_count if rotating_branch else multiplicity
    raw = [sampled_linearization(background, {MEAN: u}, samples, frequency, scale_squared) for u in fields]
    projected = [projected_samples(field, keys, pressure, samples, count=count) for field in raw]
    scales = [sqrt(inner(field, field)) for field in projected]
    metric = gram_matrix([[value / size for value in field] for field, size in zip(projected, scales)])
    for i, row in enumerate(metric):
        row[i] += 1e-8
    whitened = mass_orthonormalizer(metric)
    omegas = [curl(u, MEAN, frequency) for u in fields]
    qs = [samples.vector(curl(omega, MEAN, frequency)) for omega in omegas]
    linear = [(inner(q, initial[MEAN]) + enstrophy_inner(base_q, response, count=count)) / (2 * size)
              for q, response, size in zip(qs, raw, scales)]
    velocities = [samples.component(u[1][0]) for u in fields]
    points = len(samples.points)
    qr, qz = base_q[MEAN][:points], base_q[MEAN][4 * points:5 * points]
    weights = [point[3] for point in samples.points]
    tests = []
    for omega in omegas:
        wr, wz = samples.component(omega[0][0]), samples.component(omega[2][0])
        tests.append([float(AMPLITUDE) * (-r * b + z * a) / w
                      for r, z, a, b, w in zip(qr, qz, wr, wz, weights)])
    cross_terms = [[(inner(q, response[MEAN]) + inner(test, u)) / (scales[i] * scales[j])
                    for j, (response, u) in enumerate(zip(raw, velocities))]
                   for i, (q, test) in enumerate(zip(qs, tests))]
    # The self-convection part pairs Omega_i x U_j with QV.
    form = [[(cross_terms[i][j] + cross_terms[j][i]) / 2 for j in range(len(fields))]
            for i in range(len(fields))]
    whitened_form = matmul(matmul(whitened, form), transpose(whitened))
    solutions = closest_balance(whitened_form, [inner(row, linear) for row in whitened],
                                enstrophy_inner(base_q, initial, count=count))
    return [rational_swirl(fields, [inner(row, x) / size for row, size in zip(transpose(whitened), scales)])
            for x in solutions]


def exact_quadratic(base, direction, frequency, scale_squared):
    omega, omega0 = curl(direction, MEAN, frequency), curl(base, MEAN, frequency)
    q, q0 = curl(omega, MEAN, frequency), curl(omega0, MEAN, frequency)
    response = add_vectors(cross(omega, base), cross(omega0, direction))
    return (scale_squared / 4 * spatial_inner(omega, omega) + spatial_inner(q, q)
            + AMPLITUDE * (spatial_inner(q0, cross(omega, direction)) + spatial_inner(q, response)))


def sampled_balance(swirl, model, samples, frequency, scale_squared, *, count=multiplicity):
    initial, background, q, keys, pressure = model
    direction = {MEAN: swirl}
    linear = sampled_linearization(background, direction, samples, frequency, scale_squared)
    swirl_force = sampled_residual(direction, samples, frequency, scale_squared)[MEAN]
    swirl_free = samples.vector(free_action(swirl, MEAN, 1, frequency, scale_squared))
    quadratic = {MEAN: [a - b for a, b in zip(swirl_force, swirl_free)]}
    q_step = sampled_minus_laplacian(direction, samples, frequency)
    c = enstrophy_inner(q, initial, count=count)
    b = enstrophy_inner(q_step, initial, count=count) + enstrophy_inner(q, linear, count=count)
    a = enstrophy_inner(q, quadratic, count=count) + enstrophy_inner(q_step, linear, count=count)
    print("sampled enstrophy polynomial constant, linear, quadratic", c, b, a, flush=True)
    factors = quadratic_crossings(c, b, a)
    if not factors:
        return None
    before, first, second = [projected_samples(profile, keys, pressure, samples, count=count)
                             for profile in (initial, linear, quadratic)]
    scale = sqrt(inner(before, before))

    def score(factor):
        force = [v + factor*d + factor*factor*q for v, d, q in zip(before, first, second)]
        return sqrt(inner(force, force)) / scale

    factor = F(str(min(factors, key=score))).limit_denominator(10**12)
    ratio = score(float(factor))
    print("sampled balance factor", factor, "momentum ratio", ratio, flush=True)
    return ratio, factor


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--radial-points", type=int, default=40)
    parser.add_argument("--angular-points", type=int, default=16)
    parser.add_argument("--gauss", action="store_true", help="use Gauss–Legendre quadrature for the sampled fit")
    parser.add_argument("--rotating-branch", action="store_true", help="use a single rotating branch and both mean parities")
    parser.add_argument("--exact-quadratic", action="store_true")
    parser.add_argument("--momentum-metric", action="store_true")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared, args.radial_points, args.angular_points) <= 0:
        parser.error("the frequency, scale, and quadrature sizes must be positive")
    modes = read_checkpoint(args.checkpoint)
    if args.rotating_branch:
        order = gcd(*(m for m, _ in modes))
        if not order or not all(m == order * n and modes.get((-m, -n)) == conjugate(vector)
                                for (m, n), vector in modes.items()):
            parser.error("expected one rigidly rotating branch")
    samples = MeridionalQuadrature(args.radial_points, args.angular_points, gauss=args.gauss)
    model = sampled_model(modes, samples, args.frequency, args.scale_squared, rotating_branch=args.rotating_branch)
    if args.momentum_metric:
        directions = momentum_swirl_directions(model, samples, args.frequency, args.scale_squared,
                                              rotating_branch=args.rotating_branch)
    else:
        directions = [preferred_swirl(modes[MEAN], samples, args.frequency, args.scale_squared,
                                      rotating_branch=args.rotating_branch)]
    choices = []
    count = rotating_count if args.rotating_branch else multiplicity
    for swirl in directions:
        fit = sampled_balance(swirl, model, samples, args.frequency, args.scale_squared, count=count)
        if fit is not None:
            choices.append((*fit, swirl))
    if not choices:
        print("no sampled enstrophy crossing found", flush=True)
        raise SystemExit(0)
    _, factor, swirl = min(choices, key=lambda choice: choice[0])
    if args.exact_quadratic:
        enclosure = exact_quadratic(modes[MEAN], swirl, args.frequency, args.scale_squared)
        print("exact enstrophy quadratic coefficient divided by pi squared",
              *rounded_enclosure(enclosure, places=12), flush=True)
        omega = curl(swirl, MEAN, args.frequency)
        gradient = spatial_inner(omega, omega)
        assert gradient.low > 0
        print("enstrophy quadratic coefficient vanishes at squared length",
              *rounded_enclosure(interval(args.scale_squared) - 4 * enclosure / gradient), flush=True)
    write_checkpoint(args.output, add_modes(modes, {MEAN: swirl}, factor))
