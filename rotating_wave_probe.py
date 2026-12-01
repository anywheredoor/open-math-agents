from ctypes import CDLL, byref, c_char, c_double, c_int
from fractions import Fraction as F
from math import ceil, floor, sqrt

from corrected_axisymmetric_seed import Interval
from joint_seed_fit import candidate_fit, fields
from swirl_galerkin import AMPLITUDE, G, Q, SCALE_SQUARED, add, curl_potential, dq, midpoint, mul, solve, times
from vertical_wave_probe import (
    R2, Z, apply, azimuthal, combination, cylindrical_derivative, dz, growth_form, integral, lift,
    mass_orthonormalizer, mode_inner, strain_weights, trial, viscous,
)


def dilated(mode, number):
    def derivative(polynomial, degree):
        explicit = {(b, j): j * value for (b, j), value in polynomial.items() if j}
        return add(times(degree, polynomial), times(2, mul(Q, dq(polynomial))), explicit)

    return tuple(apply(lambda p: derivative(p, degree), part)
                 for part, degree in zip(mode, (number - 1, number - 1, number)))


def weighted(polynomial, pair):
    return apply(lambda p: mul(polynomial, p), pair)


def convection(mode, profiles, number):
    radial, angular, vertical = mode
    p, s, u = profiles
    z_s = mul(Z, s)
    z_u = mul(Z, u)

    def advected(part, degree):
        return combination(
            weighted(p, apply(lambda f: cylindrical_derivative(f, degree), part)),
            weighted(z_u, apply(dz, part)),
            weighted(z_s, azimuthal(part, number)),
        )

    # The cylindrical frame contributes the r/phi cross terms in both summands.
    return (
        combination(
            advected(radial, number - 1),
            weighted(add(p, times(2, mul(R2, dq(p)))), radial),
            weighted(times(-2, z_s), angular),
            weighted(mul(R2, dz(p)), vertical),
        ),
        combination(
            advected(angular, number - 1),
            weighted(times(2, mul(Z, add(s, mul(R2, dq(s))))), radial),
            weighted(p, angular),
            weighted(mul(R2, add(s, mul(Z, dz(s)))), vertical),
        ),
        combination(
            advected(vertical, number),
            weighted(times(2, mul(Z, dq(u))), radial),
            weighted(add(u, mul(Z, dz(u))), vertical),
        ),
    )


def axial_trials(vertical_potential, exponents, number, angular_power=0):
    return [trial(power, number, vertical_potential, odd, angular_power)
            for odd in (False, True) for power in exponents]


def fast_trials(number):
    return (
        axial_trials(True, (10, 12, 15, 19), number)
        + axial_trials(False, (11, 13, 16, 20), number)
        + axial_trials(True, (10, 14), number, angular_power=1)
        + axial_trials(False, (11, 15), number, angular_power=1)
    )


def matmul(left, right):
    return [[sum(x * y for x, y in zip(row, column) if x and y) for column in zip(*right)] for row in left]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def galerkins(modes, potential, swirl, number):
    p, u = map(lift, curl_potential(potential))
    profiles = (p, lift(swirl), u)
    mass = [[integral(mode_inner(left, right), number) for right in modes] for left in modes]
    scales = [F(sqrt(midpoint(row[i]))) for i, row in enumerate(mass)]
    normalizers = [[a * b for b in scales] for a in scales]

    convective = [convection(mode, profiles, number) for mode in modes]
    dilation = [dilated(mode, number) for mode in modes]
    weak = [[None for _ in modes] for _ in modes]
    for i, test in enumerate(modes):
        for j, mode in enumerate(modes):
            drift = -(1 - G) * mass[i][j] - G * integral(mode_inner(test, dilation[j]), number)
            diffusion = viscous(test, mode, number)
            transport = integral(mode_inner(test, convective[j]), number)
            weak[i][j] = drift - (diffusion + AMPLITUDE * transport) / SCALE_SQUARED

    weights = strain_weights(potential, swirl)
    for i, j in ((0, 0), (2, 5), (1, 9), (7, 15), (8, 11)):
        norm, core = growth_form(modes[i], modes[j], weights, number)
        symmetric = (weak[i][j] + weak[j][i]) / 2 - ((5 * G / 2 - 1) * norm + core / SCALE_SQUARED)
        assert symmetric.low <= 0 <= symmetric.high

    def normalize(matrix):
        return [[dyadic_enclosure(value / norm) for value, norm in zip(row, norm_row)]
                for row, norm_row in zip(matrix, normalizers)]

    return normalize(mass), normalize(weak), scales


def dyadic_enclosure(value):
    denominator = 2**56
    return Interval(F(floor(value.low * denominator), denominator),
                    F(ceil(value.high * denominator), denominator))


def eigensystem(matrix):
    # The matrices are small. Use the LP64 LAPACK already shipped on macOS.
    geev = CDLL("/System/Library/Frameworks/Accelerate.framework/Accelerate").dgeev_
    geev.restype = None
    size = len(matrix)
    inputs = (c_double * (size * size))(*(matrix[i][j] for j in range(size) for i in range(size)))
    real = (c_double * size)()
    imag = (c_double * size)()
    right = (c_double * (size * size))()
    work = (c_double * (4 * size))()
    unused = (c_double * 1)()
    one, n, work_size, info = c_int(1), c_int(size), c_int(len(work)), c_int()
    skip, vectors = c_char(b"N"), c_char(b"V")
    geev(byref(skip), byref(vectors), byref(n), inputs, byref(n), real, imag, unused, byref(one),
         right, byref(n), work, byref(work_size), byref(info))
    assert info.value == 0
    columns = [list(right[j * size:(j + 1) * size]) for j in range(size)]
    return list(zip(real, imag)), columns


def symmetric_eigensystem(matrix):
    solver = CDLL("/System/Library/Frameworks/Accelerate.framework/Accelerate").dsyev_
    solver.restype = None
    size = len(matrix)
    entries = (c_double * (size * size))(*(matrix[i][j] for j in range(size) for i in range(size)))
    values = (c_double * size)()
    work = (c_double * (4 * size))()
    n, work_size, info = c_int(size), c_int(len(work)), c_int()
    vectors, upper = c_char(b"V"), c_char(b"U")
    solver(byref(vectors), byref(upper), byref(n), entries, byref(n),
           values, work, byref(work_size), byref(info))
    assert info.value == 0
    return list(values), [list(entries[j * size:(j + 1) * size]) for j in range(size)]


def entries(matrix, convert):
    return [[convert(value) for value in row] for row in matrix]


def inverse(matrix):
    return transpose([solve(matrix, [float(i == j) for i in range(len(matrix))])
                      for j in range(len(matrix))])


def error_squared(left, right):
    radius_squared = F(0)
    for row, reference in zip(left, right):
        for a, b in zip(row, reference):
            error = a - b
            radius_squared += max(error.low**2, error.high**2)
    return radius_squared


def certify_spectral_disks(mass, weak, trial_coordinates, eigenpairs, radius):
    size = len(mass)
    change = entries(trial_coordinates, F)
    preconditioner = entries(inverse(matmul(entries(mass, midpoint), trial_coordinates)), F)
    transformed_mass = matmul(preconditioner, matmul(mass, change))
    transformed_weak = matmul(preconditioner, matmul(weak, change))
    identity = [[int(i == j) for j in range(size)] for i in range(size)]
    mass_error_sq = error_squared(transformed_mass, identity)

    diagonal = [[F(0) for _ in range(size)] for _ in range(size)]
    for i, (real, imag) in enumerate(eigenpairs):
        diagonal[i][i] = F(real)
        if imag > 0:
            assert eigenpairs[i + 1] == (real, -imag)
            diagonal[i][i + 1] = F(imag)
            diagonal[i + 1][i] = -F(imag)
    weak_error_sq = error_squared(transformed_weak, matmul(transformed_mass, diagonal))
    mass_error_bound = F(1, 1000)
    assert mass_error_sq < mass_error_bound**2
    assert weak_error_sq < ((1 - mass_error_bound) * radius)**2
    print("finite-disk radius", radius, "norm defect bounds (before division)",
          sqrt(float(mass_error_sq)), sqrt(float(weak_error_sq)), flush=True)

    centers = [(F(x), F(y)) for x, y in eigenpairs]
    real, imag = max(centers)
    assert all((real - x)**2 + (imag - y)**2 > (2 * radius)**2
               for x, y in centers if (x, y) != (real, imag))
    assert centers.count((real, imag)) == 1
    return real - radius, real + radius, imag - radius, imag + radius


if __name__ == "__main__":
    number = 19
    potential, swirl = fields(candidate_fit(6))
    modes = fast_trials(number)
    mass, weak, _ = galerkins(modes, potential, swirl, number)
    for indices in (range(8), (0, 1, 4, 5, 8, 9, 12, 13), range(16), range(20), range(len(modes))):
        mass_subset = [[mass[i][j] for j in indices] for i in indices]
        weak_subset = [[weak[i][j] for j in indices] for i in indices]
        columns = mass_orthonormalizer(entries(mass_subset, midpoint))
        transformed = matmul(columns, matmul(entries(weak_subset, midpoint), transpose(columns)))
        pairs, vectors = eigensystem(transformed)
        ordered = sorted(pairs, reverse=True)
        print(tuple(indices), [complex(x, y) for x, y in ordered[:4]], flush=True)
        if len(indices) in (16, 20, 24):
            coordinates = matmul(transpose(columns), transpose(vectors))
            radius = F(13, 10000) if len(indices) == 24 else F(1, 500)
            low, high, imag_low, imag_high = certify_spectral_disks(
                mass_subset, weak_subset, coordinates, pairs, radius)
            if len(indices) < 24:
                assert high < 0
            else:
                assert F("0.0331") < low < high < F("0.0358")
                assert F("0.7882") < imag_low < imag_high < F("0.7909")
