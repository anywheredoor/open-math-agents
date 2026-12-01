from fractions import Fraction as F
from math import sqrt

from joint_seed_fit import candidate_fit, fields
from rotating_wave_probe import (
    axial_trials, certify_spectral_disks, convection, dilated, dyadic_enclosure,
    eigensystem, entries, fast_trials, matmul, transpose, weighted,
)
from swirl_galerkin import AMPLITUDE, G, SCALE_SQUARED, curl_potential, midpoint, times
from vertical_wave_probe import (
    R2, apply, azimuthal, combination, curl_parts, cylindrical_derivative, dz, integral, lift,
    mass_orthonormalizer, mode_inner, viscous,
)


def laplacian_parts(mode, number):
    # minus Delta v = curl curl v. Factor r^(m-3) horizontally and r^(m-2) vertically.
    radial, angular, vertical = curl_parts(mode, number)
    return (
        combination(azimuthal(vertical, number), weighted(R2, apply(lambda p: times(-1, dz(p)), angular))),
        combination(weighted(R2, apply(dz, radial)),
                    apply(lambda p: times(-1, cylindrical_derivative(p, number - 2)), vertical)),
        combination(apply(lambda p: cylindrical_derivative(p, number), angular),
                    apply(lambda p: times(-1, p), azimuthal(radial, number))),
    )


def gradient_galerkin(modes, potential, swirl, number):
    p, u = map(lift, curl_potential(potential))
    profiles = p, lift(swirl), u
    convective = [convection(mode, profiles, number) for mode in modes]
    dilation = [dilated(mode, number) for mode in modes]
    laplacians = [laplacian_parts(mode, number) for mode in modes]
    mass = [[viscous(left, right, number) for right in modes] for left in modes]
    scales = [F(sqrt(midpoint(row[i]))) for i, row in enumerate(mass)]
    weak = [[None for _ in modes] for _ in modes]
    for i, test in enumerate(laplacians):
        for j, trial in enumerate(laplacians):
            dilation_pairing = integral(mode_inner(test, dilation[j]), number - 1)
            drift = -(1 - G) * mass[i][j] - G * dilation_pairing
            diffusion = integral(mode_inner(test, trial), number - 2)
            transport = integral(mode_inner(test, convective[j]), number - 1)
            weak[i][j] = drift - (diffusion + AMPLITUDE * transport) / SCALE_SQUARED
            if i == j:
                check = dilation_pairing + mass[i][i] / 2
                assert check.low <= 0 <= check.high
                check = integral(mode_inner(test, modes[i]), number - 1) - mass[i][i]
                assert check.low <= 0 <= check.high

    def normalize(matrix):
        return [[dyadic_enclosure(entry / (scales[i] * scales[j])) for j, entry in enumerate(row)]
                for i, row in enumerate(matrix)]

    return normalize(mass), normalize(weak)


if __name__ == "__main__":
    number = 19
    potential, swirl = fields(candidate_fit(6))
    modes = fast_trials(number)
    for angular_power in (0, 1):
        modes += axial_trials(True, (F(19, 2),), number, angular_power)
        modes += axial_trials(False, (10,), number, angular_power)
    mass, weak = gradient_galerkin(modes, potential, swirl, number)
    for size in (16, 24, 28, len(modes)):
        mass_subset = [row[:size] for row in mass[:size]]
        weak_subset = [row[:size] for row in weak[:size]]
        columns = mass_orthonormalizer(entries(mass_subset, midpoint))
        transformed = matmul(columns, matmul(entries(weak_subset, midpoint), transpose(columns)))
        pairs, vectors = eigensystem(transformed)
        ordered = sorted(pairs, reverse=True)
        print(size, [complex(x, y) for x, y in ordered[:8]], flush=True)
        if size >= 24:
            coordinates = matmul(transpose(columns), transpose(vectors))
            _, high, _, _ = certify_spectral_disks(mass_subset, weak_subset, coordinates, pairs, F(1, 25))
            assert high < -(1 - 3 * G / 2)
