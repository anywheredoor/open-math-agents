from fractions import Fraction as F

from gradient_wave_probe import laplacian_parts
from joint_seed_fit import candidate_fit, fields
from rotating_wave_probe import (
    convection, dilated, eigensystem, entries, fast_trials, galerkins, matmul, transpose, weighted,
)
from swirl_galerkin import AMPLITUDE, G, SCALE_SQUARED, add, curl_potential, midpoint, times
from vertical_wave_probe import (
    R2, apply, combination, combine_modes, curl_parts, integral, lift, mass_orthonormalizer, pair_inner, viscous,
)


def shift_difference(mode, other, shift, cross_shift, profiles, number):
    # Horizontal components are normalized by r^(m-3), and the vertical by r^(m-2).
    dilation = dilated(mode, number)
    laplacian = laplacian_parts(mode, number)
    convective = convection(mode, profiles, number)
    return tuple(combination(
        weighted(R2, combination(
            apply(lambda p: times(shift + 1 - G, p), velocity),
            apply(lambda p: times(cross_shift, p), cross),
            apply(lambda p: times(G, p), drift),
            apply(lambda p: times(AMPLITUDE / SCALE_SQUARED, p), transport),
        )),
        apply(lambda p: times(1 / SCALE_SQUARED, p), diffusion),
    ) for velocity, cross, drift, transport, diffusion in zip(mode, other, dilation, convective, laplacian))


def projected_gradient_norm_sq(part, number):
    radial, angular, vertical = curl_parts(part, number, radial_degree=number - 3)
    return (integral(add(pair_inner(radial, radial), pair_inner(angular, angular)), number - 2)
            + integral(pair_inner(vertical, vertical), number - 3))


def leading_candidate(modes, potential, swirl, number):
    mass, weak, scales = galerkins(modes, potential, swirl, number)
    columns = mass_orthonormalizer(entries(mass, midpoint))
    matrix = matmul(columns, matmul(entries(weak, midpoint), transpose(columns)))
    pairs, vectors = eigensystem(matrix)
    index = max(range(len(modes)), key=pairs.__getitem__)
    real, imaginary = pairs[index]
    assert imaginary > 0 and pairs[index + 1] == (real, -imaginary)
    coordinates = matmul(transpose(columns), [[a, b] for a, b in zip(vectors[index], vectors[index + 1])])
    raw = [[value / float(scale) for value in row] for row, scale in zip(coordinates, scales)]
    magnitude = max(abs(value) for row in raw for value in row)
    denominator = 10**10
    rounded = [[F(round(denominator * value / magnitude), denominator) for value in row] for row in raw]
    first, second = transpose(rounded)
    eigenvalue = (F(round(denominator * real), denominator), F(round(denominator * imaginary), denominator))
    return eigenvalue, combine_modes(modes, first), combine_modes(modes, second)


if __name__ == "__main__":
    number = 19
    potential, swirl = fields(candidate_fit(6))
    modes = fast_trials(number)
    p, u = map(lift, curl_potential(potential))
    profiles = p, lift(swirl), u
    (real, imaginary), first, second = leading_candidate(modes, potential, swirl, number)
    residual_first = shift_difference(first, second, real, -imaginary, profiles, number)
    residual_second = shift_difference(second, first, real, imaginary, profiles, number)
    numerator = projected_gradient_norm_sq(residual_first, number) + projected_gradient_norm_sq(residual_second, number)
    denominator = viscous(first, first, number) + viscous(second, second, number)
    assert denominator.low > 0
    bound = numerator / denominator
    assert F("6.121")**2 < bound.low <= bound.high < F("6.122")**2
    print("candidate eigenvalue", complex(float(real), float(imaginary)))
    print("squared relative residual in homogeneous H1", float(bound.low), float(bound.high), flush=True)
