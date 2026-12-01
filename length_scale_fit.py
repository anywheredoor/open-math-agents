import argparse
from fractions import Fraction as F
from math import gcd, isqrt, sqrt
from pathlib import Path

from angular_sector_bound import sqrt_upper
from core_profile_fit import MeridionalProjection, multiplicity, projected_samples, sampled_modes, sampled_residual
from corrected_axisymmetric_seed import interval
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import (ZERO, ZERO_VECTOR, add_vectors, conjugate, curl, divergence, norm_squared, real_scale, reflected,
                                   residual_coefficient, similarity_drift, spatial_inner)
from fundamental_wave_fit import MeridionalQuadrature, inner
from helicity_profile_probe import rounded_enclosure
from profile_interpolation import cubic_roots_between
from rotating_frame_probe import rotating_count, rotating_mean_directions, rotating_projector
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis
from verify_profile_checkpoint import verify_checkpoint
from vertical_wave_probe import PI


def best_length_squared(a, b, c):
    if not a or not c:
        return SCALE_SQUARED
    root = sqrt(b*b + 3*a*c)
    optimum = (b + root) / a if b >= 0 else 3*c / (root - b)
    return F(round(optimum * 10**6), 10**6) or SCALE_SQUARED


def sampled_enstrophy_scales(modes, frequency, force, drift, samples, *, count=multiplicity,
                             scale_squared=SCALE_SQUARED):
    vorticity_squared = 0.0
    laplacian_squared = 0.0
    nonlinear_production = 0.0
    laplacian = {}
    for index, vector in modes.items():
        if min(index) < 0:
            continue
        vorticity = curl(vector, index, frequency)
        values = samples.vector(vorticity)
        multiplicity_value = count(index)
        vorticity_squared += multiplicity_value * inner(values, values)
        minus_laplacian = samples.vector(curl(vorticity, index, frequency))
        laplacian[index] = minus_laplacian
        laplacian_squared += multiplicity_value * inner(minus_laplacian, minus_laplacian)
        convection = [r - float(scale_squared)*s - c
                      for r, s, c in zip(force[index], drift[index], minus_laplacian)]
        nonlinear_production -= multiplicity_value * inner(minus_laplacian, convection)
    return vorticity_squared, laplacian_squared, nonlinear_production, laplacian


def report_sampled_enstrophy(modes, frequency, amplitude, radial_points, angular_points, *,
                              rotating_branch=False, gauss=False):
    count = rotating_count if rotating_branch else multiplicity
    samples = MeridionalQuadrature(radial_points, angular_points, gauss=gauss)
    sectors = {index for index in modes if min(index) >= 0}
    force = sampled_residual(modes, samples, frequency, scale_squared=F(0), amplitude=F(1), sectors=sectors)
    drift = {index: samples.vector(tuple(similarity_drift(part, index[1], frequency) for part in vector))
             for index, vector in modes.items() if min(index) >= 0}
    gradient, diffusion, production, tests = sampled_enstrophy_scales(
        modes, frequency, force, drift, samples, count=count, scale_squared=0)
    if gradient <= 0:
        print("vanishing sampled vorticity", flush=True)
        return
    computed_drift = sum(count(index) * inner(test, drift[index]) for index, test in tests.items())
    offset = diffusion - float(amplitude) * production
    print("quadrature grid", radial_points, angular_points,
          "drift pairing relative to its exact identity", 4 * computed_drift / gradient, flush=True)
    print("sampled squared length at zero amplitude", -4 * diffusion / gradient,
          "slope per unit amplitude", 4 * production / gradient, flush=True)
    print("sampled enstrophy squared length at amplitude", amplitude, "is", -4 * offset / gradient, flush=True)


def exact_enstrophy_scales(modes, frequency, amplitude=AMPLITUDE, *, rotating_branch=False, exact_force=None,
                          force_length=F(0)):
    assert all(modes.get((-m, -n)) == conjugate(v) for (m, n), v in modes.items())
    if rotating_branch:
        order = gcd(*(m for m, _ in modes))
        assert order and all(m == order * n for m, n in modes)
    else:
        assert all(modes.get((-m, n)) == reflected(v) for (m, n), v in modes.items())
    curls = {index: curl(vector, index, frequency) for index, vector in modes.items()}
    gradient, laplacian, pairing = interval(0), interval(0), interval(0)
    for index, vorticity in sorted(curls.items()):
        if min(index) < 0:
            continue
        count = (1 if index == (0, 0) else 2) if rotating_branch else multiplicity(index)
        test = curl(vorticity, index, frequency)
        force = (residual_coefficient(modes, index, frequency, curls, scale_squared=force_length, amplitude=amplitude)
                 if exact_force is None else exact_force.get(index, ZERO_VECTOR))
        gradient += count * norm_squared(vorticity)
        laplacian += count * norm_squared(test)
        pairing += count * spatial_inner(test, force)
        print("exact enstrophy pairing completed", index, flush=True)
    return gradient, laplacian, pairing - force_length * gradient / 4


def report_enstrophy_line_lower(modes, frequency, length_coefficient, viscosity, production):
    if production.low * production.high <= 0 or min(length_coefficient.low, viscosity.low) <= 0:
        return
    sign = 1 if production.low > 0 else -1
    rate = sign * production / length_coefficient
    threshold = viscosity / (sign * production)
    index = (0, 0)
    if index not in modes:
        return
    samples = MeridionalQuadrature(40, 16)
    center = F(round(10**6 * (threshold.low + threshold.high) / 2), 10**6)
    target = sampled_residual(modes, samples, frequency, scale_squared=F(0), amplitude=sign * center)[index]
    projection = MeridionalProjection((direction[index] for direction in rotating_mean_directions(frequency)), samples)
    test = projection.rational_projection(target)
    if test == ZERO_VECTOR:
        return
    assert divergence(test, index, frequency) == ZERO
    field = modes[index]
    diffusion = curl(curl(field, index, frequency), index, frequency)
    dilation = tuple(similarity_drift(part, 0, frequency) for part in field)
    force = residual_coefficient(modes, index, frequency, scale_squared=F(0), amplitude=F(sign))
    convection = add_vectors(force, real_scale(-1, diffusion))
    nonlinear_pairing = spatial_inner(convection, test)
    boundary = spatial_inner(diffusion, test) + threshold * nonlinear_pairing
    slope = nonlinear_pairing + rate * spatial_inner(dilation, test)
    if boundary.low <= 0 or slope.low < 0:
        print("the selected mean test did not certify a positive pairing along the enstrophy line", flush=True)
        return
    constant = PI.low**4 / (norm_squared(test).high**2 * rate.high**3)
    fourth_power = constant * boundary.low**4 * F(256, 27) * threshold.low
    linear = min(boundary.low / threshold.high, slope.low)
    fourth_power = max(fourth_power, constant * linear**4 * F(8**8, 27 * 5**5) * threshold.low**5)
    bound = isqrt(isqrt(fourth_power.numerator // fourth_power.denominator))
    print("certified physical residual lower bound for all enstrophy-balanced scales", bound, flush=True)


def report_exact_enstrophy(modes, frequency, amplitude, *, rotating_branch=False, enstrophy_line_lower=False,
                           exact_force=None, force_length=F(0)):
    gradient, laplacian, offset = exact_enstrophy_scales(modes, frequency, amplitude, rotating_branch=rotating_branch,
                                                       exact_force=exact_force, force_length=force_length)
    print("enstrophy length coefficient divided by pi squared", *rounded_enclosure(gradient / 4), flush=True)
    print("enstrophy defect at zero length divided by pi squared", *rounded_enclosure(offset), flush=True)
    production = (laplacian - offset) / amplitude
    if production.low * production.high > 0:
        print("exact boundary amplitude for positive enstrophy length", *rounded_enclosure(laplacian / production),
              "(required larger)" if production.low > 0 else "(required smaller)", flush=True)
    if gradient.low <= 0:
        return
    print("necessary enstrophy squared length", *rounded_enclosure(-4 * offset / gradient), flush=True)
    if offset.low > 0 and laplacian.high > 0:
        fourth_power = (4 * amplitude**4 * PI.low**4 * gradient.low**3 * offset.low
                        / (27 * laplacian.high**2))
        bound = isqrt(isqrt(fourth_power.numerator // fourth_power.denominator))
        print("certified physical residual lower bound at every positive length", bound, flush=True)
    if enstrophy_line_lower:
        report_enstrophy_line_lower(modes, frequency, gradient / 4, laplacian, production)


def report_enstrophy_dual(modes, frequency, offset_lower):
    assert all(modes.get((-m, n)) == reflected(v) and modes.get((-m, -n)) == conjugate(v)
               for (m, n), v in modes.items())
    gradient, drift, diffusion = interval(0), interval(0), interval(0)
    for index, velocity in sorted(modes.items()):
        if min(index) < 0:
            continue
        vorticity = curl(velocity, index, frequency)
        dilation = tuple(similarity_drift(part, index[1], frequency) for part in vorticity)
        laplacian = curl(curl(vorticity, index, frequency), index, frequency)
        count = multiplicity(index)
        gradient += count * norm_squared(vorticity)
        drift += count * norm_squared(dilation)
        diffusion += count * norm_squared(laplacian)
        print("adjoint enstrophy norm completed", index, flush=True)
    assert gradient.low > 0 and diffusion.high > 0 and drift.high > 0
    bound = min(offset_lower / sqrt_upper(gradient.high * diffusion.high),
                gradient.low / (4 * sqrt_upper(gradient.high * drift.high)))
    print("uniform relative free-inverse residual lower bound from supplied offset",
          rounded_enclosure(interval(bound), places=8)[0], flush=True)


def enstrophy_balanced_fit(direction, viscosity, convection, y_squared, z_squared, production):
    if min(y_squared, z_squared, production) <= 0:
        return None
    threshold = z_squared / production
    rate = 4 * production / y_squared
    boundary = [c + threshold*n for c, n in zip(viscosity, convection)]
    slope = [rate*d + n for d, n in zip(direction, convection)]
    a, b, c = inner(slope, slope), inner(slope, boundary), inner(boundary, boundary)
    if not c:
        return None
    if not a:
        stationary = [3*threshold]
    else:
        coefficients = [-3*threshold*c, c - 2*threshold*b, 6*b + threshold*a, 5*a]
        shell = 1 + max(abs(coefficient / coefficients[3]) for coefficient in coefficients[:3])
        stationary = cubic_roots_between(coefficients, 0, shell)
    choices = []
    for distance in stationary:
        amplitude = F(round((threshold + distance) * float(AMPLITUDE) * 10**6), 10**6)
        fraction = float(amplitude / AMPLITUDE)
        lambda_value = rate * (fraction - threshold)
        length_squared = F(round(lambda_value * 10**6), 10**6)
        if length_squared > 0:
            residual = [float(length_squared)*d + c + fraction*n for d, c, n in zip(direction, viscosity, convection)]
            score = fraction * sqrt(inner(residual, residual)) / float(length_squared)**0.75
            choices.append((score, amplitude, length_squared))
    return min(choices, default=None)


def fit_length(modes, frequency, balanced_amplitude=False, radial_points=40, angular_points=16, *, rotating_branch=False,
               gauss=False):
    count = rotating_count if rotating_branch else multiplicity
    if rotating_branch:
        order = gcd(*(m for m, _ in modes))
        assert order and all(m == order * n and modes.get((-m, -n)) == conjugate(vector)
                             for (m, n), vector in modes.items())
    samples = MeridionalQuadrature(radial_points, angular_points, gauss=gauss)
    force = sampled_residual(modes, samples, frequency)
    keys = sorted(index for index in force if min(index) >= 0)
    pressure = {key: rotating_projector(key, frequency, samples) if rotating_branch
                else MeridionalProjection(trace_pressure_basis(key, frequency), samples) for key in keys}
    initial = projected_samples(force, keys, pressure, samples, count=count)
    drift = {index: tuple(similarity_drift(part, index[1], frequency) for part in vector)
             for index, vector in modes.items()}
    drift_samples = sampled_modes(drift, samples)
    direction = projected_samples(drift_samples, keys, pressure, samples, count=count)
    constant = [value - float(SCALE_SQUARED) * term for value, term in zip(initial, direction)]
    optimum = best_length_squared(inner(direction, direction), inner(direction, constant), inner(constant, constant))

    def physical_score(length_squared):
        values = [a + float(length_squared) * b for a, b in zip(constant, direction)]
        return sqrt(inner(values, values)) / float(length_squared)**0.75

    original_score = physical_score(SCALE_SQUARED)
    if not original_score:
        print("sampled physical residual is zero at the input length", flush=True)
        return SCALE_SQUARED
    if physical_score(optimum) >= original_score:
        optimum = SCALE_SQUARED
    print("squared length scale", optimum, "relative sampled physical residual",
          physical_score(optimum) / original_score, flush=True)
    y_squared, z_squared, production, minus_laplacian = sampled_enstrophy_scales(modes, frequency, force, drift_samples,
                                                                              samples, count=count)
    average_enstrophy_scale = 4 * (production - z_squared) / y_squared if y_squared else None
    if average_enstrophy_scale is not None:
        print("sampled squared length from averaged enstrophy", average_enstrophy_scale, flush=True)
    if average_enstrophy_scale is not None and average_enstrophy_scale > 0:
        print("relative sampled physical residual at enstrophy scale",
              physical_score(average_enstrophy_scale) / original_score, flush=True)
    if balanced_amplitude:
        viscosity = projected_samples(minus_laplacian, keys, pressure, samples, count=count)
        sign = -1 if production < 0 else 1
        convection = [sign*(l - v) for l, v in zip(constant, viscosity)]
        fit = enstrophy_balanced_fit(direction, viscosity, convection, y_squared, z_squared, abs(production))
        if z_squared:
            print("sampled nonlinear enstrophy production relative to viscosity", production / z_squared, flush=True)
        if fit is None:
            print("no sampled enstrophy fit at positive squared length found", flush=True)
        else:
            score, amplitude, length_squared = fit
            print("sampled enstrophy threshold amplitude", float(AMPLITUDE) * z_squared / production, flush=True)
            print("sampled enstrophy-balanced amplitude", sign*amplitude, "squared length", length_squared,
                  "relative sampled physical residual", score / original_score, flush=True)
    return optimum


def meridional_value(polynomial, radius, vertical, root):
    assert root**2 == 1 + radius**2 + vertical**2
    value = F(0)
    for (exponent, k, j), coefficient in polynomial.items():
        twice_exponent = 2 * exponent
        assert twice_exponent.denominator == 1
        if j == 0 or vertical:
            value += coefficient * root**(-twice_exponent.numerator) * radius**k * vertical**j
    return value


def curl_evaluations(*vectors):
    points = ((F(3, 4), F(0), F(5, 4)), (F(4, 3), F(0), F(5, 3)), (F(16, 11), F(8, 11), F(21, 11)))
    for radius, vertical, root in points:
        for component, pairs in enumerate(zip(*vectors)):
            for part, polynomials in enumerate(zip(*pairs)):
                label = radius, vertical, ("radial", "azimuthal", "vertical")[component], ("real", "imaginary")[part]
                yield label, *(meridional_value(p, radius, vertical, root) for p in polynomials)


def rule_out_exact_length(initial, slope):
    first = None
    for label, intercept, direction in curl_evaluations(initial, slope):
        if intercept and not direction:
            print("length-independent nonzero curl coefficient", label, flush=True)
            return True
        if direction:
            zero = SCALE_SQUARED - intercept / direction
            if first is None:
                first = label, zero
            elif zero != first[1]:
                print("exactly distinct required scales", first[0], float(first[1]), label, float(zero), flush=True)
                return True
    return False


def rule_out_exact_scales(initial, drift, convection):
    equations = list(curl_evaluations(initial, drift, convection))
    for i, (label, residual, d, n) in enumerate(equations):
        for other_label, other_residual, other_d, other_n in equations[i+1:]:
            determinant = d * other_n - other_d * n
            if not determinant:
                continue
            length_change = (n * other_residual - other_n * residual) / determinant
            amplitude_change = (other_d * residual - d * other_residual) / determinant
            for check_label, check_residual, check_d, check_n in equations:
                defect = check_residual + check_d * length_change + check_n * amplitude_change
                if defect:
                    print("incompatible exact curl equations", label, other_label, check_label, flush=True)
                    print("required amplitude", float(AMPLITUDE * (1 + amplitude_change)),
                          "required squared length", float(SCALE_SQUARED + length_change),
                          "nonzero third defect", float(defect), flush=True)
                    return True
            return False
    return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--balance-amplitude", action="store_true")
    parser.add_argument("--radial-points", type=int, default=40)
    parser.add_argument("--angular-points", type=int, default=16)
    parser.add_argument("--gauss", action="store_true", help="use Gauss–Legendre quadrature for the sampled fit")
    parser.add_argument("--amplitude", type=F)
    parser.add_argument("--rotating-branch", action="store_true", help="use the rigid rotation and conjugation symmetry")
    parser.add_argument("--enstrophy-line-lower", action="store_true",
                        help="verify a uniform pressure-independent bound along the amplitude-length balance")
    obstruction = parser.add_mutually_exclusive_group()
    obstruction.add_argument("--rule-out-exact-length", action="store_true")
    obstruction.add_argument("--rule-out-exact-scales", action="store_true")
    obstruction.add_argument("--exact-enstrophy", action="store_true")
    obstruction.add_argument("--sample-enstrophy", action="store_true")
    obstruction.add_argument("--enstrophy-dual-offset", type=F, metavar="LOWER")
    args = parser.parse_args()
    if min(args.frequency, args.radial_points, args.angular_points) <= 0:
        parser.error("the phase frequency and quadrature sizes must be positive")
    if args.verify and args.balance_amplitude:
        parser.error("use --verify for the length-only selection")
    if args.amplitude is not None and (not (args.exact_enstrophy or args.sample_enstrophy) or not args.amplitude):
        parser.error("a nonzero custom amplitude is supported with --exact-enstrophy or --sample-enstrophy")
    if args.rotating_branch and (args.enstrophy_dual_offset is not None or args.rule_out_exact_length or args.rule_out_exact_scales):
        parser.error("this exact obstruction check requires the counterrotating symmetry")
    if args.enstrophy_line_lower and not args.exact_enstrophy:
        parser.error("the enstrophy line bound requires --exact-enstrophy")
    if args.enstrophy_dual_offset is not None and args.enstrophy_dual_offset <= 0:
        parser.error("the certified lower endpoint for the enstrophy offset must be positive")
    modes = read_checkpoint(args.checkpoint)
    if args.exact_enstrophy:
        report_exact_enstrophy(modes, args.frequency, args.amplitude or AMPLITUDE, rotating_branch=args.rotating_branch,
                               enstrophy_line_lower=args.enstrophy_line_lower)
    elif args.sample_enstrophy:
        report_sampled_enstrophy(modes, args.frequency, args.amplitude or AMPLITUDE, args.radial_points,
                                  args.angular_points, rotating_branch=args.rotating_branch, gauss=args.gauss)
    elif args.enstrophy_dual_offset is not None:
        report_enstrophy_dual(modes, args.frequency, args.enstrophy_dual_offset)
    elif args.rule_out_exact_length or args.rule_out_exact_scales:
        index = (19, 1)
        initial = curl(residual_coefficient(modes, index, args.frequency), index, args.frequency)
        drift = tuple(similarity_drift(part, index[1], args.frequency) for part in modes[index])
        slope = curl(drift, index, args.frequency)
        if args.rule_out_exact_length:
            excluded = rule_out_exact_length(initial, slope)
        else:
            viscosity = modes[index]
            for _ in range(3):
                viscosity = curl(viscosity, index, args.frequency)
            convection = add_vectors(initial, real_scale(-SCALE_SQUARED, slope), real_scale(-1, viscosity))
            excluded = rule_out_exact_scales(initial, slope, convection)
        if not excluded:
            print("no incompatible set of curl evaluations found", flush=True)
    else:
        scale_squared = fit_length(modes, args.frequency, args.balance_amplitude, args.radial_points, args.angular_points,
                                   rotating_branch=args.rotating_branch, gauss=args.gauss)
        if args.verify:
            verify_checkpoint(modes, args.frequency, scale_squared=scale_squared, rotating_branch=args.rotating_branch)
