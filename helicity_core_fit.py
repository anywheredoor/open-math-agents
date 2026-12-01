import argparse
from fractions import Fraction as F
from math import isfinite, pi, sqrt
from pathlib import Path

from core_profile_fit import (
    MeridionalProjection, add_modes, complex_parts, multiplicity, positive_residual_keys, projected_samples,
    radial_envelope, sampled_linearization, sampled_modes, sampled_residual,
)
from counterrotating_mean_probe import FREQUENCY
from full_profile_residual import ZERO, ZERO_VECTOR, curl, divergence, similarity_drift
from fundamental_wave_fit import MeridionalQuadrature, gram_matrix, inner
from helicity_profile_probe import helicity_moments
from modal_response_fit import enstrophy_inner, sampled_minus_laplacian
from preconditioned_profile_residual import free_action
from profile_interpolation import cubic_roots_between, quartic_roots_between
from second_tail_correction import homogeneous
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED
from trace_profile_fit import read_checkpoint, trace_pressure_basis, write_checkpoint
from vertical_wave_probe import apply
from vorticity_response_probe import localized_vorticity


MEAN = (0, 0)


def balance_pairing(delta, linear_first, linear_second, mixed, first):
    denominator = linear_second + first*mixed
    return (delta - first*linear_first) / denominator if denominator else None


def vertical_parity(vector, parity):
    return tuple(apply(lambda polynomial: {key: value for key, value in polynomial.items()
                                           if (key[2] + (axis == 2)) % 2 == parity}, part)
                 for axis, part in enumerate(vector))


def helical_pairs(modes, frequency, powers, fundamental):
    for power in powers:
        if fundamental:
            localized = {index: localized_vorticity(v, index, frequency, power) for index, v in modes.items()
                         if tuple(map(abs, index)) == (19, 1)}
            seeds = [((power, parity), {index: vertical_parity(v, parity) for index, v in localized.items()})
                     for parity in (0, 1)]
        else:
            swirl = ZERO, (radial_envelope(F(power), 1, 1, 0), {}), ZERO
            seeds = [(power, {MEAN: swirl})]
        for label, first in seeds:
            if not any(v != ZERO_VECTOR for v in first.values()):
                continue
            second = {index: curl(v, index, frequency) for index, v in first.items()}
            yield label, (first, second)


def subtract_samples(total, linear):
    return {index: [x - y for x, y in zip(values, linear[index])] if index in linear else values
            for index, values in total.items()}


def amplitude_fraction(enstrophy_full, enstrophy_free):
    nonlinear = enstrophy_full - enstrophy_free
    if not nonlinear:
        return None
    factor = -enstrophy_free / nonlinear
    return factor if factor and isfinite(factor) else None


def polynomial_product(left, right):
    product = [0.0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def enstrophy_quadratic(enstrophy):
    base, first, second = enstrophy
    return (base[0], base[1] + first[0], base[2] + second[0], base[3] + first[1],
            base[4] + first[2] + second[1], base[5] + second[2])


def fixed_scale_roots(enstrophy, delta, linear_helicity, mixed, magnitude):
    e0, ea, eb, eaa, eab, ebb = enstrophy_quadratic(enstrophy)
    numerator = [delta, -linear_helicity[0] * magnitude]
    denominator = [linear_helicity[1], mixed * magnitude]
    terms = (polynomial_product([e0, ea*magnitude, eaa*magnitude**2], polynomial_product(denominator, denominator)),
             polynomial_product([eb, eab*magnitude], polynomial_product(numerator, denominator)),
             polynomial_product([ebb], polynomial_product(numerator, numerator)))
    polynomial = [sum(term[k] for term in terms if k < len(term)) for k in range(5)]
    return quartic_roots_between(polynomial, -8.0, 8.0)


def variable_length_roots(enstrophy, drift_pairing, bulk, linear_helicity, mixed, trace, reference, first, second_scale):
    def in_second(coefficients):
        c0, ca, cb, caa, cab, cbb = coefficients
        return [c0 + first*ca + first*first*caa, (cb + first*cab)*second_scale, cbb*second_scale**2]

    scale = pi / float(trace)
    intercept = scale * (bulk + first*linear_helicity[0])
    slope = scale * (linear_helicity[1] + first*mixed) * second_scale
    defect = polynomial_product([intercept - reference, slope], in_second(drift_pairing))
    for i, value in enumerate(in_second(enstrophy)):
        defect[i] += value
    last = max((i for i, value in enumerate(defect) if value), default=0)
    if last:
        bound = 1 + max(abs(value / defect[last]) for value in defect[:last])
        roots = cubic_roots_between(defect, -bound, bound) if isfinite(bound) else []
    else:
        roots = [0.0] if not defect[0] else []
    return [(parameter*second_scale, intercept + slope*parameter) for parameter in roots
            if 0 < intercept + slope*parameter < float("inf")]


def fit_helical_pair(modes, frequency, scale_squared, samples, powers, fundamental=False, jointly_balanced=False,
                      fixed_scales=False, variable_length=False):
    trace, bulk = helicity_moments(modes, frequency, samples)
    target = float(scale_squared * trace) / pi
    if variable_length and not trace:
        print("the leading helicity vanishes, so helicity cannot determine the length", flush=True)
        return modes
    if bulk == target and not (jointly_balanced or fixed_scales or variable_length):
        print("sampled helicity balance already holds", flush=True)
        return modes
    pairs = list(helical_pairs(modes, frequency, powers, fundamental))
    if not pairs:
        print("no nonzero helical pair available", flush=True)
        return modes
    initial = sampled_residual(modes, samples, frequency, scale_squared)
    keys = positive_residual_keys(set(modes).union(*(pair[0] for _, pair in pairs)))
    pressure = {index: MeridionalProjection(trace_pressure_basis(index, frequency), samples) for index in keys}
    baseline = projected_samples(initial, keys, pressure, samples)
    score_initial = sqrt(inner(baseline, baseline))
    if not score_initial:
        print("sampled momentum residual is zero at the starting shape", flush=True)
        return modes
    size = len(samples.points)
    weight = 2 / size
    base_laplacian = sampled_minus_laplacian(modes, samples, frequency)
    base_vorticity = {index: samples.vector(curl(v, index, frequency)) for index, v in modes.items()}
    background = {index: (complex_parts(samples.vector(v), size), complex_parts(base_vorticity[index], size))
                  for index, v in modes.items()}
    choices = []

    def sampled_free(flow):
        return {index: samples.vector(free_action(v, index, 1, frequency, scale_squared)) for index, v in flow.items()}

    def sampled_drift(flow):
        return sampled_modes({index: tuple(similarity_drift(part, index[1], frequency) for part in v)
                              for index, v in flow.items()}, samples)

    free_base = [sampled_free(modes)] if jointly_balanced else []
    drift_base = [sampled_drift(modes)] if variable_length else []
    print("sampled bulk helicity", bulk, "required bulk helicity", target,
          "sampled enstrophy defect", enstrophy_inner(base_laplacian, initial), flush=True)
    for label, flows in pairs:
        assert all(divergence(v, index, frequency) == ZERO and homogeneous(v, 1) == ZERO_VECTOR
                   for flow in flows for index, v in flow.items())
        minus_laplacians = [sampled_minus_laplacian(flow, samples, frequency) for flow in flows]
        dissipation = sum(multiplicity(index) * inner(part, part) for index, part in minus_laplacians[0].items())
        vorticities = [{index: samples.vector(curl(v, index, frequency)) for index, v in flow.items()} for flow in flows]
        linear_helicity = [-weight * (enstrophy_inner(base_laplacian, v) + enstrophy_inner(lap, base_vorticity))
                           for v, lap in zip(vorticities, minus_laplacians)]
        nonlinear_helicity = -weight * (enstrophy_inner(minus_laplacians[0], vorticities[1])
                                        + enstrophy_inner(minus_laplacians[1], vorticities[0]))

        linear_force = [sampled_linearization(background, flow, samples, frequency, scale_squared) for flow in flows]
        free_force = list(map(sampled_free, flows))
        square_force = [subtract_samples(sampled_residual(flow, samples, frequency, scale_squared), free)
                        for flow, free in zip(flows, free_force)]
        first_background = {index: (complex_parts(samples.vector(v), size), complex_parts(vorticities[0][index], size))
                            for index, v in flows[0].items()}
        mixed = sampled_linearization(first_background, flows[1], samples, frequency, scale_squared)
        mixed_force = subtract_samples(mixed, free_force[1])
        force_terms = [initial, *linear_force, square_force[0], mixed_force, square_force[1]]
        if jointly_balanced:
            force_terms.extend([*free_base, *free_force])
        if variable_length:
            force_terms.extend([*drift_base, *map(sampled_drift, flows)])
        gram = gram_matrix([baseline, *(projected_samples(term, keys, pressure, samples) for term in force_terms[1:])])
        enstrophy = [[enstrophy_inner(lap, term) for term in force_terms]
                     for lap in (base_laplacian, *minus_laplacians)]
        action_ratio = gram[2][2] / gram[1][1] if min(gram[2][2], gram[1][1]) > 0 else 1
        characteristic = abs(target - bulk) or abs(bulk) or 1
        magnitude = sqrt(characteristic / (2 * weight * dissipation)) * action_ratio**0.25
        if variable_length:
            fixed_defect = enstrophy_quadratic(enstrophy)
            base, first, second = [row[6:] for row in enstrophy]
            drift_pairing = (base[0], base[1] + first[0], base[2] + second[0], first[1],
                             first[2] + second[1], second[2])

        if fixed_scales:
            multiples = fixed_scale_roots(enstrophy, target - bulk, linear_helicity, nonlinear_helicity, magnitude)
            print("helical pair", label, "sampled simultaneous balance factors", multiples, flush=True)
        elif fundamental:
            multiples = (i / 8 for i in range(-32, 33))
        else:
            multiples = (0, .25, -.25, .5, -.5, 1, -1, 2, -2, 4, -4)
        count_before = len(choices)
        for multiple in multiples:
            a = F(round(multiple * magnitude * 10**10), 10**10)
            if variable_length:
                parameters = variable_length_roots(fixed_defect, drift_pairing, bulk, linear_helicity,
                                                   nonlinear_helicity, trace, float(scale_squared), float(a),
                                                   magnitude / sqrt(action_ratio))
            else:
                proposed_b = balance_pairing(target - bulk, *linear_helicity, nonlinear_helicity, float(a))
                parameters = [] if proposed_b is None else [(proposed_b, float(scale_squared))]
            for proposed_b, proposed_length in parameters:
                if not isfinite(proposed_b):
                    continue
                b = F(round(F(str(proposed_b)) * 10**10), 10**10)
                length = F(str(proposed_length)).limit_denominator(10**8) if variable_length else scale_squared
                if not length:
                    continue
                x, y = float(a), float(b)
                coefficients = [1, x, y, x*x, x*y, y*y]
                amplitude = AMPLITUDE
                if jointly_balanced:
                    full = inner([1, x, y], [inner(coefficients, row[:6]) for row in enstrophy])
                    free = inner([1, x, y], [inner([1, x, y], row[6:]) for row in enstrophy])
                    factor = amplitude_fraction(full, free)
                    if factor is None:
                        continue
                    proposed_amplitude = factor * float(AMPLITUDE)
                    if not isfinite(proposed_amplitude):
                        continue
                    amplitude = F(round(F(str(proposed_amplitude)) * 10**8), 10**8)
                    if not amplitude:
                        continue
                    factor = float(amplitude / AMPLITUDE)
                    coefficients = [factor * value for value in coefficients] + [(1 - factor)*value for value in (1, x, y)]
                if variable_length:
                    coefficients.extend(float(length - scale_squared)*value for value in (1, x, y))
                physical_factor = abs(float(amplitude / AMPLITUDE)) * float(scale_squared / length)**0.75
                score = physical_factor * sqrt(max(0., inner(coefficients, [inner(coefficients, row) for row in gram])))
                defect = inner([1, x, y], [inner(coefficients, row) for row in enstrophy])
                choices.append((score, abs(defect), label, a, b, amplitude, length, flows))
        print("helical pair", label, "sampled mixed helicity", nonlinear_helicity,
              "admissible sampled trials", len(choices) - count_before, flush=True)
    if not choices:
        print("no admissible balance in the sampled pairs", flush=True)
        return modes
    score, defect, label, a, b, amplitude, length, flows = min(choices, key=lambda trial: trial[:2])
    candidate = add_modes(add_modes(modes, flows[0], a), flows[1], b)
    selected_force = sampled_residual(candidate, samples, frequency, length, amplitude)
    checked = projected_samples(selected_force, keys, pressure, samples)
    new_trace, new_bulk = helicity_moments(candidate, frequency, samples)
    assert new_trace == trace
    print("selected helical pair", label, "first coefficient", a, "curl coefficient", b,
          "amplitude", amplitude, "squared length", length, flush=True)
    direct_ratio = (abs(float(amplitude / AMPLITUDE)) * float(scale_squared / length)**0.75
                    * sqrt(inner(checked, checked)) / score_initial)
    print("modeled residual ratio", score / score_initial, "direct sampled ratio", direct_ratio,
          "modeled absolute enstrophy deficit", defect, "direct enstrophy defect",
          enstrophy_inner(sampled_minus_laplacian(candidate, samples, frequency), selected_force), flush=True)
    print("direct sampled bulk helicity", new_bulk, "target", float(length * trace) / pi, flush=True)
    return candidate


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frequency", type=F, default=FREQUENCY)
    parser.add_argument("--scale-squared", type=F, default=SCALE_SQUARED)
    parser.add_argument("--powers", type=int, nargs="+", default=(3, 4, 6))
    parser.add_argument("--fundamental", action="store_true")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--joint-balance", action="store_true")
    choice.add_argument("--fixed-scales", action="store_true")
    choice.add_argument("--variable-length", action="store_true")
    args = parser.parse_args()
    if min(args.frequency, args.scale_squared) <= 0 or min(args.powers) < (1 if args.fundamental else 3):
        parser.error("use positive frequency, scale and cutoff powers, with steady swirl powers at least three")
    if (args.fixed_scales or args.variable_length) and not args.fundamental:
        parser.error("the fixed-amplitude balance modes require fundamental responses")
    shape = read_checkpoint(args.checkpoint)
    fitted = fit_helical_pair(shape, args.frequency, args.scale_squared, MeridionalQuadrature(32, 12), args.powers,
                             args.fundamental, args.joint_balance, args.fixed_scales, args.variable_length)
    write_checkpoint(args.output, fitted)
