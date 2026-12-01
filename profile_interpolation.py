import argparse
from fractions import Fraction as F
from math import sqrt
from pathlib import Path

from core_profile_fit import MeridionalProjection, add_modes, positive_residual_keys, projected_samples, sampled_residual
from full_profile_residual import ZERO_VECTOR
from fundamental_wave_fit import MeridionalQuadrature, inner
from second_tail_correction import homogeneous
from trace_profile_fit import read_checkpoint, trace_pressure_basis, write_checkpoint
from verify_profile_checkpoint import verify_checkpoint


def evaluate(coefficients, value):
    result = 0.0
    for coefficient in reversed(coefficients):
        result = result * value + coefficient
    return result


def cubic_roots_between(coefficients, minimum, maximum):
    c, b, a = coefficients[1], 2 * coefficients[2], 3 * coefficients[3]
    if a:
        discriminant = b*b - 4*a*c
        turns = [(-b - sqrt(discriminant)) / (2*a), (-b + sqrt(discriminant)) / (2*a)] if discriminant >= 0 else []
    else:
        turns = [-c/b] if b else []
    splits = [minimum, *sorted(t for t in turns if minimum < t < maximum), maximum]
    return bracketed_roots(coefficients, splits)


def bracketed_roots(coefficients, splits):
    roots = [point for point in splits if evaluate(coefficients, point) == 0]
    for left, right in zip(splits, splits[1:]):
        left_sign = evaluate(coefficients, left)
        right_sign = evaluate(coefficients, right)
        if left_sign and right_sign and (left_sign < 0) != (right_sign < 0):
            for _ in range(48):
                middle = (left + right) / 2
                value = evaluate(coefficients, middle)
                if (value < 0) == (left_sign < 0):
                    left = middle
                else:
                    right = middle
            roots.append((left + right) / 2)
    return roots


def quartic_roots_between(coefficients, minimum, maximum):
    derivative = [i * coefficients[i] for i in range(1, 5)]
    turns = cubic_roots_between(derivative, minimum, maximum)
    return bracketed_roots(coefficients, sorted({minimum, maximum, *turns}))


def minimum_quartic(coefficients, maximum):
    derivative = [i * coefficients[i] for i in range(1, 5)]
    options = [0.0, maximum, *cubic_roots_between(derivative, 0.0, maximum)]
    return min(options, key=lambda value: evaluate(coefficients, value))


def quadratic_norm_coefficients(before, linear, quadratic):
    return [inner(before, before), 2 * inner(before, linear),
            inner(linear, linear) + 2 * inner(before, quadratic),
            2 * inner(linear, quadratic), inner(quadratic, quadratic)]


def fit_between(left, right, frequency, maximum):
    for index in left.keys() | right.keys():
        assert homogeneous(left.get(index, ZERO_VECTOR), 1) == homogeneous(right.get(index, ZERO_VECTOR), 1)
    step = add_modes(right, left, -1)
    keys = positive_residual_keys(left.keys() | right.keys())
    samples = MeridionalQuadrature(40, 16)
    pressure = {key: MeridionalProjection(trace_pressure_basis(key, frequency), samples) for key in keys}

    def projected(modes):
        return projected_samples(sampled_residual(modes, samples, frequency), keys, pressure, samples)

    before = projected(left)
    forward = projected(right)
    backward = projected(add_modes(left, step, -1))
    linear = [(a - b) / 2 for a, b in zip(forward, backward)]
    quadratic = [(a + b) / 2 - c for a, b, c in zip(forward, backward, before)]
    coefficients = quadratic_norm_coefficients(before, linear, quadratic)
    predicted = minimum_quartic(coefficients, float(maximum))
    factor = min(maximum, max(F(0), F(round(predicted * 10**10), 10**10)))
    candidate = add_modes(left, step, factor)
    checked = projected(candidate)
    options = [(inner(before, before), F(0), left), (inner(checked, checked), factor, candidate)]
    if maximum >= 1:
        options.append((inner(forward, forward), F(1), right))
    score, chosen_factor, chosen = min(options, key=lambda option: option[0])
    print("interpolation factor", chosen_factor, "sampled residual score", sqrt(score),
          "compared with factors zero and one", sqrt(coefficients[0]), sqrt(inner(forward, forward)), flush=True)
    return chosen


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--frequency", type=F, required=True)
    parser.add_argument("--maximum", type=F, default=F(2))
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if min(args.frequency, args.maximum) <= 0:
        parser.error("frequency and maximum step must be positive")
    fitted = fit_between(read_checkpoint(args.left), read_checkpoint(args.right), args.frequency, args.maximum)
    write_checkpoint(args.output, fitted)
    if args.verify:
        verify_checkpoint(fitted, args.frequency)
