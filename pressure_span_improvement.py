import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from core_profile_fit import multiplicity, pressure_gradients
from full_profile_residual import ZERO_VECTOR, curl, norm_squared, residual_coefficient, spatial_inner
from swirl_galerkin import AMPLITUDE, SCALE_SQUARED, solve
from trace_profile_fit import read_checkpoint
from vertical_wave_probe import PI


def pressure_span_lower_squared(force, index):
    gradients = list(pressure_gradients(index))
    assert all(curl(gradient, index) == ZERO_VECTOR for gradient in gradients)
    gram = []
    for a in gradients:
        row = [spatial_inner(a, b) for b in gradients]
        assert all(entry.low == entry.high for entry in row)
        gram.append([entry.low for entry in row])
    inverse_columns = [solve(gram, [F(i == j) for i in range(len(gram))]) for j in range(len(gram))]
    loads = [spatial_inner(force, a) for a in gradients]
    projection_energy = sum(inverse_columns[j][i] * loads[i] * loads[j]
                            for i in range(len(gram)) for j in range(len(gram)))
    minimum = max(F(0), norm_squared(force).low - projection_energy.high)
    lambda_upper = F("7.2802")
    assert lambda_upper**2 > SCALE_SQUARED
    return minimum * multiplicity(index) * AMPLITUDE**2 * PI.low**2 / (SCALE_SQUARED * lambda_upper)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("total_upper", type=F, help="certified norm upper bound after the original pressure fit")
    parser.add_argument("new_mode_upper", type=F, help="certified projected norm upper bound for the selected sector")
    args = parser.parse_args()
    if args.total_upper <= 0 or args.new_mode_upper < 0:
        parser.error("the original upper bound must be positive and the replacement bound nonnegative")
    index = (0, 2)
    modes = read_checkpoint(args.checkpoint)
    lower = pressure_span_lower_squared(residual_coefficient(modes, index), index)
    replaced = args.total_upper**2 - lower + args.new_mode_upper**2
    assert replaced >= 0
    print("original pressure span mode lower bound", isqrt(lower.numerator // lower.denominator), flush=True)
    print("combined projected residual upper bound", 1 + isqrt(replaced.numerator // replaced.denominator), flush=True)
