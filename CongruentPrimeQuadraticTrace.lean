import Mathlib

namespace BSD.CongruentPrimeQuadraticTrace

variable {K : Type*} [Field K]

/-- Intersecting the line through a nonzero point of order two with the cubic. -/
theorem chord_factor (e m x : K) (he : e ^ 3 = e) :
    x ^ 3 - x - (m * (x - e)) ^ 2 =
      (x - e) * (x ^ 2 + (e - m ^ 2) * x + (e ^ 2 - 1 + e * m ^ 2)) := by
  linear_combination he

theorem chord_discriminant (e m x : K)
    (hx : x ^ 2 + (e - m ^ 2) * x + (e ^ 2 - 1 + e * m ^ 2) = 0) :
    (2 * x + e - m ^ 2) ^ 2 = m ^ 4 - 6 * e * m ^ 2 + 4 - 3 * e ^ 2 := by
  linear_combination 4 * hx

theorem slope_numerator :
    (20 : ℤ) ^ 4 + 6 * 20 ^ 2 * 17 ^ 2 + 17 ^ 4 = 937121 := by
  norm_num

theorem convert_sum_of_fourth_powers (u v : ℤ) :
    (u + v) ^ 4 + 6 * (u + v) ^ 2 * (u - v) ^ 2 + (u - v) ^ 4 =
      8 * (u ^ 4 + v ^ 4) := by
  ring

theorem three_known_trace_discriminants :
    (106 : ℤ) ^ 4 + 6 * 106 ^ 2 * 39 ^ 2 + 39 ^ 4 = 799657 * 17 ^ 2 ∧
    (20 : ℤ) ^ 4 + 6 * 20 ^ 2 * 17 ^ 2 + 17 ^ 4 = 937121 ∧
    (78 : ℤ) ^ 4 + 6 * 78 ^ 2 * 77 ^ 2 + 77 ^ 4 = 998617 * 17 ^ 2 := by
  norm_num

theorem gaussian_square_norm (a b r s : ℤ) :
    (a * (r ^ 2 - s ^ 2) - 2 * b * r * s) ^ 2 +
      (b * (r ^ 2 - s ^ 2) + 2 * a * r * s) ^ 2 =
      (a ^ 2 + b ^ 2) * (r ^ 2 + s ^ 2) ^ 2 := by
  ring

theorem affine_reduction_counts :
    Fintype.card {p : ZMod 3 × ZMod 3 // p.2 ^ 2 = p.1 ^ 3 - p.1} = 3 ∧
      Fintype.card {p : ZMod 5 × ZMod 5 // p.2 ^ 2 = p.1 ^ 3 - p.1} = 7 := by
  decide

private def gaussianQuartic (x z : ℤ) : ℤ :=
  -7573093825 * x ^ 4 + 74836801572 * x ^ 3 * z - 267016320870 * x ^ 2 * z ^ 2 +
    426208060772 * x * z ^ 3 - 254823098465 * z ^ 4

private def reducedQuartic (x z : ℤ) : ℤ :=
  93745 * x ^ 4 + 88912 * x ^ 3 * z - 130560 * x ^ 2 * z ^ 2 +
    1944272 * x * z ^ 3 - 8922065 * z ^ 4

theorem gaussian_quartic_change (x z : ℤ) :
    gaussianQuartic (13 * x) (5 * x + 8 * z) = 10816 ^ 2 * reducedQuartic x z := by
  unfold gaussianQuartic reducedQuartic
  ring

variable [CharZero K]

def chordX (s : K) : K := (689 + s) / 578

def chordY (s : K) : K := (-20 / 17) * (chordX s + 1)

theorem explicit_point (s : K) (hs : s ^ 2 = 937121) :
    chordY s ^ 2 = chordX s ^ 3 - chordX s := by
  have hquad :
      chordX s ^ 2 + (-1 - (-20 / 17 : K) ^ 2) * chordX s -
        (-20 / 17 : K) ^ 2 = 0 := by
    unfold chordX
    linear_combination (1 / 334084 : K) * hs
  have hfactor := chord_factor (-1 : K) (-20 / 17) (chordX s) (by norm_num)
  unfold chordY
  linear_combination -hfactor -
    (chordX s + 1) * hquad

theorem distinct_chord_points (s : K) (hs : s ^ 2 = 937121) :
    chordX s ≠ chordX (-s) := by
  intro h
  have hs_zero : s = 0 := by
    unfold chordX at h
    linear_combination (289 : K) * h
  simp [hs_zero] at hs

end BSD.CongruentPrimeQuadraticTrace

#print axioms BSD.CongruentPrimeQuadraticTrace.chord_factor
#print axioms BSD.CongruentPrimeQuadraticTrace.chord_discriminant
#print axioms BSD.CongruentPrimeQuadraticTrace.slope_numerator
#print axioms BSD.CongruentPrimeQuadraticTrace.convert_sum_of_fourth_powers
#print axioms BSD.CongruentPrimeQuadraticTrace.three_known_trace_discriminants
#print axioms BSD.CongruentPrimeQuadraticTrace.gaussian_square_norm
#print axioms BSD.CongruentPrimeQuadraticTrace.affine_reduction_counts
#print axioms BSD.CongruentPrimeQuadraticTrace.gaussian_quartic_change
#print axioms BSD.CongruentPrimeQuadraticTrace.explicit_point
#print axioms BSD.CongruentPrimeQuadraticTrace.distinct_chord_points
