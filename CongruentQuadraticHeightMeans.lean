import Mathlib

/-! Local algebra for recovering the congruent-number newform from quadratic Heegner height means. -/

namespace BSD.CongruentQuadraticHeightMeans

theorem companion_split_congruences {D u v : ℤ}
    (htwo : D ≡ 1 [ZMOD 8]) (hfive : D ≡ u ^ 2 [ZMOD 5])
    (hseven : D ≡ v ^ 2 [ZMOD 7]) :
    1649 * D ≡ 1 [ZMOD 8] ∧
      1649 * D ≡ (2 * u) ^ 2 [ZMOD 5] ∧
      1649 * D ≡ (2 * v) ^ 2 [ZMOD 7] := by
  constructor
  · simpa using (show (1649 : ℤ) ≡ 1 [ZMOD 8] by decide).mul htwo
  constructor
  · have h := (show (1649 : ℤ) ≡ 4 [ZMOD 5] by decide).mul hfive
    convert h using 1
    ring
  · have h := (show (1649 : ℤ) ≡ 4 [ZMOD 7] by decide).mul hseven
    convert h using 1
    ring

noncomputable def localRatio (p a : ℝ) : ℝ :=
  p ^ 2 * a / ((p + 1) * (p ^ 2 + p + 1) - a ^ 2)

theorem ratio_denominator_pos {p a : ℝ} (hp : 3 ≤ p) (ha : a ^ 2 ≤ 4 * p) :
    0 < (p + 1) * (p ^ 2 + p + 1) - a ^ 2 := by
  have hp' : 0 < p := by linarith
  have hprod : 0 ≤ p * (p - 1) := mul_nonneg hp'.le (by linarith)
  nlinarith [pow_pos hp' 3]

theorem localRatio_neg (p a : ℝ) : localRatio p (-a) = -localRatio p a := by
  simp [localRatio, neg_div]

/-- The inverse bias is at most `p` at a nonzero split trace. -/
theorem localRatio_abs_lower {p a : ℝ} (hp : 3 ≤ p) (ha : a ^ 2 ≤ 4 * p)
    (ha' : 2 ≤ |a|) : 1 / p ≤ |localRatio p a| := by
  have hp' : 0 < p := by linarith
  have hdenom := ratio_denominator_pos hp ha
  have hdiff : 0 ≤ p - 3 := sub_nonneg.mpr hp
  have hpoly : (p + 1) * (p ^ 2 + p + 1) ≤ 2 * p ^ 3 := by
    have heq : 2 * p ^ 3 - (p + 1) * (p ^ 2 + p + 1) =
        (p - 3) ^ 3 + 7 * (p - 3) ^ 2 + 13 * (p - 3) + 2 := by ring
    apply sub_nonneg.mp
    rw [heq]
    positivity
  unfold localRatio
  rw [abs_div, abs_of_pos hdenom, abs_mul, abs_of_nonneg (sq_nonneg p)]
  apply (div_le_div_iff₀ hp' hdenom).mpr
  calc
    1 * ((p + 1) * (p ^ 2 + p + 1) - a ^ 2) ≤ (p + 1) * (p ^ 2 + p + 1) :=
      by nlinarith [sq_nonneg a]
    _ ≤ 2 * p ^ 3 := hpoly
    _ ≤ p ^ 2 * |a| * p := by
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_right ha' (pow_nonneg hp'.le 3))

private def traceByCount (d : ℤ) (p : ℕ) : ℤ :=
  let affine := ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    (y : ℤ) ^ 2 % p == ((x : ℤ) ^ 3 - d ^ 2 * x) % p).length
  (p : ℤ) - affine

theorem witness_point_traces :
    traceByCount 57715 13 = -6 ∧ traceByCount 57715 29 = -10 ∧
      traceByCount 57715 37 = 2 := by
  decide

theorem witness_height_biases :
    localRatio 13 (-6) = -169 / 421 ∧
      localRatio 29 (-10) = -841 / 2603 ∧
      localRatio 37 2 = 1369 / 26731 := by
  norm_num [localRatio]

/-- An anti-invariant point over `ℚ(√(mD))` transfers to the target over `ℚ(√D)`.
The second coordinate is written with its square-root factor removed. -/
theorem transfer_twisted_point {m D x y : ℚ}
    (h : (m * D) * y ^ 2 = x ^ 3 - 35 ^ 2 * x) :
    D * (m ^ 2 * y) ^ 2 = (m * x) ^ 3 - (35 * m) ^ 2 * (m * x) := by
  linear_combination m ^ 3 * h

#print axioms companion_split_congruences
#print axioms localRatio_abs_lower
#print axioms witness_point_traces
#print axioms witness_height_biases
#print axioms transfer_twisted_point

end BSD.CongruentQuadraticHeightMeans
