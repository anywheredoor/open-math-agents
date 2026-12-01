import Mathlib

namespace BSD.NearCentralPrimeProbe

/-- Multiplication by the Mellin coordinate leaves the indicated opposite-pair
contribution when the even weight takes the same value at both poles. -/
theorem opposite_residue_pair (ξ w large small : ℂ) :
    (-ξ * w / 2) * large + (ξ * w / 2) * small =
      -(ξ * w / 2) * (large - small) := by
  ring

theorem real_pair_neg {ξ w t : ℝ} (hξ : 0 < ξ) (hw : 0 < w) (ht : 0 < t) :
    -(ξ * w / 2) * (Real.exp (ξ * t) - Real.exp (-(ξ * t))) < 0 := by
  have htime : 0 < ξ * t := mul_pos hξ ht
  have hexp : Real.exp (-(ξ * t)) < Real.exp (ξ * t) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos hξ hw) zero_lt_two))
    (sub_pos.mpr hexp)

/-- Rounding to an integer logarithmic scale moves the phase by at most
one half, which preserves a negative sine bounded away from zero. -/
theorem rounded_phase_sin_le {phase : ℝ} (k : ℕ)
    (h : |phase - (3 * Real.pi / 2 + (k : ℝ) * (2 * Real.pi))| ≤ 1 / 2) :
    Real.sin phase ≤ -(1 / 2) := by
  let error := phase - (3 * Real.pi / 2 + (k : ℝ) * (2 * Real.pi))
  have hphase : phase = ((error + Real.pi / 2) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    dsimp only [error]
    ring
  have hsine : Real.sin phase = -(Real.cos error) := by
    rw [hphase, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]
  have habs : |error| ≤ |(1 / 2 : ℝ)| := by
    simpa only [error, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h
  have hsquare : error ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr habs
  have hcos := Real.one_sub_sq_div_two_le_cos (x := error)
  rw [hsine]
  nlinarith

#print axioms opposite_residue_pair
#print axioms real_pair_neg
#print axioms rounded_phase_sin_le

end BSD.NearCentralPrimeProbe
