import Mathlib

namespace BSD.MellinOldformCorrection

/-- The Mellin multiplier of a difference of two opposite translations. -/
noncomputable def differenceMultiplier (a z : ℂ) : ℂ :=
  Complex.exp (a * z) - Complex.exp ((-a) * z)

theorem differenceMultiplier_analytic (a : ℂ) :
    AnalyticAt ℂ (differenceMultiplier a) 0 := by
  unfold differenceMultiplier
  fun_prop

theorem differenceMultiplier_order {a : ℂ} (ha : a ≠ 0) :
    meromorphicOrderAt (differenceMultiplier a) 0 = 1 := by
  have hplus : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
  have hminus : HasDerivAt (fun z : ℂ => Complex.exp ((-a) * z)) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-a)).cexp
  have hderiv : deriv (differenceMultiplier a) 0 ≠ 0 := by
    rw [show deriv (differenceMultiplier a) 0 = a - -a from (hplus.sub hminus).deriv]
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (by norm_num) ha
  have h := differenceMultiplier_analytic a
  rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [differenceMultiplier]) hderiv]
  rfl

/-- A higher-order correction has exactly the original central order. -/
theorem add_correction_preserves_order {H J : ℂ → ℂ} {a : ℂ} {k : ℕ}
    (ha : a ≠ 0) (hJ : MeromorphicAt J 0) (hJorder : meromorphicOrderAt J 0 = 0)
    (hsmall : meromorphicOrderAt H 0 < k) :
    meromorphicOrderAt (H + (differenceMultiplier a) ^ k * J) 0 =
      meromorphicOrderAt H 0 := by
  have hd := (differenceMultiplier_analytic a).meromorphicAt
  apply meromorphicOrderAt_add_eq_left_of_lt ((hd.pow k).mul hJ)
  rwa [meromorphicOrderAt_mul (hd.pow k) hJ, meromorphicOrderAt_pow hd,
    differenceMultiplier_order ha, hJorder, mul_one, add_zero]

theorem congruent_curve_residues :
    (5 : ℕ) ^ 12 % 169 = 14 ∧ (7 : ℕ) ^ 12 % 169 = 118 ∧
      (17 : ℕ) ^ 12 % 169 = 118 ∧ (97 : ℕ) ^ 12 % 169 = 157 := by
  decide

theorem control_euler_factor_cancellation :
    7 * (96 - 40 * Complex.I) - 8 * (252 + 64 * Complex.I) +
      12 * (112 + 66 * Complex.I) = 0 := by
  ring

noncomputable section

open scoped BigOperators

private def jet (buckets : Fin 13 → ZMod 13) (degree : ℕ) : ZMod 13 :=
  ∑ t : Fin 13, (t.val.choose degree : ZMod 13) * buckets t

private def combinedSecond (buckets : Fin 13 → ZMod 13)
    (inverseRoot shift binomial : ZMod 13) : ZMod 13 :=
  inverseRoot ^ 2 * (jet buckets 2 + 7 * (shift * jet buckets 1 + binomial * jet buckets 0))

theorem control_second_coefficients :
    combinedSecond ![4, 9, 4, 1, 12, 4, 12, 1, 1, 12, 4, 12, 1] 11 (-4) 10 = 11 ∧
    combinedSecond ![4, 12, 0, 0, 12, 4, 9, 9, 8, 4, 8, 9, 9] 2 (-7) 28 = 5 ∧
    combinedSecond ![6, 4, 9, 5, 0, 11, 11, 0, 5, 9, 4, 6, 4] 10 0 0 = 1 := by
  decide

theorem control_fourth_coefficient :
    ((7 * 11 - 8 * 5 + 12 : ZMod 13) * (10 : ZMod 13) ^ 2 * 7) = 6 := by
  decide

end

end BSD.MellinOldformCorrection

#print axioms BSD.MellinOldformCorrection.add_correction_preserves_order
#print axioms BSD.MellinOldformCorrection.congruent_curve_residues
#print axioms BSD.MellinOldformCorrection.control_second_coefficients
#print axioms BSD.MellinOldformCorrection.control_fourth_coefficient
