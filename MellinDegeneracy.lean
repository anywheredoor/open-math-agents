import Mathlib

/-! The Mellin transform of weight-two level degeneracy. This identifies the
oldforms underlying the Euler-factor comparison for 234446.a1. -/

namespace BSD.MellinDegeneracy

open Complex Set

/-- The pullback of a weight-two differential under dilation. -/
noncomputable def dilate (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := (a : ℂ) • f (a * t)

theorem mellin_dilate {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (s : ℂ) :
    mellin (dilate a f) s = (a : ℂ) ^ (1 - s) * mellin f s := by
  unfold dilate
  rw [mellin_const_smul, mellin_comp_mul_left f s ha]
  simp only [smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    _ = (a : ℂ) ^ (1 : ℂ) * (a : ℂ) ^ (-s) := by rw [cpow_one]
    _ = _ := by rw [← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'), sub_eq_add_neg]

theorem mellinConvergent_dilate {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) : MellinConvergent (dilate a f) s :=
  (hasMellin_const_smul ((MellinConvergent.comp_mul_left ha).mpr hf) (a : ℂ)).1

/-- Apply the difference between the identity and dilation m times. -/
noncomputable def difference (a : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | m + 1, f => fun t => difference a m f t - dilate a (difference a m f) t

theorem hasMellin_difference {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (m : ℕ) :
    HasMellin (difference a m f) s ((1 - (a : ℂ) ^ (1 - s)) ^ m * mellin f s) := by
  induction m with
  | zero => exact ⟨hf, by simp [difference]⟩
  | succ m ih =>
    have hdiff := hasMellin_sub ih.1 (mellinConvergent_dilate ha ih.1)
    refine ⟨hdiff.1, hdiff.2.trans ?_⟩
    rw [mellin_dilate ha, ih.2, pow_succ]
    ring

private noncomputable def factor (a : ℝ) (s : ℂ) : ℂ := 1 - (a : ℂ) ^ (1 - s)

private theorem analytic_factor {a : ℝ} (ha : 0 < a) : AnalyticAt ℂ (factor a) 1 := by
  unfold factor
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
  fun_prop

private theorem factor_hasDerivAt {a : ℝ} (ha : 0 < a) :
    HasDerivAt (factor a) (log (a : ℂ)) 1 := by
  have h₁ : HasDerivAt (fun s : ℂ => 1 - s) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub 1
  have h₂ := (h₁.const_mul (log (a : ℂ))).cexp.const_sub 1
  have he : factor a = fun s => 1 - exp (log (a : ℂ) * (1 - s)) := by
    funext s
    rw [factor, cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
  rw [he]
  simpa using h₂

private theorem order_factor {a : ℝ} (ha : 1 < a) :
    analyticOrderAt (factor a) 1 = 1 := by
  have ha' := zero_lt_one.trans ha
  apply (analytic_factor ha').analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp [factor]
  · rw [(factor_hasDerivAt ha').deriv, ← ofReal_log ha'.le]
    exact ofReal_ne_zero.mpr (Real.log_pos ha).ne'

/-- Changing level by m successive first differences raises the order by
exactly m. A larger central order on such an oldform does not establish a
larger order on the elliptic newform. -/
theorem order_mellin_difference {a : ℝ} (ha : 1 < a) {f : ℝ → ℂ}
    (hf : ∀ s, MellinConvergent f s) (hA : AnalyticAt ℂ (mellin f) 1) (m : ℕ) :
    analyticOrderAt (mellin (difference a m f)) 1 =
      (m : ℕ∞) + analyticOrderAt (mellin f) 1 := by
  let hp := zero_lt_one.trans ha
  have he : mellin (difference a m f) = factor a ^ m * mellin f := by
    funext s
    exact (hasMellin_difference hp (hf s) m).2
  rw [he, analyticOrderAt_mul ((analytic_factor hp).pow m) hA,
    analyticOrderAt_pow (analytic_factor hp), order_factor ha]
  simp

/-- A positive change of Mellin scale preserves the vanishing order. -/
theorem order_mellin_dilate {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hA : AnalyticAt ℂ (mellin f) 1) :
    analyticOrderAt (mellin (dilate a f)) 1 = analyticOrderAt (mellin f) 1 := by
  let H (s : ℂ) := (a : ℂ) ^ (1 - s)
  have he : mellin (dilate a f) = H * mellin f := funext (mellin_dilate ha f)
  have hH : AnalyticAt ℂ H 1 := by
    change AnalyticAt ℂ (fun s : ℂ => (a : ℂ) ^ (1 - s)) 1
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    fun_prop
  have h0 : H 1 ≠ 0 := by simp [H]
  rw [he, analyticOrderAt_mul hH hA, hH.analyticOrderAt_eq_zero.mpr h0, zero_add]

private theorem order_polynomial_eval_one {P : Polynomial ℂ} (hP : P ≠ 0) :
    analyticOrderAt P.eval 1 = (P.rootMultiplicity 1 : ℕ∞) := by
  let m := P.rootMultiplicity 1
  let Q := P /ₘ (Polynomial.X - Polynomial.C 1) ^ m
  have he : P.eval = (fun z : ℂ => z - 1) ^ m * Q.eval := by
    funext z
    have hh := congrArg (Polynomial.eval z) (P.pow_mul_divByMonic_rootMultiplicity_eq 1)
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Pi.mul_apply, Pi.pow_apply, Q, m] using hh.symm
  have hQ : AnalyticAt ℂ Q.eval 1 :=
    (AnalyticOnNhd.eval_polynomial Q) 1 (mem_univ _)
  have hQ₁ : Q.eval 1 ≠ 0 := P.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hP
  have hA : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 := by fun_prop
  have hD : analyticOrderAt (fun z : ℂ => z - 1) 1 = 1 :=
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _) (by simp)
  rw [he, analyticOrderAt_mul (hA.pow m) hQ, analyticOrderAt_pow hA, hD,
    hQ.analyticOrderAt_eq_zero.mpr hQ₁, add_zero]
  simp [m]

/-- For any nonzero polynomial in the local dilation eigenvalue, the change
of central order is exactly the multiplicity of the polynomial's root at 1. -/
theorem order_polynomial_dilation_multiplier {a : ℝ} (ha : 1 < a)
    {P : Polynomial ℂ} (hP : P ≠ 0) {Λ : ℂ → ℂ} (hΛ : AnalyticAt ℂ Λ 1) :
    analyticOrderAt (fun s => P.eval ((a : ℂ) ^ (1 - s)) * Λ s) 1 =
      (P.rootMultiplicity 1 : ℕ∞) + analyticOrderAt Λ 1 := by
  let hpos := zero_lt_one.trans ha
  let H (s : ℂ) := (a : ℂ) ^ (1 - s)
  have he : H = fun s => 1 - factor a s := by
    funext s
    simp [H, factor]
  have hH : AnalyticAt ℂ H 1 := by
    rw [he]
    exact analyticAt_const.sub (analytic_factor hpos)
  have hH₁ : H 1 = 1 := by simp [H]
  have hHd : deriv H 1 ≠ 0 := by
    rw [he, deriv_const_sub, (factor_hasDerivAt hpos).deriv, ← ofReal_log hpos.le]
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (Real.log_pos ha).ne')
  have hEval : AnalyticAt ℂ P.eval (H 1) :=
    (AnalyticOnNhd.eval_polynomial P) (H 1) (mem_univ _)
  change analyticOrderAt ((P.eval ∘ H) * Λ) 1 = _
  rw [analyticOrderAt_mul (hEval.comp hH) hΛ, analyticOrderAt_comp_of_deriv_ne_zero hH hHd,
    hH₁, order_polynomial_eval_one hP]

/-- The second difference after rescaling to the Fricke normalization. -/
noncomputable def centeredSecondDifference (a : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  dilate a⁻¹ (difference a 2 f)

theorem centeredSecondDifference_value {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (t : ℝ) :
    centeredSecondDifference a f t =
      (a : ℂ)⁻¹ * f (a⁻¹ * t) - 2 * f t + (a : ℂ) * f (a * t) := by
  have hre : a * (a⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  unfold centeredSecondDifference
  simp only [difference, dilate, hre, smul_eq_mul, ofReal_inv]
  have hc : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  field_simp [hc]
  ring

theorem centeredSecondDifference_mellin {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) :
    mellin (centeredSecondDifference a f) s =
      ((a : ℂ) ^ (s - 1) - 2 + (a : ℂ) ^ (1 - s)) * mellin f s := by
  have han : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hcp : ((a⁻¹ : ℝ) : ℂ) ^ (1 - s) = (a : ℂ) ^ (s - 1) := by
    rw [ofReal_inv, inv_cpow_ofReal_nonneg ha.le, ← cpow_neg,
      show -(1 - s) = s - 1 by ring]
  have hexp : (a : ℂ) ^ (s - 1) * (a : ℂ) ^ (1 - s) = 1 := by
    rw [← cpow_add _ _ han, show s - 1 + (1 - s) = 0 by ring, cpow_zero]
  rw [centeredSecondDifference, mellin_dilate (inv_pos.mpr ha),
    (hasMellin_difference ha hf 2).2, hcp]
  linear_combination ((a : ℂ) ^ (1 - s) - 2) * mellin f s * hexp

theorem order_mellin_centeredSecondDifference {a : ℝ} (ha : 1 < a) {f : ℝ → ℂ}
    (hf : ∀ s, MellinConvergent f s) (hA : AnalyticAt ℂ (mellin f) 1) :
    analyticOrderAt (mellin (centeredSecondDifference a f)) 1 =
      2 + analyticOrderAt (mellin f) 1 := by
  let hp := zero_lt_one.trans ha
  have he : mellin (difference a 2 f) = factor a ^ 2 * mellin f := by
    funext s
    exact (hasMellin_difference hp (hf s) 2).2
  have hDiff : AnalyticAt ℂ (mellin (difference a 2 f)) 1 :=
    he ▸ ((analytic_factor hp).pow 2).mul hA
  rw [centeredSecondDifference, order_mellin_dilate (inv_pos.mpr hp) hDiff]
  exact_mod_cast order_mellin_difference ha hf hA 2

/-- The symmetrically normalized second difference has the same Fricke sign
as the initial weight-two kernel. -/
theorem centeredSecondDifference_reflection {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℂ} {ε : ℂ}
    (hf : ∀ t > (0 : ℝ), f t⁻¹ = ε * (t : ℂ) ^ 2 * f t) {t : ℝ} (ht : 0 < t) :
    centeredSecondDifference a f t⁻¹ =
      ε * (t : ℂ) ^ 2 * centeredSecondDifference a f t := by
  rw [centeredSecondDifference_value ha, centeredSecondDifference_value ha,
    show a⁻¹ * t⁻¹ = (a * t)⁻¹ by rw [mul_inv_rev, mul_comm],
    show a * t⁻¹ = (a⁻¹ * t)⁻¹ by rw [mul_inv_rev, inv_inv, mul_comm],
    hf _ (mul_pos ha ht), hf _ ht, hf _ (mul_pos (inv_pos.mpr ha) ht)]
  push_cast
  field_simp [ofReal_ne_zero.mpr ha.ne']
  ring

/-- At the nonsplit multiplicative prime 2, the difference of the two
completed Mellin transforms is the oldform second difference. -/
theorem two_centered_mellin_eq_euler_difference {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) :
    mellin (centeredSecondDifference 2 f) s =
      2 * ((1 + (2 : ℂ) ^ (-s)) * (1 + (2 : ℂ) ^ (s - 2)) - 9 / 4) * mellin f s := by
  have hn : (2 : ℂ) ≠ 0 := by norm_num
  have h₁ : (2 : ℂ) ^ (s - 1) = 2 * (2 : ℂ) ^ (s - 2) := by
    rw [show s - 1 = 1 + (s - 2) by ring, cpow_add _ _ hn, cpow_one]
  have h₂ : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ hn, cpow_one]
  have h₃ : (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (s - 2) = 1 / 4 := by
    rw [← cpow_add _ _ hn, show -s + (s - 2) = -(2 : ℂ) by ring, cpow_neg]
    norm_num
  rw [centeredSecondDifference_mellin (show 0 < (2 : ℝ) by norm_num) hf]
  simp only [ofReal_ofNat]
  rw [h₁, h₂]
  linear_combination -2 * mellin f s * h₃

end BSD.MellinDegeneracy

#print axioms BSD.MellinDegeneracy.order_mellin_difference
#print axioms BSD.MellinDegeneracy.order_polynomial_dilation_multiplier
#print axioms BSD.MellinDegeneracy.order_mellin_centeredSecondDifference
#print axioms BSD.MellinDegeneracy.centeredSecondDifference_mellin
#print axioms BSD.MellinDegeneracy.centeredSecondDifference_reflection
#print axioms BSD.MellinDegeneracy.two_centered_mellin_eq_euler_difference
