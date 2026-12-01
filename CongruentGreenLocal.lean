import Mathlib

/-! Local quadratic-character sums for the square-torus representation of the congruent curve. -/

open scoped BigOperators

namespace BSD.CongruentGreenLocal

variable {F : Type*} [Field F]

private theorem conic_difference_ne_zero {u : F} (hu : u ≠ 0)
    (p : {p : F × F // p.2 ^ 2 = u ^ 2 + p.1 ^ 2}) : p.val.2 - p.val.1 ≠ 0 := by
  intro h
  have heq := sub_eq_zero.mp h
  have hsq : u ^ 2 = 0 := by
    have hp := p.property
    rw [heq] at hp
    linear_combination -hp
  exact (pow_ne_zero 2 hu) hsq

private def conicEquiv {u : F} (hu : u ≠ 0) (h₂ : (2 : F) ≠ 0) :
    {p : F × F // p.2 ^ 2 = u ^ 2 + p.1 ^ 2} ≃ {r : F // r ≠ 0} where
  toFun p := ⟨p.val.2 - p.val.1, conic_difference_ne_zero hu p⟩
  invFun r := ⟨⟨(u ^ 2 / r.val - r.val) / 2, (u ^ 2 / r.val + r.val) / 2⟩, by
    have hr : u ^ 2 / r.val * r.val = u ^ 2 := div_mul_cancel₀ _ r.property
    change ((u ^ 2 / r.val + r.val) / 2) ^ 2 =
      u ^ 2 + ((u ^ 2 / r.val - r.val) / 2) ^ 2
    rw [← hr]
    field_simp
    ring⟩
  left_inv p := by
    have hr : u ^ 2 / (p.val.2 - p.val.1) = p.val.2 + p.val.1 := by
      apply (div_eq_iff (conic_difference_ne_zero hu p)).2
      linear_combination -p.property
    apply Subtype.ext
    apply Prod.ext
    · change (u ^ 2 / (p.val.2 - p.val.1) - (p.val.2 - p.val.1)) / 2 = p.val.1
      rw [hr]
      field_simp
      ring
    · change (u ^ 2 / (p.val.2 - p.val.1) + (p.val.2 - p.val.1)) / 2 = p.val.2
      rw [hr]
      field_simp
      ring
  right_inv r := by
    apply Subtype.ext
    change (u ^ 2 / r.val + r.val) / 2 - (u ^ 2 / r.val - r.val) / 2 = r.val
    rw [← sub_div]
    have hnum : u ^ 2 / r.val + r.val - (u ^ 2 / r.val - r.val) = r.val * 2 := by ring
    rw [hnum, mul_div_cancel_right₀ _ h₂]

variable [Fintype F] [DecidableEq F]

theorem quadratic_norm_row_sum (h₂ : ringChar F ≠ 2) (u : F) :
    ∑ v : F, quadraticChar F (u ^ 2 + v ^ 2) =
      if u = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  by_cases hu : u = 0
  · subst u
    have hrow (v : F) : quadraticChar F ((0 : F) ^ 2 + v ^ 2) = if v = 0 then 0 else 1 := by
      by_cases hv : v = 0
      · simp [hv]
      · have hs : IsSquare (v ^ 2) := ⟨v, by ring⟩
        simpa [hv] using (quadraticChar_one_iff_isSquare (pow_ne_zero 2 hv)).mpr hs
    simp only [hrow]
    have hsum : (∑ v : F, (if v = 0 then 0 else 1 : ℤ)) =
        ∑ v : F, (1 - (if v = 0 then 1 else 0) : ℤ) := by
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp_all
    rw [hsum, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hu]
    let S := {p : F × F // p.2 ^ 2 = u ^ 2 + p.1 ^ 2}
    have hcount : Fintype.card S = Fintype.card F - 1 := by
      rw [Fintype.card_congr (conicEquiv hu (Ring.two_ne_zero h₂))]
      simp
    have hsum : Fintype.card S = ∑ v : F, Fintype.card {y : F // y ^ 2 = u ^ 2 + v ^ 2} := by
      rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
        (fun v y : F => y ^ 2 = u ^ 2 + v ^ 2)), Fintype.card_sigma]
    have hrow (v : F) : (Fintype.card {y : F // y ^ 2 = u ^ 2 + v ^ 2} : ℤ) =
        quadraticChar F (u ^ 2 + v ^ 2) + 1 := by
      rw [Fintype.card_subtype]
      simpa using quadraticChar_card_sqrts h₂ (u ^ 2 + v ^ 2)
    have hpositive : 1 ≤ Fintype.card F := Fintype.card_pos
    have hint := congrArg (fun n : ℕ => (n : ℤ)) (hsum.symm.trans hcount)
    push_cast [Nat.cast_sub hpositive, hrow, Finset.sum_add_distrib] at hint
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hint
    linarith

theorem quadratic_norm_fourier_axis (h₂ : ringChar F ≠ 2) (e : F → ℂ)
    (he0 : e 0 = 1) (hesum : ∑ u : F, e u = 0) :
    ∑ u : F, ∑ v : F, (quadraticChar F (u ^ 2 + v ^ 2) : ℂ) * e u = Fintype.card F := by
  classical
  have hrow (u : F) : (∑ v : F, (quadraticChar F (u ^ 2 + v ^ 2) : ℂ)) =
      (if u = 0 then (Fintype.card F : ℂ) else 0) - 1 := by
    rw [← Int.cast_sum, quadratic_norm_row_sum h₂]
    split <;> push_cast <;> simp
  simp_rw [← Finset.sum_mul, hrow, sub_mul, one_mul, Finset.sum_sub_distrib, hesum, sub_zero]
  simp [ite_mul, he0]

theorem quadratic_norm_total_sum (h₂ : ringChar F ≠ 2) :
    ∑ u : F, ∑ v : F, quadraticChar F (u ^ 2 + v ^ 2) = 0 := by
  classical
  have hrow (u : F) : ∑ v : F, quadraticChar F (u ^ 2 + v ^ 2) =
      (if u = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
    rw [quadratic_norm_row_sum h₂]
    split <;> simp
  simp_rw [hrow, Finset.sum_sub_distrib]
  simp

private def normRotation (a b : F) (hn : a ^ 2 + b ^ 2 ≠ 0) : (F × F) ≃ (F × F) where
  toFun p := (a * p.1 + b * p.2, -b * p.1 + a * p.2)
  invFun p := ((a * p.1 - b * p.2) / (a ^ 2 + b ^ 2),
    (b * p.1 + a * p.2) / (a ^ 2 + b ^ 2))
  left_inv p := by
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv p := by
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem quadratic_norm_fourier_nonisotropic (h₂ : ringChar F ≠ 2) (e : F → ℂ)
    (he0 : e 0 = 1) (hesum : ∑ u : F, e u = 0) (a b : F) (hn : a ^ 2 + b ^ 2 ≠ 0) :
    ∑ x : F, ∑ y : F, (quadraticChar F (x ^ 2 + y ^ 2) : ℂ) * e (a * x + b * y) =
      (quadraticChar F (a ^ 2 + b ^ 2) : ℂ) * Fintype.card F := by
  classical
  let c := quadraticChar F (a ^ 2 + b ^ 2)
  let f (p : F × F) := (quadraticChar F (p.1 ^ 2 + p.2 ^ 2) : ℂ) * e (a * p.1 + b * p.2)
  let g (p : F × F) := (c : ℂ) * ((quadraticChar F (p.1 ^ 2 + p.2 ^ 2) : ℂ) * e p.1)
  have heq (p : F × F) : f p = g (normRotation a b hn p) := by
    have hnorm : (a * p.1 + b * p.2) ^ 2 + (-b * p.1 + a * p.2) ^ 2 =
        (a ^ 2 + b ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    have hc : c ^ 2 = 1 := quadraticChar_sq_one hn
    have hc' : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
    change (quadraticChar F (p.1 ^ 2 + p.2 ^ 2) : ℂ) * e (a * p.1 + b * p.2) =
      (c : ℂ) * ((quadraticChar F ((a * p.1 + b * p.2) ^ 2 +
        (-b * p.1 + a * p.2) ^ 2) : ℂ) * e (a * p.1 + b * p.2))
    rw [hnorm, map_mul, Int.cast_mul]
    change _ = (c : ℂ) * (((c : ℂ) * _) * _)
    rw [← mul_assoc, ← mul_assoc, ← pow_two, hc', one_mul]
  calc
    _ = ∑ p : F × F, f p := by rw [Fintype.sum_prod_type]
    _ = ∑ p : F × F, g p := Fintype.sum_equiv (normRotation a b hn) f g heq
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [g, ← Finset.mul_sum, quadratic_norm_fourier_axis h₂ e he0 hesum, c]

/-- The degree and group-law sum of the divisor with product weights at sums of points. -/
theorem product_weight_divisor_moments {I J G : Type*} [Fintype I] [Fintype J]
    [AddCommGroup G] (a : I → ℤ) (b : J → ℤ) (P : I → G) (Q : J → G)
    (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0) :
    (∑ i, ∑ j, a i * b j = 0) ∧ (∑ i, ∑ j, (a i * b j) • (P i + Q j) = 0) := by
  constructor
  · simp only [← Finset.mul_sum, hb, mul_zero, Finset.sum_const_zero]
  · have hP (i : I) : ∑ j, (a i * b j) • P i = 0 := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, hb, mul_zero, zero_smul]
    have hQ : ∑ i, ∑ j, (a i * b j) • Q j = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Finset.sum_mul, ha, zero_mul, zero_smul,
        Finset.sum_const_zero]
    simp only [smul_add, Finset.sum_add_distrib, hP, hQ, Finset.sum_const_zero, add_zero]

end BSD.CongruentGreenLocal

#print axioms BSD.CongruentGreenLocal.quadratic_norm_row_sum
#print axioms BSD.CongruentGreenLocal.quadratic_norm_total_sum
#print axioms BSD.CongruentGreenLocal.quadratic_norm_fourier_axis
#print axioms BSD.CongruentGreenLocal.quadratic_norm_fourier_nonisotropic
#print axioms BSD.CongruentGreenLocal.product_weight_divisor_moments
