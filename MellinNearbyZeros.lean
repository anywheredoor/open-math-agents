import Mathlib

/-! A small nonzero second central derivative forces the extra near-central
zero onto one of the two axes, when the fourth coefficient dominates there.
The argument uses the intermediate value theorem and no Riemann hypothesis. -/

namespace BSD.MellinNearbyZeros

open Complex Set

private theorem zero_inside {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn g (Icc 0 r)) (h₀ : g 0 < 0) (h₁ : 0 < g r) :
    ∃ t ∈ Ioo (0 : ℝ) r, g t = 0 := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hr.le hcont ⟨h₀.le, h₁.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hz⟩
  · rintro rfl
    exact h₀.ne hz
  · rintro rfl
    exact h₁.ne' hz

/-- Divide the completed L-function by its known central double zero to obtain H.
Its real fourth coefficient produces opposite quadratic terms on the two axes.
A dominating quadratic term at the endpoints forces a nearby root if H(0) is nonzero. -/
theorem zero_second_or_axis_zero {H : ℂ → ℂ} {r b err : ℝ} (hr : 0 < r)
    (hR : ContinuousOn (fun t : ℝ => (H (t : ℂ)).re) (Icc 0 r))
    (hI : ContinuousOn (fun t : ℝ => (H ((t : ℂ) * I)).re) (Icc 0 r))
    (hrealR : ∀ t ∈ Icc (0 : ℝ) r, (H (t : ℂ)).im = 0)
    (hrealI : ∀ t ∈ Icc (0 : ℝ) r, (H ((t : ℂ) * I)).im = 0)
    (hRerr : |(H (r : ℂ)).re - ((H 0).re + b * r ^ 2)| ≤ err)
    (hIerr : |(H ((r : ℂ) * I)).re - ((H 0).re - b * r ^ 2)| ≤ err)
    (hdom : |(H 0).re| + err < b * r ^ 2) :
    H 0 = 0 ∨ ∃ t ∈ Ioo (0 : ℝ) r, H (t : ℂ) = 0 ∨ H ((t : ℂ) * I) = 0 := by
  have ha : (H 0).im = 0 := by simpa using hrealR 0 ⟨le_rfl, hr.le⟩
  have hplus : 0 < (H (r : ℂ)).re := by
    linarith [(abs_le.mp hRerr).1, neg_abs_le (H 0).re]
  have hminus : (H ((r : ℂ) * I)).re < 0 := by
    linarith [(abs_le.mp hIerr).2, le_abs_self (H 0).re]
  by_cases hz : (H 0).re = 0
  · exact Or.inl (Complex.ext (by simpa using hz) (by simpa using ha))
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · obtain ⟨t, ht, hzero⟩ := zero_inside hr hR (by simpa using hneg) hplus
      exact Or.inr ⟨t, ht, Or.inl
        (Complex.ext (by simpa using hzero) (by simpa using hrealR t ⟨ht.1.le, ht.2.le⟩))⟩
    · obtain ⟨t, ht, hzero⟩ := zero_inside hr hI.neg (by simpa using neg_lt_zero.mpr hpos)
        (neg_pos.mpr hminus)
      exact Or.inr ⟨t, ht, Or.inr
        (Complex.ext (by simpa using hzero) (by simpa using hrealI t ⟨ht.1.le, ht.2.le⟩))⟩

/-- The elementary domination inequality at radius 10⁻⁴⁴⁰ for the reported
second-derivative bound on 234446.a1. -/
theorem numerical_domination {a b : ℝ} (ha : |a| ≤ 4 / (10 : ℝ) ^ 887)
    (hb : 1 / (10 : ℝ) ^ 6 ≤ b) :
    let r := 1 / (10 : ℝ) ^ 440
    |a| + (10 : ℝ) ^ 30 * r ^ 4 < b * r ^ 2 := by
  dsimp only
  have hrem : (10 : ℝ) ^ 30 * (1 / (10 : ℝ) ^ 440) ^ 4 ≤ 1 / (10 : ℝ) ^ 887 := by
    rw [div_pow, one_pow, mul_one_div, ← pow_mul]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have hquad : (1 / (10 : ℝ) ^ 6) * (1 / (10 : ℝ) ^ 440) ^ 2 = 1 / (10 : ℝ) ^ 886 := by
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_mul, ← pow_add]
  have hstrict : 4 / (10 : ℝ) ^ 887 + 1 / (10 : ℝ) ^ 887 < 1 / (10 : ℝ) ^ 886 := by
    rw [← add_div, show (887 : ℕ) = 886 + 1 by decide, pow_succ]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hp : 0 < (10 : ℝ) ^ 886 := by positivity
    simpa only [one_mul, mul_comm (10 : ℝ) ((10 : ℝ) ^ 886)] using
      mul_lt_mul_of_pos_right (show (4 + 1 : ℝ) < 10 by norm_num) hp
  calc
    _ ≤ 4 / (10 : ℝ) ^ 887 + 1 / (10 : ℝ) ^ 887 := add_le_add ha hrem
    _ < (1 / (10 : ℝ) ^ 6) * (1 / (10 : ℝ) ^ 440) ^ 2 := hquad.symm ▸ hstrict
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end BSD.MellinNearbyZeros

#print axioms BSD.MellinNearbyZeros.zero_second_or_axis_zero
#print axioms BSD.MellinNearbyZeros.numerical_domination
