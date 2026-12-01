import Mathlib

/-! Global strict monotonicity of a heat-transformed kernel with one sign change. -/

namespace BSD.CongruentHeatGlobal

open MeasureTheory

private theorem exp_difference_nonneg {a b x k : ℝ} (hab : a < b) (h : 0 ≤ x * k) :
    0 ≤ (Real.exp (b * x) - Real.exp (a * x)) * k := by
  rcases mul_nonneg_iff.mp h with ⟨hx, hk⟩ | ⟨hx, hk⟩
  · have horder := mul_le_mul_of_nonneg_right hab.le hx
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr horder)) hk
  · have horder := mul_le_mul_of_nonpos_right hab.le hx
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr horder)) hk

private theorem exp_difference_pos {a b x k : ℝ} (hab : a < b) (h : 0 < x * k) :
    0 < (Real.exp (b * x) - Real.exp (a * x)) * k := by
  rcases mul_pos_iff.mp h with ⟨hx, hk⟩ | ⟨hx, hk⟩
  · have horder := mul_lt_mul_of_pos_right hab hx
    exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr horder)) hk
  · have horder := mul_lt_mul_of_neg_right hab hx
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr horder)) hk

/-- Subtracting the crossing level in the heat exponent gives a strictly
increasing mass on the full real time axis. -/
theorem heat_mass_strictMono {level : ℝ} {K : ℝ → ℝ} (hK : Continuous K)
    (hKsign : ∀ t, 0 ≤ (t ^ 2 - level) * K t)
    (hKstrict : ∃ t, 0 < (t ^ 2 - level) * K t)
    (hint : ∀ s : ℝ, Integrable (fun t : ℝ => Real.exp (s * (t ^ 2 - level)) * K t)) :
    StrictMono (fun s : ℝ => ∫ t : ℝ, Real.exp (s * (t ^ 2 - level)) * K t) := by
  intro a b hab
  obtain ⟨t₀, ht₀⟩ := hKstrict
  let f (t : ℝ) := (Real.exp (b * (t ^ 2 - level)) - Real.exp (a * (t ^ 2 - level))) * K t
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hsplit : f = fun t => Real.exp (b * (t ^ 2 - level)) * K t -
      Real.exp (a * (t ^ 2 - level)) * K t := by
    funext t
    exact sub_mul _ _ _
  have hfi : Integrable f := by rw [hsplit]; exact (hint b).sub (hint a)
  have hn : 0 ≤ f := fun t => exp_difference_nonneg hab (hKsign t)
  have hp : 0 < f t₀ := exp_difference_pos hab ht₀
  have hpos := integral_pos_of_integrable_nonneg_nonzero hcont hfi hn hp.ne'
  rw [hsplit, integral_sub (hint b) (hint a)] at hpos
  exact sub_pos.mp hpos

#print axioms heat_mass_strictMono

end BSD.CongruentHeatGlobal
