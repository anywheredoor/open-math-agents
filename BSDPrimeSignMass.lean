import Mathlib

open scoped BigOperators

namespace BSD.PrimeSignMass

/-- Split a weighted trace into its positive contributions by the two signs. -/
theorem positive_product (a w : ℝ) :
    max (a * w) 0 = max a 0 * max w 0 + max (-a) 0 * max (-w) 0 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 w with hw | hw
  · simp [max_eq_left ha, max_eq_left hw, max_eq_left (mul_nonneg ha hw),
      max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hw)]
  · simp [max_eq_left ha, max_eq_right hw, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hw),
      max_eq_right (neg_nonpos.mpr ha)]
  · simp [max_eq_right ha, max_eq_left hw, max_eq_right (mul_nonpos_of_nonpos_of_nonneg ha hw),
      max_eq_right (neg_nonpos.mpr hw)]
  · simp [max_eq_right ha, max_eq_right hw, max_eq_left (mul_nonneg_of_nonpos_of_nonpos ha hw),
      max_eq_left (neg_nonneg.mpr ha), max_eq_left (neg_nonneg.mpr hw)]

theorem negative_product (a w : ℝ) :
    max (-(a * w)) 0 = max (-a) 0 * max w 0 + max a 0 * max (-w) 0 := by
  simpa only [neg_mul, neg_neg] using positive_product (-a) w

/-- Taking positive parts after grouping cannot enlarge the total approximation error. -/
theorem positive_mass_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |(∑ i ∈ s, max (f i) 0) - ∑ i ∈ s, max (g i) 0| ≤ ∑ i ∈ s, |f i - g i| := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_max_sub_max_le_abs (f i) (g i) 0)

theorem negative_mass_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |(∑ i ∈ s, max (-f i) 0) - ∑ i ∈ s, max (-g i) 0| ≤ ∑ i ∈ s, |f i - g i| := by
  simpa only [neg_sub_neg, abs_sub_comm (g _) (f _)] using
    positive_mass_error s (fun i => -f i) (fun i => -g i)

/-- The leading terms of the two sums cancel at exactly the chosen order threshold. -/
theorem leading_threshold (k : ℕ) (δ c threshold : ℝ) :
    -2 * δ * (-(((k : ℝ) + 1) / 2) * c * δ^k) - threshold * (c * δ^(k + 1)) =
      ((k : ℝ) + 1 - threshold) * c * δ^(k + 1) := by
  rw [pow_succ]
  ring

#print axioms positive_product
#print axioms negative_product
#print axioms positive_mass_error
#print axioms negative_mass_error
#print axioms leading_threshold

end BSD.PrimeSignMass
