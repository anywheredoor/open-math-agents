import Mathlib

open MeasureTheory Filter
open scoped BigOperators Topology

namespace BSD.ReflectedPrimeBessel

/-- The even completed product divided by the Mellin coordinate is odd. -/
theorem even_div_coord_odd {H : ℂ → ℂ} (hH : H.Even) :
    (fun z => H z / z).Odd := by
  intro z
  change H (-z) / (-z) = -(H z / z)
  rw [hH z, div_neg]

/-- Taking the quotient of the odd completed derivative makes it even. -/
theorem odd_div_coord_even {G : ℂ → ℂ} (hG : G.Odd) :
    (fun z => G z / z).Even := by
  intro z
  change G (-z) / (-z) = G z / z
  rw [hG z, neg_div_neg_eq]

/-- Every finite sum of translates has zero mass exactly. -/
theorem finite_translates_zero {ι : Type*} (s : Finset ι) (a t : ι → ℝ) (f : ℝ → ℝ)
    (hf : ∫ x, f x = 0)
    (hi : ∀ i ∈ s, Integrable (fun x => f (x + t i))) :
    (∫ x, ∑ i ∈ s, a i * f (x + t i)) = 0 := by
  rw [integral_finsetSum s (fun i his => (hi i his).const_mul (a i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul, integral_add_right_eq_self f, hf, mul_zero]

theorem complementary_mass_limit {left tail : ℕ → ℝ} {mass : ℝ}
    (h : Tendsto left atTop (𝓝 mass)) (hzero : ∀ i, left i + tail i = 0) :
    Tendsto tail atTop (𝓝 (-mass)) := by
  have heq : tail = fun i => -left i := by
    funext i
    linarith [hzero i]
  simpa only [heq] using h.neg

theorem reflected_integral_constant (derivative companion halfMass : ℝ)
    (hmass : 4 * halfMass = -(companion * derivative) / 2) :
    companion * derivative = -8 * halfMass := by
  linarith

/-- A positive-order zero gives a nonzero profile coefficient on any interval
whose integrated cofactor is nonzero. -/
theorem edge_profile_nonzero {order cofactor : ℝ} (horder : 0 < order)
    (hcofactor : cofactor ≠ 0) : order / 2 * cofactor ≠ 0 := by
  exact mul_ne_zero (div_ne_zero horder.ne' two_ne_zero) hcofactor

theorem conductor_ratio :
    (32 * 57715^2 : ℕ) = 1649^2 * (32 * 35^2) ∧ 1649 = 17 * 97 := by
  decide

#print axioms even_div_coord_odd
#print axioms odd_div_coord_even
#print axioms finite_translates_zero
#print axioms complementary_mass_limit
#print axioms reflected_integral_constant
#print axioms edge_profile_nonzero
#print axioms conductor_ratio

end BSD.ReflectedPrimeBessel
