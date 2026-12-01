import Mathlib

open scoped BigOperators

namespace BSD.QuadraticPrimeOrder

/-- The logarithmic-derivative difference cancels the common completion. -/
theorem common_factor_cancel {g f h : ℂ → ℂ} {x : ℂ}
    (hg : DifferentiableAt ℂ g x) (hf : DifferentiableAt ℂ f x)
    (hh : DifferentiableAt ℂ h x) (hf0 : f x ≠ 0) (hh0 : h x ≠ 0) :
    g x ^ 2 * f x * h x * (-((logDeriv f x - logDeriv h x) / 2)) =
      -((deriv (g * f) x * (g * h) x - (g * f) x * deriv (g * h) x) / 2) := by
  rw [logDeriv_apply, logDeriv_apply, (hg.hasDerivAt.mul hf.hasDerivAt).deriv,
    (hg.hasDerivAt.mul hh.hasDerivAt).deriv]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- The quadratic difference keeps the odd Euler powers and removes the even ones. -/
theorem even_odd_power_projection (k : ℕ) (a : ℂ) :
    (a - (-1 : ℂ) ^ (2 * k) * a) / 2 = 0 ∧
    (a - (-1 : ℂ) ^ (2 * k + 1) * a) / 2 = a := by
  rw [pow_succ, pow_mul]
  constructor <;> ring_nf

/-- Clearing the Euler denominators gives the unique odd-prime factor. -/
theorem local_numerator (a p t : ℚ) :
    t * ((a - 2 * p * t) * (1 + a * t + p * t^2) -
      (-a - 2 * p * t) * (1 - a * t + p * t^2)) =
        2 * a * t * (1 - p * t^2) := by
  ring

theorem denominator_product (a p t : ℚ) :
    (1 - a * t + p * t^2) * (1 + a * t + p * t^2) =
      (1 + p * t^2)^2 - a^2 * t^2 := by
  ring

/-- The errors in two finite Dirichlet sums control the divided result. -/
theorem ratio_error (z d n b : ℂ) (hz : z ≠ 0) :
    ‖n / z - b‖ ≤ (‖n - d * b‖ + ‖b‖ * ‖z - d‖) / ‖z‖ := by
  have heq : n / z - b = ((n - d * b) - b * (z - d)) / z := by
    field_simp
    ring
  rw [heq, norm_div, ← norm_mul b (z - d)]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg z)

/-- After clearing the rational weights, the sign test is a product comparison. -/
theorem log_product_comparison {ι : Type*} (s : Finset ι) (p : ι → ℝ) (e : ι → ℤ)
    (hp : ∀ i ∈ s, 0 < p i) :
    0 < ∑ i ∈ s, (e i : ℝ) * Real.log (p i) ↔ 1 < ∏ i ∈ s, p i ^ e i := by
  have hpos (i : ι) (hi : i ∈ s) : 0 < p i ^ e i := zpow_pos (hp i hi) _
  rw [← Real.log_pos_iff (Finset.prod_nonneg fun i hi => (hpos i hi).le),
    Real.log_prod (fun i hi => (hpos i hi).ne')]
  simp only [Real.log_zpow]

#print axioms common_factor_cancel
#print axioms even_odd_power_projection
#print axioms local_numerator
#print axioms denominator_product
#print axioms ratio_error
#print axioms log_product_comparison

end BSD.QuadraticPrimeOrder
