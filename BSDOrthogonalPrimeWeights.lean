import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace BSD.OrthogonalPrimeWeights

/-- Adding the indicated second derivative removes the inner product
with the original weight. -/
theorem adjusted_weight_orthogonal {q dq ddq : ℝ → ℝ}
    (hq : ∀ x, HasDerivAt q (dq x) x)
    (hdq : ∀ x, HasDerivAt dq (ddq x) x)
    (hbase : Integrable (q * q))
    (hcross : Integrable (q * dq))
    (hsecond : Integrable (q * ddq))
    (hsquare : Integrable (dq * dq))
    (hnonzero : (∫ x, dq x * dq x) ≠ 0) :
    (∫ x, q x * (q x + ((∫ u, q u * q u) / (∫ u, dq u * dq u)) * ddq x)) = 0 := by
  have hparts : (∫ x, q x * ddq x) = -(∫ x, dq x * dq x) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => hq x) (fun x _ => hdq x) hsecond hsquare hcross
  let c := (∫ u, q u * q u) / (∫ u, dq u * dq u)
  have hsplit : (fun x => q x * (q x + c * ddq x)) =
      fun x => q x * q x + c * (q x * ddq x) := by
    funext x
    ring
  have hbase' : Integrable (fun x => q x * q x) := hbase
  have hsecond' : Integrable (fun x => c * (q x * ddq x)) := hsecond.const_mul c
  change (∫ x, q x * (q x + c * ddq x)) = 0
  rw [hsplit, integral_add hbase' hsecond', integral_const_mul, hparts]
  dsimp only [c]
  rw [mul_neg, div_mul_cancel₀ _ hnonzero, add_neg_cancel]

/-- The same correction preserves the mass when the first derivative
vanishes at both ends. -/
theorem adjusted_weight_mass {q dq ddq : ℝ → ℝ} (c : ℝ)
    (hdq : ∀ x, HasDerivAt dq (ddq x) x)
    (hq : Integrable q) (hddq : Integrable ddq)
    (hbot : Tendsto dq atBot (𝓝 0)) (htop : Tendsto dq atTop (𝓝 0)) :
    (∫ x, q x + c * ddq x) = ∫ x, q x := by
  have hzero : (∫ x, ddq x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hdq hddq hbot htop
  rw [integral_add hq (hddq.const_mul c), integral_const_mul, hzero, mul_zero, add_zero]

#print axioms adjusted_weight_orthogonal
#print axioms adjusted_weight_mass

end BSD.OrthogonalPrimeWeights
