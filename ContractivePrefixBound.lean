import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

namespace CollatzResearch

/-- An affine contraction toward an enlarged cutoff bounds the starting
prefix whenever a weighted remainder can be made arbitrarily small. -/
theorem contractive_prefix_le {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : ℕ → R} {A rho : R}
    (hr : 0 ≤ rho) (strict : rho < 1) (offset : 0 ≤ A)
    (step : ∀ n, W n ≤ A + rho * W (n + 1))
    (decay : ∀ ε : R, 0 < ε → ∃ n : ℕ, rho ^ n * W n < ε) :
    W 0 ≤ A / (1 - rho) := by
  let bound := A / (1 - rho)
  have denom : 0 < 1 - rho := sub_pos.mpr strict
  have fixed : bound * (1 - rho) = A := div_mul_cancel₀ A denom.ne'
  have shifted (n : ℕ) : W n - bound ≤ rho * (W (n + 1) - bound) := by
    have local_step := step n
    linarith only [local_step, fixed]
  have iterate (n : ℕ) : W 0 - bound ≤ rho ^ n * (W n - bound) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ rho ^ n * (W n - bound) := ih
        _ ≤ rho ^ n * (rho * (W (n + 1) - bound)) :=
          mul_le_mul_of_nonneg_left (shifted n) (pow_nonneg hr n)
        _ = _ := by rw [pow_succ, mul_assoc]
  by_contra bad
  have positive : 0 < W 0 - bound := sub_pos.mpr (lt_of_not_ge bad)
  obtain ⟨n, small⟩ := decay (W 0 - bound) positive
  have nonnegative : 0 ≤ bound := div_nonneg offset denom.le
  have residual : W 0 - bound ≤ rho ^ n * W n := (iterate n).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ nonnegative) (pow_nonneg hr n))
  exact (not_lt_of_ge residual) small

end CollatzResearch

#print axioms CollatzResearch.contractive_prefix_le
