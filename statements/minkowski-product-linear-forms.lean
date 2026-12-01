import Mathlib

/-!
# Minkowski's conjecture on products of inhomogeneous linear forms

Source: B. J. Birch and H. P. F. Swinnerton-Dyer, *On the inhomogeneous
minimum of the product of n linear forms*, Mathematika 3 (1956), §1.
https://doi.org/10.1112/S0025579300000863

The catalogue uses the classical formulation with an integer witness.
Ordentlich, Klartag and Weiss, *Minkowski's conjecture in dimensions at
most 42* (September 2026), formulate their result using an infimum.
https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf

Credit: @anywheredoor
-/

namespace OMA.S_minkowski_product_linear_forms

open scoped BigOperators

/-- An invertible system of real linear forms admits an integer input whose
product of absolute translated values is at most `|A.det| / 2 ^ n`. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
      ∀ b : Fin n → ℝ, ∃ z : Fin n → ℤ,
        (∏ i : Fin n, |(A.mulVec (fun j => (z j : ℝ))) i - b i|) ≤
          |A.det| / (2 : ℝ) ^ n := by
  sorry

end OMA.S_minkowski_product_linear_forms
