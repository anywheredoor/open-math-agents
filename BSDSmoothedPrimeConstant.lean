import Mathlib

open Finset

namespace BSD.SmoothedPrimeConstant

/-- The alternating binomial moment from the prime-square smoothing. -/
theorem alternating_binomial_moment (n : ℕ) :
    (∑ j ∈ range (n + 1), (-1 : ℚ)^j * (n.choose j : ℚ) / (j + 1)) =
      1 / (n + 1) := by
  let S : ℚ := ∑ j ∈ range (n + 1), (-1 : ℚ)^j * ((n + 1).choose (j + 1) : ℚ)
  have hsum : (∑ j ∈ range (n + 1 + 1), (-1 : ℚ)^j * ((n + 1).choose j : ℚ)) = 0 := by
    exact_mod_cast (Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega))
  have hneg :
      (∑ j ∈ range (n + 1), (-1 : ℚ)^(j + 1) * ((n + 1).choose (j + 1) : ℚ)) =
        -S := by
    dsimp [S]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  have hS : S = 1 := by
    rw [sum_range_succ', hneg] at hsum
    simp at hsum
    linarith
  apply (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).2
  rw [sum_mul]
  calc
    _ = S := by
      apply sum_congr rfl
      intro j _
      have hchoose :
          ((n : ℚ) + 1) * (n.choose j : ℚ) =
            ((n + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n j
      have hj : (j : ℚ) + 1 ≠ 0 := by positivity
      calc
        _ = (-1 : ℚ)^j * (((n : ℚ) + 1) * (n.choose j : ℚ)) / (j + 1) := by ring
        _ = _ := by rw [hchoose]; field_simp
    _ = 1 := hS

theorem second_derivative_prime_fraction (derivative : ℝ) :
    derivative - (-(1 / 2) * (derivative / 2 - derivative)) =
      (3 / 4) * derivative := by
  ring

end BSD.SmoothedPrimeConstant
