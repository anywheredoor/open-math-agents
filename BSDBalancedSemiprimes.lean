import Mathlib

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction.zeta

namespace BSD.BalancedSemiprimes

/-- The Möbius coefficient at an odd exponent discards every power except one. -/
theorem odd_power_projection {n : ℕ} (hn : Odd n) :
    (∑ k ∈ n.divisors.filter Odd, moebius k) = if n = 1 then 1 else 0 := by
  classical
  rw [Finset.filter_eq_self.mpr (fun k hk => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hk))]
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

/-- With the left contour at minus this exponent, the small-factor bound has
a strictly positive exponential saving. -/
theorem balanced_exponent_saving {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    0 < (1 / 2 - ε / 2) - (1 / 2 - ε / 2) * ((1 / 2 - ε / 2) + 1 / 2) := by
  calc
    0 < (1 / 2 - ε / 2) * (ε / 2) := mul_pos (by linarith) (by linarith)
    _ = (1 / 2 - ε / 2) - (1 / 2 - ε / 2) * ((1 / 2 - ε / 2) + 1 / 2) := by ring

theorem distinct_pair_constant (companion derivative : ℝ) :
    (companion * derivative / 2) ^ 2 - (companion * derivative / 2) ^ 2 / 8 =
      (7 / 32) * companion ^ 2 * derivative ^ 2 := by
  ring

#print axioms odd_power_projection
#print axioms balanced_exponent_saving
#print axioms distinct_pair_constant

end BSD.BalancedSemiprimes
