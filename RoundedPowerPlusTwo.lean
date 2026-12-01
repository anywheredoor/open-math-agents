import RoundedTernaryDenominatorOne
import Mathlib.Tactic.NormNum

namespace CollatzResearch

private theorem three_pow_mod_sixteen (m : Nat) :
    ((3 : Nat) ^ m) % 16 = ((3 : Nat) ^ (m % 4)) % 16 := by
  have decompose : m % 4 + 4 * (m / 4) = m := Nat.mod_add_div _ _
  have period : ((3 : Nat) ^ 4) % 16 = 1 := by decide
  calc
    _ = (3 ^ (m % 4) * ((3 : Nat) ^ 4) ^ (m / 4)) % 16 := by
      rw [← pow_mul, ← pow_add, decompose]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod ((3 : Nat) ^ 4) (m / 4) 16, period, one_pow]
      simp only [Nat.one_mod, Nat.mul_one, Nat.mod_mod]

theorem power_plus_seven_divisible_by_sixteen {m : Nat} (residue : m % 4 = 2) :
    16 ∣ (3 : Nat) ^ m + 7 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, three_pow_mod_sixteen, residue]
  decide

/-- If the offset-one family converges, a false offset-two power must
enter the eleven-rise residue modulo sixteen. -/
theorem false_power_three_plus_two_requires_exponent_two (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {m : Nat} (good : label ((3 : Nat) ^ m + 1) = true)
    (bad : label ((3 : Nat) ^ m + 2) = false) :
    m % 4 = 2 := by
  let n := (3 : Nat) ^ m + 2
  have power_odd : ((3 : Nat) ^ m) % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
  have odd : n % 2 = 1 := by dsimp only [n]; omega
  have form : 2 * (n / 2) = 3 ^ m + 1 := by dsimp only [n]; omega
  have lower := halve (n / 2)
  rw [form, good] at lower
  have suffix := odd_false_with_true_half_suffix label halve odd_step odd bad lower.symm
  have mod16 : n % 16 = (3 ^ (m % 4) + 2) % 16 := by
    dsimp only [n]
    rw [Nat.add_mod (3 ^ m) 2, three_pow_mod_sixteen, ← Nat.add_mod]
  have mod8 : n % 8 = ((3 ^ (m % 4) + 2) % 16) % 8 := by
    rw [← mod16, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)]
  have possibilities : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases possibilities with z | one | two | three
  · rw [z] at mod8 mod16
    norm_num at mod8 mod16
    omega
  · rw [one] at mod8 mod16
    norm_num at mod8 mod16
    omega
  · exact two
  · rw [three] at mod8 mod16
    norm_num at mod8 mod16
    omega

#print axioms false_power_three_plus_two_requires_exponent_two
#print axioms power_plus_seven_divisible_by_sixteen

end CollatzResearch
