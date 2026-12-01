import DyadicMixing
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem eighty_one_lifts_one_bit (k : Nat) :
    ∃ u, u % 2 = 1 ∧ (81 : Nat) ^ (2 ^ k) = 1 + 2 ^ (k + 4) * u := by
  induction k with
  | zero => exact ⟨5, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨u, odd, period⟩ := ih
    let w := (2 : Nat) ^ (k + 3)
    have binary : (2 : Nat) ^ (k + 4) = 2 * w := by rw [show k + 4 = k + 3 + 1 by omega, pow_succ']
    have next : (2 : Nat) ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      rw [show k + 1 + 4 = k + 4 + 1 by omega, pow_succ']
    have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1 ≤ k + 3))
    refine ⟨u + w * u ^ 2, ?_, ?_⟩
    · rw [Nat.add_mod, Nat.mul_mod, odd, even]
      simp
    · rw [pow_succ 2 k, pow_mul, period, next, binary]
      ring

private theorem exists_eighty_one_dyadic_lift (k lower c : Nat) (low_bits : c % 16 = 7) :
    ∃ t ≥ lower, (2 : Nat) ^ (k + 4) ∣ 9 * 81 ^ t + c := by
  induction k with
  | zero =>
    refine ⟨lower, le_refl _, ?_⟩
    have power := ((show (81 : Nat) ≡ 1 [MOD 16] by decide).pow lower).mul_left 9
    have residue : (9 * (81 : Nat) ^ lower + c) ≡ 16 [MOD 16] := by
      simpa only [one_pow, Nat.mul_one] using power.add (show c ≡ 7 [MOD 16] from low_bits)
    exact Nat.modEq_zero_iff_dvd.mp (residue.trans (by decide))
  | succ k ih =>
    obtain ⟨t, above, u, current⟩ := ih
    obtain ⟨v, v_odd, period⟩ := eighty_one_lifts_one_bit k
    have next : (2 : Nat) ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      rw [show k + 1 + 4 = k + 4 + 1 by omega, pow_succ']
    have lift {t w : Nat} (source : 9 * (81 : Nat) ^ t + c = 2 ^ (k + 4) * w)
        (even : w % 2 = 0) : (2 : Nat) ^ (k + 1 + 4) ∣ 9 * 81 ^ t + c := by
      refine ⟨w / 2, ?_⟩
      rw [source, next, Nat.mul_comm 2 (2 ^ (k + 4)), Nat.mul_assoc, show 2 * (w / 2) = w by omega]
    by_cases even : u % 2 = 0
    · exact ⟨t, above, lift current even⟩
    · let n := 9 * (81 : Nat) ^ t
      have n_odd : n % 2 = 1 := Nat.odd_iff.mp ((show Odd (9 : Nat) by decide).mul ((show Odd (81 : Nat) by decide).pow))
      have u_odd : u % 2 = 1 := by omega
      have new_even : (u + n * v) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod, u_odd, n_odd, v_odd]
      refine ⟨t + 2 ^ k, above.trans (Nat.le_add_right _ _), lift ?_ new_even⟩
      have identity : 9 * (81 : Nat) ^ (t + 2 ^ k) + c = n + c + 2 ^ (k + 4) * (n * v) := by
        rw [pow_add, period]
        dsimp only [n]
        ring
      rw [identity, show n + c = 2 ^ (k + 4) * u from current, ← Nat.mul_add]

private theorem exists_power_three_dyadic_shift_dvd (k lower c : Nat) (low_bits : c % 16 = 7) :
    ∃ m ≥ lower, m % 4 = 2 ∧ (2 : Nat) ^ (k + 4) ∣ 3 ^ m + c := by
  obtain ⟨t, above, close⟩ := exists_eighty_one_dyadic_lift k lower c low_bits
  refine ⟨4 * t + 2, by omega, by omega, ?_⟩
  have factor : (3 : Nat) ^ (4 * t + 2) = 9 * 81 ^ t := by
    rw [pow_add, pow_mul]
    change (81 : Nat) ^ t * 9 = 9 * 81 ^ t
    exact Nat.mul_comm _ _
  rwa [factor]

/-- There are arbitrarily large exponents in the surviving class whose
power of three agrees with the signed reference `-7` to any dyadic precision. -/
theorem exists_power_three_near_signed_seven (K lower : Nat) :
    ∃ m ≥ lower, m % 4 = 2 ∧ (2 : Nat) ^ K ∣ 3 ^ m + 7 := by
  obtain ⟨m, above, residue, close⟩ := exists_power_three_dyadic_shift_dvd K lower 7 (by decide)
  exact ⟨m, above, residue, (Nat.pow_dvd_pow 2 (by omega : K ≤ K + 4)).trans close⟩

/-- Every residue divisible by sixteen occurs for the signed offset
`3^m + 7`, at arbitrarily large exponents `m` congruent to two modulo four. -/
theorem exists_power_three_plus_seven_residue {K a : Nat} (depth : 4 ≤ K) (multiple : 16 ∣ a)
    (small : a < 2 ^ K) (lower : Nat) :
    ∃ m ≥ lower, m % 4 = 2 ∧ ((3 : Nat) ^ m + 7) % 2 ^ K = a := by
  let D := (2 : Nat) ^ K
  let c := D + 7 - a
  have small : a < D := small
  have equality : c + a = D + 7 := by dsimp only [c]; omega
  have D_mod : D % 16 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 depth)
  have c_mod : c % 16 = 7 := by
    have projected := congrArg (fun n : Nat => n % 16) equality
    rw [Nat.add_mod c a, Nat.add_mod D 7, Nat.mod_eq_zero_of_dvd multiple, D_mod,
      Nat.add_zero, Nat.zero_add, Nat.mod_mod] at projected
    exact projected
  obtain ⟨m, above, residue, divisible⟩ := exists_power_three_dyadic_shift_dvd (K - 4) lower c c_mod
  rw [Nat.sub_add_cancel depth] at divisible
  have total : (3 : Nat) ^ m + 7 + D = (3 ^ m + c) + a := by omega
  have projected := congrArg (fun n : Nat => n % D) total
  have right : ((3 : Nat) ^ m + c + a) % D = a := by
    rw [Nat.add_mod (3 ^ m + c) a, Nat.mod_eq_zero_of_dvd divisible, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt small]
  rw [Nat.add_mod_right, right] at projected
  exact ⟨m, above, residue, projected⟩

#print axioms exists_power_three_near_signed_seven
#print axioms exists_power_three_plus_seven_residue

end CollatzResearch
