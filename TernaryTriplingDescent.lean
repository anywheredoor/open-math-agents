import SharperTripling
import AffineOrbitPaths

namespace CollatzResearch

private theorem label_remove_two_power (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (h m : Nat) : label (2 ^ h * m) = label m := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ', Nat.mul_assoc, halve, ih]

/-- A failed comparison at `16*t+1` either transfers with the same two
labels to `12*t+1` or supplies a false smaller triple from the odd part of `t`.
The same power of three divides the corresponding shifted or unshifted
cofactor in either branch. -/
theorem near_one_failure_ternary_gain (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {r t : Nat} (positive : 0 < t) (multiple : 3 ^ r ∣ t)
    (fails : FailedTripling label (16 * t + 1)) :
    (FailedTripling label (12 * t + 1) ∧ 12 * t + 1 < 16 * t + 1 ∧ 3 ^ (r + 1) ∣ 12 * t) ∨
      (∃ p, 0 < p ∧ p % 2 = 1 ∧ p ≤ 3 * t ∧ 3 ^ (r + 1) ∣ p ∧ label (3 * p) = false) := by
  obtain ⟨base, head⟩ := one_mod_sixteen_labels label halve odd_step t
  have mid_bad : label (18 * t + 1) = false := head.symm.trans fails.2
  rcases odd_run_label_split label halve odd_step (by omega : (18 * t + 1) % 2 = 1) with half | double
  · obtain ⟨h, u, form, odd_u⟩ := power_two_odd_part t positive
    have u_pos : 0 < u := by omega
    have hp : 1 ≤ 2 ^ h := Nat.two_pow_pos h
    have smaller : u ≤ t := by
      rw [form]
      simpa only [one_mul] using Nat.mul_le_mul_right u hp
    have coprime : (3 ^ r).Coprime (2 ^ h) := ((show Nat.Coprime 3 2 by decide).pow_left r).pow_right h
    have u_multiple : 3 ^ r ∣ u := coprime.dvd_of_dvd_mul_left (form ▸ multiple)
    have p_multiple : 3 ^ (r + 1) ∣ 3 * u := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 3 u_multiple
    have at_half : label (9 * t) = false := by
      rw [show (18 * t + 1 - 1) / 2 = 9 * t by omega] at half
      exact half.symm.trans mid_bad
    have split : 9 * t = 2 ^ h * (3 * (3 * u)) := by
      rw [form, show (9 : Nat) = 3 * 3 by decide]
      ac_rfl
    rw [split, label_remove_two_power label halve] at at_half
    exact Or.inr ⟨3 * u, by omega, by omega, by omega, p_multiple, at_half⟩
  · have next_bad : label (3 * (12 * t + 1)) = false := by
      rw [show 2 * (18 * t + 1) + 1 = 3 * (12 * t + 1) by omega] at double
      exact double.symm.trans mid_bad
    have next_multiple : 3 ^ (r + 1) ∣ 12 * t := by
      rw [pow_succ', show 12 * t = 3 * (4 * t) by omega]
      exact Nat.mul_dvd_mul_left 3 (dvd_mul_of_dvd_right multiple 4)
    exact Or.inl ⟨⟨base.symm.trans fails.1, next_bad⟩, by omega, next_multiple⟩

end CollatzResearch

#print axioms CollatzResearch.near_one_failure_ternary_gain
