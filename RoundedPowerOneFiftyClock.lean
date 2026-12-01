import RoundedPowerOneFiftyReference
import Mathlib.Tactic.NormNum

namespace CollatzResearch

private theorem fifty_clock_arithmetic {L : Nat} (clock : 30 ≤ L) :
    27 ≤ L ∧ L - 30 + 3 = L - 27 ∧ 3 ≤ L - 27 := by omega

theorem power_one_fifty_clock_descendant_residue {n w L u : Nat}
    (clock : 30 ≤ L) (shift : n + 1 = (2 : Nat) ^ (L - 27) * u)
    (binary : (3 : Nat) ^ 48 * w = 2 ^ L * u + 1) : n % 243 = 81 := by
  have bridge : (2 : Nat) ^ 27 * (n + 1) + 1 = 3 ^ 48 * w := by
    rw [shift, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (fifty_clock_arithmetic clock).1, binary]
  have zero : (2 : Nat) ^ 27 * (n + 1) + 1 ≡ 0 [MOD 243] := by
    rw [bridge, Nat.modEq_zero_iff_dvd]
    exact (Nat.pow_dvd_pow 3 (by decide : 5 ≤ 48)).trans (dvd_mul_right _ _)
  have bits : (2 : Nat) ^ 27 ≡ 80 [MOD 243] := by decide
  have small : 80 * (n + 1) + 1 ≡ 0 [MOD 243] := ((bits.mul_right (n + 1)).add_right 1).symm.trans zero
  have seed : 80 * (81 + 1) + 1 ≡ 0 [MOD 243] := by decide
  have products := Nat.ModEq.add_right_cancel' 1 (small.trans seed.symm)
  have succ_eq := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 243 80) products
  exact Nat.ModEq.add_right_cancel' 1 succ_eq

/-- At valuation 50 the normalized candidate is strictly smaller even
than the original power, and its next integer is a lift of the earlier core. -/
theorem power_three_plus_one_fifty_clock_signed_descent {m w L u : Nat}
    (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : 30 ≤ L)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ 50 * w)
    (binary : (3 : Nat) ^ 48 * w = 2 ^ L * u + 1) :
    let n := (2 : Nat) ^ (L - 27) * u - 1
    0 < n ∧ n < 3 ^ m + 1 ∧ n + 1 = 2 ^ (L - 27) * u ∧ n % 243 = 81 ∧
      (shortcut^[80]) (3 ^ m + 1) = (shortcut^[3]) n ∧
      (shortcut^[L + 50]) (3 ^ (m - 1) + 1) = u := by
  let z := (3 : Nat) ^ 34 * w
  let V := (2 : Nat) ^ (L - 27) * u
  obtain ⟨room_L, time_form, remaining_bits⟩ := fifty_clock_arithmetic clock
  have large_power : 10 ≤ (3 : Nat) ^ 34 := by norm_num
  have room : 10 ≤ z := large_power.trans (Nat.le_mul_of_pos_right _ w_pos)
  have u_pos : 0 < u := by
    have power_room : 2 ≤ (3 : Nat) ^ 48 * w := (by norm_num : 2 ≤ (3 : Nat) ^ 48).trans (Nat.le_mul_of_pos_right _ w_pos)
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero, Nat.zero_add] at binary
    exact (by decide : ¬ 2 ≤ 1) (binary ▸ power_room)
  have scale : (3 : Nat) ^ 14 * z = 3 ^ 48 * w := by
    dsimp only [z]
    rw [← Nat.mul_assoc, ← pow_add]
  have recentered := power_one_recenter_at_minus_one room u_pos clock (scale.trans binary)
    power_one_fifty_clock_minus_one_reference
  rw [time_form, scale] at recentered
  have less := power_one_lift_below_original_power m_large room_L factor binary (by norm_num)
  have V_large : 8 ≤ V := calc
    _ = (2 : Nat) ^ 3 := by decide
    _ ≤ 2 ^ (L - 27) := Nat.pow_le_pow_right (by decide) remaining_bits
    _ ≤ V := Nat.le_mul_of_pos_right _ u_pos
  obtain ⟨native, earlier, _⟩ := power_three_plus_one_fifteen_paths (k := 15) (e := 2) m_large (by decide) w_pos factor
  change (shortcut^[50]) (3 ^ m + 1) = z - 10 at native
  change (shortcut^[50]) (3 ^ (m - 1) + 1) = 3 ^ 48 * w - 1 at earlier
  have shift : V - 1 + 1 = V := Nat.sub_add_cancel ((by decide : 1 ≤ 8).trans V_large)
  have positive : 0 < V - 1 := Nat.sub_pos_of_lt ((by decide : 1 < 8).trans_le V_large)
  refine ⟨positive, less, shift, power_one_fifty_clock_descendant_residue clock shift binary, ?_, ?_⟩
  · rw [show 80 = 30 + 50 by decide, Function.iterate_add_apply, native]
    exact recentered.1
  · rw [Function.iterate_add_apply, earlier]
    exact recentered.2

#print axioms power_three_plus_one_fifty_clock_signed_descent

end CollatzResearch
