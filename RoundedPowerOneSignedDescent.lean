import RoundedPowerOneEarlierCenter

namespace CollatzResearch

def PowerOneMinusOneReference (c s t d : Nat) : Prop :=
  let q := (3 : Int) ^ s
  let ref := 1 - (c : Int) * q
  (scaledShortcut q)^[t] ref = -q ∧ signedShortcutOddCount q t ref = s + d

/-- A return of the reference to minus one lets the candidate move
through its forward clock and then back along a pure odd run. -/
theorem power_one_recenter_at_minus_one {c s z L t d u : Nat}
    (room : c ≤ z) (u_pos : 0 < u) (clock : t ≤ L)
    (factor : (3 : Nat) ^ s * z = 2 ^ L * u + 1) (checked : PowerOneMinusOneReference c s t d) :
    (shortcut^[t]) (z - c) = (shortcut^[d]) (2 ^ (L - t + d) * u - 1) ∧
    (shortcut^[L]) (3 ^ s * z - 1) = u := by
  have ref : (scaledShortcut ((3 : Int) ^ s))^[t] (1 - (c : Int) * 3 ^ s) =
      (3 : Int) ^ s * (-1 : Int) := by
    simpa only [mul_neg, mul_one] using checked.1
  obtain ⟨walk, _⟩ := power_one_recenter_at_earlier_binary_factor_with_extra_odds room factor clock ref checked.2
  have raised : ((shortcut^[t]) (z - c) : Int) + 1 = 3 ^ d * (2 ^ (L - t) * (u : Int)) := by
    rw [walk]
    omega
  have value : (shortcut^[t]) (z - c) + 1 = (3 : Nat) ^ d * (2 ^ (L - t) * u) := by exact_mod_cast raised
  have split : (2 : Nat) ^ (L - t + d) * u = 2 ^ d * (2 ^ (L - t) * u) := by rw [pow_add]; ring
  constructor
  · rw [split, all_odd_stretch (Nat.mul_pos (Nat.two_pow_pos _) u_pos)]
    omega
  · rw [factor, Nat.add_sub_cancel, shortcut_iterate_cancel_binary_factor]

/-- The returned lift is smaller whenever its dyadic factor outweighs
the ternary factor by a factor of two. -/
theorem power_one_minus_one_lift_strictly_smaller {c s z L t d u : Nat}
    (room : 2 * c ≤ z) (clock : t ≤ L) (extra : d ≤ t)
    (factor : (3 : Nat) ^ s * z = 2 ^ L * u + 1) (shrinks : 2 * (3 : Nat) ^ s ≤ 2 ^ (t - d)) :
    (2 : Nat) ^ (L - t + d) * u - 1 < z - c := by
  let V := (2 : Nat) ^ (L - t + d) * u
  have total : (t - d) + (L - t + d) = L := by omega
  have exact_factor : (2 : Nat) ^ (t - d) * V = 2 ^ L * u := by dsimp only [V]; rw [← Nat.mul_assoc, ← pow_add, total]
  have scaled : (3 : Nat) ^ s * (2 * V) < (3 : Nat) ^ s * z := calc
    _ = (2 * (3 : Nat) ^ s) * V := by ac_rfl
    _ ≤ 2 ^ (t - d) * V := Nat.mul_le_mul_right _ shrinks
    _ = 2 ^ L * u := exact_factor
    _ < _ := by rw [factor]; exact Nat.lt_succ_self _
  have small : 2 * V < z := Nat.lt_of_mul_lt_mul_left scaled
  change V - 1 < z - c
  omega

theorem power_one_lift_below_original_power {m v b w L d u : Nat} (m_large : 2 ≤ m) (clock : d ≤ L)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w)
    (binary : (3 : Nat) ^ b * w = 2 ^ L * u + 1)
    (scale : (3 : Nat) ^ b ≤ 2 ^ (v + d)) :
    (2 : Nat) ^ (L - d) * u - 1 < (3 : Nat) ^ m + 1 := by
  let V := (2 : Nat) ^ (L - d) * u
  have exact_factor : (2 : Nat) ^ d * V = 2 ^ L * u := by
    dsimp only [V]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le clock]
  have below : (2 : Nat) ^ (v + d) * V < 3 ^ b * (3 ^ (m - 1) + 5) := calc
    _ = 2 ^ v * (2 ^ d * V) := by rw [pow_add, Nat.mul_assoc]
    _ = 2 ^ v * (2 ^ L * u) := by rw [exact_factor]
    _ < 2 ^ v * (3 ^ b * w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos v)
      rw [binary]
      exact Nat.lt_succ_self _
    _ = _ := by rw [factor]; ring
  have smaller : V < (3 : Nat) ^ (m - 1) + 5 := Nat.lt_of_mul_lt_mul_left
    (below.trans_le (Nat.mul_le_mul_right _ scale))
  have successor : (3 : Nat) ^ m = 3 * 3 ^ (m - 1) := calc
    _ = (3 : Nat) ^ (m - 1 + 1) := congrArg (fun j : Nat => (3 : Nat) ^ j) (by omega)
    _ = _ := pow_succ' _ _
  have previous_large : 3 ≤ (3 : Nat) ^ (m - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) (by omega : 1 ≤ m - 1)
  change V - 1 < (3 : Nat) ^ m + 1
  omega

#print axioms power_one_recenter_at_minus_one
#print axioms power_one_minus_one_lift_strictly_smaller
#print axioms power_one_lift_below_original_power

end CollatzResearch
