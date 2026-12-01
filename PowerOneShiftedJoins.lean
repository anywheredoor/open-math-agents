import GrowingResidueTransport
import Mathlib.Tactic.Ring

namespace CollatzResearch

/-- Test an affine meeting of two shifts of the same cofactor. A meeting
on the representative extends to the entire residue when the slopes agree. -/
def powerOneShiftedJoinCheck (a c b d t w : Nat) : Bool :=
  let r := w % 2 ^ t
  let x := 3 ^ a * r - c
  let y := 3 ^ b * r - d
  decide (c ≤ 3 ^ a * r ∧ d ≤ 3 ^ b * r ∧
    (shortcut^[t]) x = (shortcut^[t]) y ∧ a + oddSteps t x = b + oddSteps t y)

theorem power_one_shifted_join_sound {a c b d t w : Nat}
    (checked : powerOneShiftedJoinCheck a c b d t w = true) :
    (shortcut^[t]) (3 ^ a * w - c) = (shortcut^[t]) (3 ^ b * w - d) := by
  let p := (2 : Nat) ^ t
  let r := w % p
  let q := w / p
  let x := (3 : Nat) ^ a * r - c
  let y := (3 : Nat) ^ b * r - d
  change decide (c ≤ 3 ^ a * r ∧ d ≤ 3 ^ b * r ∧
    (shortcut^[t]) x = (shortcut^[t]) y ∧ a + oddSteps t x = b + oddSteps t y) = true at checked
  obtain ⟨left_room, right_room, meet, balance⟩ := of_decide_eq_true checked
  have split : r + p * q = w := Nat.mod_add_div w p
  have lift_left : (3 : Nat) ^ a * w = 3 ^ a * r + p * (3 ^ a * q) := by rw [← split]; ring
  have lift_right : (3 : Nat) ^ b * w = 3 ^ b * r + p * (3 ^ b * q) := by rw [← split]; ring
  have left : (3 : Nat) ^ a * w - c = x + 2 ^ t * (3 ^ a * q) := by
    change (3 : Nat) ^ a * w - c = (3 ^ a * r - c) + p * (3 ^ a * q)
    omega
  have right : (3 : Nat) ^ b * w - d = y + 2 ^ t * (3 ^ b * q) := by
    change (3 : Nat) ^ b * w - d = (3 ^ b * r - d) + p * (3 ^ b * q)
    omega
  have slopes : (3 : Nat) ^ oddSteps t x * (3 ^ a * q) = 3 ^ oddSteps t y * (3 ^ b * q) := calc
    _ = 3 ^ (a + oddSteps t x) * q := by rw [pow_add]; ac_rfl
    _ = 3 ^ (b + oddSteps t y) * q := by rw [balance]
    _ = _ := by rw [pow_add]; ac_rfl
  rw [left, right, (shortcut_translate_odd_count t x (3 ^ a * q)).2,
    (shortcut_translate_odd_count t y (3 ^ b * q)).2, meet, slopes]

#print axioms power_one_shifted_join_sound

end CollatzResearch
