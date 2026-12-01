import DyadicMixing
import Mathlib.Tactic.Ring

namespace CollatzResearch

structure LowPowerOffsetComparison where
  higherExponent : Nat
  nativeMultiplier : Nat
  nativeConstant : Nat
  comparisonMultiplier : Nat
  comparisonConstant : Nat
  mergeClock : Nat
  mergeResidue : Nat

/-- Checked comparison data for each binary valuation from four through ten. -/
def lowPowerOffsetComparison : Nat → LowPowerOffsetComparison
  | 4 => ⟨1, 27, 10, 81, 26, 6, 38⟩
  | 5 => ⟨4, 243, 107, 243, 95, 8, 83⟩
  | 6 => ⟨1, 81, 38, 81, 37, 3, 7⟩
  | 7 => ⟨3, 243, 118, 243, 115, 6, 13⟩
  | 8 => ⟨2, 2187, 1079, 2187, 1066, 8, 97⟩
  | 9 => ⟨1, 729, 362, 729, 361, 3, 3⟩
  | 10 => ⟨0, 2187, 1090, 2187, 1093, 6, 24⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private theorem low_valuation_cases {v : Nat} (lower : 4 ≤ v) (upper : v ≤ 10) :
    v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega

private theorem shortcut_affine_from_two_samples {steps n scale base width : Nat}
    (at_zero : (shortcut^[steps]) n = base)
    (at_one : (shortcut^[steps]) (n + 2 ^ steps * scale) = base + width) (u : Nat) :
    (shortcut^[steps]) (n + 2 ^ steps * (scale * u)) = width * u + base := by
  obtain ⟨stride, _, translate⟩ := iterate_translate steps n
  rw [translate, at_zero] at at_one
  have width_eq : stride * scale = width := Nat.add_left_cancel at_one
  rw [translate, at_zero, ← Nat.mul_assoc, width_eq, Nat.add_comm]

private theorem low_power_prefix_samples {v : Nat} (lower : 4 ≤ v) (upper : v ≤ 10) :
    let row := lowPowerOffsetComparison v
    let native := (2 : Nat) ^ v - 5
    let scale := (3 : Nat) ^ row.higherExponent
    let comparison := scale * (2 ^ v - 7) + 1
    (shortcut^[v + 1]) native = row.nativeConstant ∧
      (shortcut^[v + 1]) (native + 2 ^ (v + 1) * 1) = row.nativeConstant + row.nativeMultiplier ∧
      (shortcut^[v + 1]) comparison = row.comparisonConstant ∧
      (shortcut^[v + 1]) (comparison + 2 ^ (v + 1) * scale) = row.comparisonConstant + row.comparisonMultiplier := by
  rcases low_valuation_cases lower upper with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- At the first step after the signed prefix, the two power orbits
are affine functions of the odd cofactor parameter. -/
theorem power_offsets_after_low_valuation {m v u : Nat} (lower : 4 ≤ v) (upper : v ≤ 10)
    (factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1)) :
    let row := lowPowerOffsetComparison v
    (shortcut^[v + 1]) (3 ^ m + 2) = row.nativeMultiplier * u + row.nativeConstant ∧
      (shortcut^[v + 1]) (3 ^ (m + row.higherExponent) + 1) =
        row.comparisonMultiplier * u + row.comparisonConstant := by
  let row := lowPowerOffsetComparison v
  let scale := (3 : Nat) ^ row.higherExponent
  have room : 7 ≤ (2 : Nat) ^ v := (by decide : 7 ≤ (2 : Nat) ^ 4).trans
    (Nat.pow_le_pow_right (by decide) lower)
  have expanded : (3 : Nat) ^ m + 7 = 2 ^ (v + 1) * u + 2 ^ v := by rw [factor, pow_succ]; ring
  have left : (3 : Nat) ^ m + 2 = (2 ^ v - 5) + 2 ^ (v + 1) * (1 * u) := calc
    _ = (3 ^ m + 7) - 5 := (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
    _ = _ := by rw [expanded, Nat.add_sub_assoc (by omega : 5 ≤ (2 : Nat) ^ v), Nat.one_mul, Nat.add_comm]
  have right : (3 : Nat) ^ (m + row.higherExponent) + 1 =
      scale * (2 ^ v - 7) + 1 + 2 ^ (v + 1) * (scale * u) := by
    have pow_form : (3 : Nat) ^ m = ((3 : Nat) ^ m + 7) - 7 := (Nat.add_sub_cancel _ _).symm
    rw [pow_add, pow_form, expanded, Nat.add_sub_assoc room]
    change (2 ^ (v + 1) * u + (2 ^ v - 7)) * scale + 1 = _
    ring
  obtain ⟨left_zero, left_one, right_zero, right_one⟩ := low_power_prefix_samples lower upper
  exact ⟨(congrArg (shortcut^[v + 1]) left).trans (shortcut_affine_from_two_samples left_zero left_one u),
    (congrArg (shortcut^[v + 1]) right).trans (shortcut_affine_from_two_samples right_zero right_one u)⟩

private theorem low_power_tail_samples {v : Nat} (lower : 4 ≤ v) (upper : v ≤ 10) :
    let row := lowPowerOffsetComparison v
    let t := row.mergeClock
    let x := row.nativeMultiplier * row.mergeResidue + row.nativeConstant
    let y := row.comparisonMultiplier * row.mergeResidue + row.comparisonConstant
    (shortcut^[t]) x = (shortcut^[t]) y ∧
      (shortcut^[t]) (x + 2 ^ t * row.nativeMultiplier) = (shortcut^[t]) (y + 2 ^ t * row.comparisonMultiplier) := by
  rcases low_valuation_cases lower upper with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- One affine residue in every low-valuation row has a checked meeting. -/
theorem low_power_offset_meets_on_residue {v u : Nat} (lower : 4 ≤ v) (upper : v ≤ 10)
    (bits : u % 2 ^ (lowPowerOffsetComparison v).mergeClock = (lowPowerOffsetComparison v).mergeResidue) :
    let row := lowPowerOffsetComparison v
    (shortcut^[row.mergeClock]) (row.nativeMultiplier * u + row.nativeConstant) =
      (shortcut^[row.mergeClock]) (row.comparisonMultiplier * u + row.comparisonConstant) := by
  let row := lowPowerOffsetComparison v
  let t := row.mergeClock
  let x := row.nativeMultiplier * row.mergeResidue + row.nativeConstant
  let y := row.comparisonMultiplier * row.mergeResidue + row.comparisonConstant
  let q := u / 2 ^ t
  have split : u = row.mergeResidue + 2 ^ t * q := (Nat.mod_add_div _ _).symm.trans
    (congrArg (fun r => r + 2 ^ t * q) bits)
  have left : row.nativeMultiplier * u + row.nativeConstant = x + 2 ^ t * (row.nativeMultiplier * q) := by
    rw [split]; dsimp only [x]; ring
  have right : row.comparisonMultiplier * u + row.comparisonConstant = y + 2 ^ t * (row.comparisonMultiplier * q) := by
    rw [split]; dsimp only [y]; ring
  obtain ⟨first, second⟩ := low_power_tail_samples lower upper
  obtain ⟨a, _, f⟩ := iterate_translate t x
  obtain ⟨b, _, g⟩ := iterate_translate t y
  change (shortcut^[t]) x = (shortcut^[t]) y at first
  change (shortcut^[t]) (x + 2 ^ t * row.nativeMultiplier) =
    (shortcut^[t]) (y + 2 ^ t * row.comparisonMultiplier) at second
  rw [f, g, first] at second
  have strides : a * row.nativeMultiplier = b * row.comparisonMultiplier := Nat.add_left_cancel second
  change (shortcut^[t]) (row.nativeMultiplier * u + row.nativeConstant) =
    (shortcut^[t]) (row.comparisonMultiplier * u + row.comparisonConstant)
  rw [left, right, f, g, first, ← Nat.mul_assoc, ← Nat.mul_assoc, strides]

#print axioms power_offsets_after_low_valuation
#print axioms low_power_offset_meets_on_residue

end CollatzResearch
