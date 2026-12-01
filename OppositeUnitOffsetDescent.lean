import AffineOrbitPaths
import LateForwardDescent

namespace CollatzResearch

def OppositeUnitOffsetFailure (label : Nat → Bool) (a : Nat) : Prop :=
  label (3 * a - 1) = false ∧ label (3 * a + 1) = true

theorem shortcut_odd_half_at_plus_one (a : Nat) :
    (shortcut^[2]) (4 * a + 1) = 3 * a + 1 := by
  have first : shortcut (4 * a + 1) = 6 * a + 2 := by
    rw [shortcut, if_neg (by omega : (4 * a + 1) % 2 ≠ 0)]
    omega
  have second : shortcut (6 * a + 2) = 3 * a + 1 := by
    rw [shortcut, if_pos (by omega : (6 * a + 2) % 2 = 0)]
    omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first, second]

theorem shortcut_odd_half_runs_at_plus_one (h a : Nat) :
    (shortcut^[2 * h]) ((4 : Nat) ^ h * a + 1) = 3 ^ h * a + 1 := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 2 by omega, Function.iterate_add_apply, pow_succ' (4 : Nat), Nat.mul_assoc,
      shortcut_odd_half_at_plus_one]
    rw [show 3 * (4 ^ h * a) + 1 = 4 ^ h * (3 * a) + 1 by ac_rfl, ih, pow_succ (3 : Nat), Nat.mul_assoc]

/-- The common binary factor produces different ternary multipliers on
the two opposite offsets. -/
theorem opposite_unit_offset_exit (h z : Nat) (positive : 0 < z) :
    (shortcut^[2 * h]) (3 * (4 ^ h * z) - 1) = 3 ^ (2 * h + 1) * z - 1 ∧
      (shortcut^[2 * h]) (3 * (4 ^ h * z) + 1) = 3 ^ (h + 1) * z + 1 := by
  constructor
  · have base : (4 : Nat) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; rfl
    rw [base, show (3 : Nat) * (2 ^ (2 * h) * z) = 2 ^ (2 * h) * (3 * z) by ac_rfl,
      all_odd_stretch (Nat.mul_pos (by decide) positive), pow_succ (3 : Nat), Nat.mul_assoc]
  · rw [show (3 : Nat) * (4 ^ h * z) = 4 ^ h * (3 * z) by ac_rfl, shortcut_odd_half_runs_at_plus_one,
      pow_succ (3 : Nat), Nat.mul_assoc]

/-- A convergent successor of a failing odd multiple of three forces
one of two opposite-offset failures. Both centers are one modulo four. -/
theorem rising_boundary_has_opposite_unit_offset_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat) (good : label (6 * k + 4) = true) (bad : label (6 * k + 3) = false) :
    OppositeUnitOffsetFailure label (8 * k + 5) ∨ OppositeUnitOffsetFailure label (16 * k + 9) := by
  have start := checkedPath_sound label halve odd_step (start := (6, 4)) (finish := (24, 16))
    (word := [.double, .double]) (by decide) k
  have middle := checkedPath_sound label halve odd_step (start := (24, 14)) (finish := (48, 28))
    (word := [.double]) (by decide) k
  have finish := checkedPath_sound label halve odd_step (start := (48, 26)) (finish := (6, 3))
    (word := [.half, .odd, .half, .half, .inverseOdd]) (by decide) k
  simp only [affineValue] at start middle finish
  have first_good : label (24 * k + 16) = true := start.symm.trans good
  have second_bad : label (48 * k + 26) = false := finish.trans bad
  have first_form : OppositeUnitOffsetFailure label (8 * k + 5) ↔
      label (24 * k + 14) = false ∧ label (24 * k + 16) = true := by
    unfold OppositeUnitOffsetFailure
    rw [show 3 * (8 * k + 5) - 1 = 24 * k + 14 by omega, show 3 * (8 * k + 5) + 1 = 24 * k + 16 by omega]
  have second_form : OppositeUnitOffsetFailure label (16 * k + 9) ↔
      label (48 * k + 26) = false ∧ label (48 * k + 28) = true := by
    unfold OppositeUnitOffsetFailure
    rw [show 3 * (16 * k + 9) - 1 = 48 * k + 26 by omega, show 3 * (16 * k + 9) + 1 = 48 * k + 28 by omega]
  cases split : label (24 * k + 14) with
  | false => exact Or.inl (first_form.mpr ⟨split, first_good⟩)
  | true => exact Or.inr (second_form.mpr ⟨second_bad, middle.symm.trans split⟩)

private theorem opposite_unit_offset_transfer (label : Nat → Bool) {a b : Nat}
    (left : label (3 * a - 1) = label (3 * b - 1)) (right : label (3 * a + 1) = label (3 * b + 1)) :
    OppositeUnitOffsetFailure label a ↔ OppositeUnitOffsetFailure label b := by
  simp only [OppositeUnitOffsetFailure, left, right]

theorem opposite_unit_offset_one_mod_eight (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    OppositeUnitOffsetFailure label (8 * k + 1) ↔ OppositeUnitOffsetFailure label (6 * k + 1) := by
  apply opposite_unit_offset_transfer label
  · rw [show 3 * (8 * k + 1) - 1 = 24 * k + 2 by omega, show 3 * (6 * k + 1) - 1 = 18 * k + 2 by omega]
    exact checkedPath_sound label halve odd_step (start := (24, 2)) (finish := (18, 2))
      (word := [.half, .odd]) (by decide) k
  · rw [show 3 * (8 * k + 1) + 1 = 24 * k + 4 by omega, show 3 * (6 * k + 1) + 1 = 18 * k + 4 by omega]
    exact checkedPath_sound label halve odd_step (start := (24, 4)) (finish := (18, 4))
      (word := [.half, .half, .odd, .double]) (by decide) k

theorem opposite_unit_offset_twelve_mod_sixteen (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    OppositeUnitOffsetFailure label (16 * k + 12) ↔ OppositeUnitOffsetFailure label (12 * k + 9) := by
  apply opposite_unit_offset_transfer label
  · rw [show 3 * (16 * k + 12) - 1 = 48 * k + 35 by omega, show 3 * (12 * k + 9) - 1 = 36 * k + 26 by omega]
    exact checkedPath_sound label halve odd_step (start := (48, 35)) (finish := (36, 26))
      (word := [.odd, .odd, .half, .half, .inverseOdd, .double]) (by decide) k
  · rw [show 3 * (16 * k + 12) + 1 = 48 * k + 37 by omega, show 3 * (12 * k + 9) + 1 = 36 * k + 28 by omega]
    exact checkedPath_sound label halve odd_step (start := (48, 37)) (finish := (36, 28))
      (word := [.odd, .half]) (by decide) k

theorem opposite_unit_offset_thirteen_mod_thirty_two (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    OppositeUnitOffsetFailure label (32 * k + 13) ↔ OppositeUnitOffsetFailure label (12 * k + 5) := by
  apply opposite_unit_offset_transfer label
  · rw [show 3 * (32 * k + 13) - 1 = 96 * k + 38 by omega, show 3 * (12 * k + 5) - 1 = 36 * k + 14 by omega]
    exact checkedPath_sound label halve odd_step (start := (96, 38)) (finish := (36, 14))
      (word := [.half, .odd, .odd, .half, .half, .inverseOdd, .double]) (by decide) k
  · rw [show 3 * (32 * k + 13) + 1 = 96 * k + 40 by omega, show 3 * (12 * k + 5) + 1 = 36 * k + 16 by omega]
    exact checkedPath_sound label halve odd_step (start := (96, 40)) (finish := (36, 16))
      (word := [.half, .half, .half, .odd, .double]) (by decide) k

#print axioms opposite_unit_offset_exit
#print axioms rising_boundary_has_opposite_unit_offset_failure
#print axioms opposite_unit_offset_one_mod_eight
#print axioms opposite_unit_offset_twelve_mod_sixteen
#print axioms opposite_unit_offset_thirteen_mod_thirty_two

end CollatzResearch
