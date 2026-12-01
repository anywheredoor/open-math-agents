import OddThenRisePartners
import Mathlib.Tactic.NormNum

namespace CollatzResearch

def AlternatingResetEighteenJoiningExit (y : Nat) : Prop :=
  y % 98304 = 50095 ∨ y % 98304 = 57103

private theorem reset_eighteen_checked_join (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {y r : Nat} {left right : List OrbitMove} {finish : AffineBranch} (residue : y % 98304 = r)
    (from_y : checkedPath (98304, r) left = some finish)
    (from_shift : checkedPath (98304, r + 18) right = some finish) :
    label (y + 18) = label y := by
  let t := y / 98304
  have y_form : y = 98304 * t + r := by
    rw [Nat.add_comm, ← residue]
    exact (Nat.mod_add_div _ _).symm
  have native := checkedPath_sound label halve odd_step from_y t
  have shift := checkedPath_sound label halve odd_step from_shift t
  rw [y_form, Nat.add_assoc]
  exact shift.trans native.symm

/-- Two exit progressions where the native orbit meets the comparison
shifted by eighteen. -/
theorem alternating_reset_eighteen_joins (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {y : Nat} (exit : AlternatingResetEighteenJoiningExit y) : label (y + 18) = label y := by
  rcases exit with first | second
  · apply reset_eighteen_checked_join label halve odd_step first (finish := (2187, 1115))
      (left := [.odd, .odd, .odd, .odd, .half, .odd, .half, .half, .half, .half, .half, .half, .half, .half, .odd])
      (right := [.odd, .half, .odd, .half, .odd, .half, .half, .odd, .odd, .half, .odd, .half, .half, .half, .half])
    · norm_num [checkedPath, checkedMove, Option.bind]
    · norm_num [checkedPath, checkedMove, Option.bind]
  · apply reset_eighteen_checked_join label halve odd_step second (finish := (2187, 1271))
      (left := [.odd, .odd, .odd, .odd, .half, .half, .half, .half, .half, .half, .odd, .half, .half, .half, .odd])
      (right := [.odd, .half, .odd, .half, .odd, .odd, .half, .half, .half, .odd, .half, .half, .odd, .half, .half])
    · norm_num [checkedPath, checkedMove, Option.bind]
    · norm_num [checkedPath, checkedMove, Option.bind]

#print axioms alternating_reset_eighteen_joins

end CollatzResearch
