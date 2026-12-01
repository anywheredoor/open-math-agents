import OddNineHighPhase
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem odd_nine_high_upper_first (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    label (4782969 * k + 2) = label (107495424 * k + 38) := by
  calc
    _ = label (45349632 * k + 17) :=
      checkedPath_sound label halve odd_step (start := (4782969, 2)) (finish := (45349632, 17))
        (word := [.double, .double, .inverseOdd, .double, .double, .inverseOdd, .double, .inverseOdd]) (by decide) k
    _ = _ :=
      checkedPath_sound label halve odd_step (start := (45349632, 17)) (finish := (107495424, 38))
        (word := [.inverseOdd, .double, .double, .inverseOdd, .inverseOdd, .double]) (by decide) k

private theorem odd_nine_high_upper_second (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    label (107495424 * k + 35) = label (127401984 * k + 38) := by
  calc
    _ = label (35831808 * k + 11) :=
      checkedPath_sound label halve odd_step (start := (107495424, 35)) (finish := (35831808, 11))
        (word := [.odd, .odd, .half, .half, .inverseOdd, .double, .inverseOdd, .inverseOdd]) (by decide) k
    _ = _ :=
      checkedPath_sound label halve odd_step (start := (35831808, 11)) (finish := (127401984, 38))
        (word := [.double, .double, .inverseOdd, .inverseOdd, .double]) (by decide) k

private theorem odd_nine_high_upper_last (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    label (127401984 * k + 35) = label (33554432 * k + 1) := by
  calc
    _ = label (13436928 * k + 4) :=
      checkedPath_sound label halve odd_step (start := (127401984, 35)) (finish := (13436928, 4))
        (word := [.odd, .odd, .half, .half, .half, .half, .odd, .half]) (by decide) k
    _ = label (10616832 * k + 1) :=
      checkedPath_sound label halve odd_step (start := (13436928, 4)) (finish := (10616832, 1))
        (word := [.half, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd]) (by decide) k
    _ = _ :=
      checkedPath_sound label halve odd_step (start := (10616832, 1)) (finish := (33554432, 1))
        (word := [.double, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd]) (by decide) k

/-- At binary depth twenty-four, two smaller odd comparisons transfer
the positive label to the upper arm at scale two. -/
theorem odd_nine_high_upper_transfer (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat)
    (good : label (150994944 * k + 2) = true) :
    OffsetThreeFailure label (107495424 * k + 35) ∨ OffsetThreeFailure label (127401984 * k + 35) ∨
      label (33554432 * k + 1) = true := by
  have walk : (shortcut^[24]) (150994944 * k + 2) = 4782969 * k + 2 := by
    have path := nine_upper_half_odd_runs 12 k
    rw [show (4 : Nat) ^ 12 = 16777216 by decide, show (3 : Nat) ^ 12 = 531441 by decide] at path
    rw [show 9 * (16777216 * k) = 150994944 * k by ring, show 9 * (531441 * k) = 4782969 * k by ring] at path
    exact path
  have start := (congrArg label walk).symm.trans ((shortcut_iterate_label label halve odd_step 24 _).trans good)
  have first_upper := (odd_nine_high_upper_first label halve odd_step k).symm.trans start
  cases first : label (107495424 * k + 35) with
  | false => exact Or.inl ⟨first, by simpa only [Nat.add_assoc] using first_upper⟩
  | true =>
    have second_upper := (odd_nine_high_upper_second label halve odd_step k).symm.trans first
    cases second : label (127401984 * k + 35) with
    | false => exact Or.inr (Or.inl ⟨second, by simpa only [Nat.add_assoc] using second_upper⟩)
    | true => exact Or.inr (Or.inr ((odd_nine_high_upper_last label halve odd_step k).symm.trans second))

theorem odd_nine_coprime_seventeen_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (108 * j + 89) = label (288 * j + 236) ∧ label (288 * j + 233) = label (486 * j + 395) := by
  exact ⟨checkedPath_sound label halve odd_step (start := (108, 89)) (finish := (288, 236))
      (word := [.inverseOdd, .double, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (288, 233)) (finish := (486, 395))
      (word := [.odd, .half, .odd, .odd]) (by decide) j⟩

theorem odd_nine_coprime_twenty_three_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (324 * j + 209) = label (1152 * j + 740) ∧ label (1152 * j + 737) = label (1458 * j + 935) := by
  exact ⟨checkedPath_sound label halve odd_step (start := (324, 209)) (finish := (1152, 740))
      (word := [.inverseOdd, .double, .inverseOdd, .double, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (1152, 737)) (finish := (1458, 935))
      (word := [.odd, .half, .odd, .half, .odd, .odd]) (by decide) j⟩

#print axioms odd_nine_high_upper_transfer
#print axioms odd_nine_coprime_seventeen_paths
#print axioms odd_nine_coprime_twenty_three_paths

end CollatzResearch
