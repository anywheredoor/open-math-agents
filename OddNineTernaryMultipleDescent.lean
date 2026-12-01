import OddNineHighPhase
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem odd_nine_high_first_path (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (4782969 * j + 4782971) = label (107495424 * j + 107495462) := by
  calc
    _ = label (45349632 * j + 45349649) :=
      checkedPath_sound label halve odd_step (start := (4782969, 4782971)) (finish := (45349632, 45349649))
        (word := [.double, .double, .inverseOdd, .double, .double, .inverseOdd, .double, .inverseOdd]) (by decide) j
    _ = _ := checkedPath_sound label halve odd_step (start := (45349632, 45349649))
      (finish := (107495424, 107495462))
      (word := [.inverseOdd, .double, .double, .inverseOdd, .inverseOdd, .double]) (by decide) j

private theorem odd_nine_high_second_path (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (107495424 * j + 107495459) = label (75497472 * j + 75497474) := by
  calc
    _ = label (11337408 * j + 11337412) :=
      checkedPath_sound label halve odd_step (start := (107495424, 107495459)) (finish := (11337408, 11337412))
        (word := [.odd, .odd, .half, .half, .half, .half, .odd, .half]) (by decide) j
    _ = label (8957952 * j + 8957953) :=
      checkedPath_sound label halve odd_step (start := (11337408, 11337412)) (finish := (8957952, 8957953))
        (word := [.half, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd]) (by decide) j
    _ = label (28311552 * j + 28311553) :=
      checkedPath_sound label halve odd_step (start := (8957952, 8957953)) (finish := (28311552, 28311553))
        (word := [.double, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd]) (by decide) j
    _ = _ := checkedPath_sound label halve odd_step (start := (28311552, 28311553)) (finish := (75497472, 75497474))
      (word := [.double, .inverseOdd, .double]) (by decide) j

/-- If the cofactor is a multiple of `3 * 2^22`, an odd offset failure
transfers to at least one of two strictly smaller odd comparisons. -/
theorem odd_nine_high_ternary_multiple_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat)
    (failure : OffsetThreeFailure label (113246208 * j + 113246207)) :
    OffsetThreeFailure label (107495424 * j + 107495459) ∨
      OffsetThreeFailure label (75497472 * j + 75497471) := by
  have initial : (shortcut^[22]) (113246208 * j + 113246210) = 4782969 * j + 4782971 := by
    have walk := nine_upper_half_odd_runs 11 (3 * (j + 1))
    rw [show (4 : Nat) ^ 11 = 4194304 by decide, show (3 : Nat) ^ 11 = 177147 by decide] at walk
    rw [show 9 * (4194304 * (3 * (j + 1))) + 2 = 113246208 * j + 113246210 by ring,
      show 9 * (177147 * (3 * (j + 1))) + 2 = 4782969 * j + 4782971 by ring] at walk
    exact walk
  have start : label (113246208 * j + 113246210) = true := by simpa only [Nat.add_assoc] using failure.2
  have middle := (congrArg label initial).symm.trans ((shortcut_iterate_label label halve odd_step 22 _).trans start)
  have first_upper := (odd_nine_high_first_path label halve odd_step j).symm.trans middle
  cases state : label (107495424 * j + 107495459) with
  | false => exact Or.inl ⟨state, by simpa only [Nat.add_assoc] using first_upper⟩
  | true =>
    have second_upper := (odd_nine_high_second_path label halve odd_step j).symm.trans state
    have last := checkedPath_sound label halve odd_step (start := (75497472, 75497471))
      (finish := (113246208, 113246207)) (word := [.odd]) (by decide) j
    exact Or.inr ⟨last.trans failure.1, by simpa only [Nat.add_assoc] using second_upper⟩

#print axioms odd_nine_high_ternary_multiple_descends

end CollatzResearch
