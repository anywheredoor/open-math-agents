import OppositeOffsetBinaryPhase

namespace CollatzResearch

def OffsetThreeFailure (label : Nat → Bool) (n : Nat) : Prop :=
  label n = false ∧ label (n + 3) = true

theorem offset_three_failure_iff_even_center (label : Nat → Bool)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {w : Nat} (positive : 0 < w) :
    OffsetThreeFailure label (9 * w - 1) ↔ OppositeUnitOffsetFailure label (2 * w) := by
  have lower := odd_step (3 * w - 1)
  have upper := odd_step (3 * w)
  rw [show 2 * (3 * w - 1) + 1 = 3 * (2 * w) - 1 by omega, show 3 * (3 * w - 1) + 2 = 9 * w - 1 by omega] at lower
  rw [show 2 * (3 * w) + 1 = 3 * (2 * w) + 1 by omega, show 3 * (3 * w) + 2 = 9 * w - 1 + 3 by omega] at upper
  simp only [OffsetThreeFailure, OppositeUnitOffsetFailure, lower, upper]

theorem odd_offset_three_binary_phase (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {h u : Nat} (positive : 0 < u) (odd : u % 2 = 1)
    (failure : OffsetThreeFailure label (9 * ((2 : Nat) ^ (h + 2) * u) - 1)) :
    let T := (3 : Nat) ^ (h + 3) * u
    OffsetThreeFailure label (9 * (3 * ((2 : Nat) ^ h * u)) - 1) ∨
      T % 4 = 1 ∧ label (T / 4) = true ∧ label (9 * (T / 4) + 2) = false := by
  have start := (offset_three_failure_iff_even_center label odd_step (Nat.mul_pos (Nat.two_pow_pos _) positive)).mp failure
  rw [show (2 : Nat) * (2 ^ (h + 2) * u) = 2 ^ (h + 1 + 2) * u by
    rw [show h + 1 + 2 = h + 2 + 1 by omega, pow_succ' (2 : Nat) (h + 2), Nat.mul_assoc]] at start
  rcases opposite_offset_binary_phase_descent label halve odd_step positive odd start with smaller | other
  · have scale : 3 * ((2 : Nat) ^ (h + 1) * u) = 2 * (3 * (2 ^ h * u)) := by rw [pow_succ']; ac_rfl
    rw [scale] at smaller
    exact Or.inl ((offset_three_failure_iff_even_center label odd_step
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) positive))).mpr smaller)
  · exact Or.inr other

theorem odd_offset_three_descent_fifty_three (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    OffsetThreeFailure label (432 * j + 53) ↔ OffsetThreeFailure label (288 * j + 35) := by
  have upper := checkedPath_sound label halve odd_step (start := (432, 56)) (finish := (288, 38))
    (word := [.half, .half, .half, .odd, .double, .double, .inverseOdd, .inverseOdd, .double]) (by decide) j
  have lower := checkedPath_sound label halve odd_step (start := (288, 35)) (finish := (432, 53))
    (word := [.odd]) (by decide) j
  simp only [affineValue] at upper lower
  simp only [OffsetThreeFailure, Nat.add_assoc, upper, ← lower]

theorem odd_offset_three_descent_four_sixty_seven (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    OffsetThreeFailure label (576 * j + 467) ↔ OffsetThreeFailure label (486 * j + 395) := by
  have upper := checkedPath_sound label halve odd_step (start := (576, 470)) (finish := (486, 398))
    (word := [.half, .odd, .odd, .half, .odd]) (by decide) j
  have lower := checkedPath_sound label halve odd_step (start := (486, 395)) (finish := (576, 467))
    (word := [.inverseOdd, .double, .double, .inverseOdd, .inverseOdd]) (by decide) j
  simp only [affineValue] at upper lower
  simp only [OffsetThreeFailure, Nat.add_assoc, upper, ← lower]

theorem odd_offset_three_cannot_fail_nine_seventeen (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    ¬ OffsetThreeFailure label (1152 * j + 917) := by
  have joined := checkedPath_sound label halve odd_step (start := (1152, 920)) (finish := (1152, 917))
    (word := [.half, .half, .half, .odd, .odd, .half, .half, .inverseOdd, .double, .double, .double, .double,
      .double, .inverseOdd]) (by decide) j
  simp only [affineValue] at joined
  intro failure
  exact Bool.noConfusion (failure.2.symm.trans (joined.trans failure.1))

#print axioms odd_offset_three_binary_phase
#print axioms odd_offset_three_descent_fifty_three
#print axioms odd_offset_three_descent_four_sixty_seven
#print axioms odd_offset_three_cannot_fail_nine_seventeen

end CollatzResearch
