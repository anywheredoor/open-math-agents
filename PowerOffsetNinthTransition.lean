import PowerOffsetAdaptiveJoin
import ShiftedThreeCycleTransitions

namespace CollatzResearch

/-- Every sufficiently long signed prefix with unequal labels forces a
single-factor-of-nine disagreement at a phase-dependent binary lift. -/
theorem power_offset_failure_has_ninth_edge (label : Nat → Bool) (stable : ∀ n, label (shortcut n) = label n)
    {m k e w : Nat} (phase : e < 3) (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + e) * w)
    (good : label ((3 : Nat) ^ (m + 33) + 1) = true) (bad : label ((3 : Nat) ^ m + 2) = false) :
    let c := if e = 0 then 7 else if e = 1 then 10 else 5
    let u := if e = 0 then 3 * w else 9 * w
    ∃ j < 3, label (8 ^ (50 + k + j) * u - c) = true ∧
      label (9 * (8 ^ (50 + k + j) * u) - c) = false := by
  have w_pos : 0 < w := by
    by_contra! zero
    rw [show w = 0 by omega, Nat.mul_zero] at factor
    exact (Nat.succ_ne_zero (3 ^ m + 6)) factor
  have carry {t c x u : Nat} (offset : c = 5 ∨ c = 7 ∨ c = 10) (room : 2 ≤ u)
      (scale : x = 9 ^ (50 + k) * u)
      (left : (shortcut^[t]) ((3 : Nat) ^ m + 2) = 729 * x - c)
      (right : (shortcut^[t]) ((3 : Nat) ^ (m + 33) + 1) = x - c) :
      ∃ j < 3, label (8 ^ (50 + k + j) * u - c) = true ∧
        label (9 * (8 ^ (50 + k + j) * u) - c) = false := by
    have left_bad := (label_iterate_of_stable label stable t ((3 : Nat) ^ m + 2)).trans bad
    have right_good := (label_iterate_of_stable label stable t ((3 : Nat) ^ (m + 33) + 1)).trans good
    rw [left, scale] at left_bad
    rw [right, scale] at right_good
    have high : 729 * (9 ^ (50 + k) * u) = 9 ^ (50 + k + 3) * u := by rw [pow_add]; ring
    rw [high] at left_bad
    exact shifted_failure_has_ninth_edge label stable offset room right_good left_bad
  have seven_scale : (3 : Nat) ^ 101 * 9 ^ k * w = 9 ^ (50 + k) * (3 * w) := by rw [pow_add]; ring
  have later_scale : (3 : Nat) * (3 ^ 101 * 9 ^ k * w) = 9 ^ (50 + k) * (9 * w) := by rw [pow_add]; ring
  have values : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases values with rfl | rfl | rfl
  · obtain ⟨left, right⟩ := power_offsets_at_aligned_seven_phase (by simpa only [Nat.add_zero] using factor)
    exact carry (Or.inr (Or.inl rfl)) (by omega : 2 ≤ 3 * w) seven_scale left right
  · obtain ⟨left, right⟩ := power_offsets_at_aligned_ten_phase factor
    exact carry (Or.inr (Or.inr rfl)) (by omega : 2 ≤ 9 * w) later_scale left right
  · obtain ⟨left, right⟩ := power_offsets_at_aligned_five_phase factor
    exact carry (Or.inl rfl) (by omega : 2 ≤ 9 * w) later_scale left right

#print axioms power_offset_failure_has_ninth_edge

end CollatzResearch
