import PowerOffsetExit
import ShiftedThreeCycleTransitions

namespace CollatzResearch

private theorem affine_meeting_from_two_samples {t x y l r : Nat}
    (first : (shortcut^[t]) x = (shortcut^[t]) y)
    (second : (shortcut^[t]) (x + 2 ^ t * l) = (shortcut^[t]) (y + 2 ^ t * r)) (u : Nat) :
    (shortcut^[t]) (x + 2 ^ t * (l * u)) = (shortcut^[t]) (y + 2 ^ t * (r * u)) := by
  obtain ⟨a, _, left⟩ := iterate_translate t x
  obtain ⟨b, _, right⟩ := iterate_translate t y
  rw [left, right, first] at second
  have slopes : a * l = b * r := Nat.add_left_cancel second
  rw [left, right, first, ← Nat.mul_assoc, ← Nat.mul_assoc, slopes]

private theorem tripling_plus_four_meets {b : Nat} (bits : b % 8 = 4) :
    (shortcut^[3]) b = (shortcut^[3]) (3 * b + 4) := by
  let u := b / 8
  have start : b = 4 + 8 * u := by rw [← bits]; exact (Nat.mod_add_div _ _).symm
  have right : 3 * b + 4 = 16 + 8 * (3 * u) := by rw [start]; omega
  have trace := affine_meeting_from_two_samples (t := 3) (x := 4) (y := 16) (l := 1) (r := 3)
    (by decide) (by decide) u
  calc
    _ = (shortcut^[3]) (4 + 8 * u) := congrArg (shortcut^[3]) start
    _ = (shortcut^[3]) (16 + 8 * (3 * u)) := by simpa only [Nat.one_mul, Nat.reducePow] using trace
    _ = _ := congrArg (shortcut^[3]) right.symm

private theorem ninth_plus_seventeen_meets {b : Nat} (bits : b % 64 = 17) :
    (shortcut^[6]) b = (shortcut^[6]) (9 * b + 17) := by
  let u := b / 64
  have start : b = 17 + 64 * u := by rw [← bits]; exact (Nat.mod_add_div _ _).symm
  have right : 9 * b + 17 = 170 + 64 * (9 * u) := by rw [start]; omega
  have trace := affine_meeting_from_two_samples (t := 6) (x := 17) (y := 170) (l := 1) (r := 9)
    (by decide) (by decide) u
  calc
    _ = (shortcut^[6]) (17 + 64 * u) := congrArg (shortcut^[6]) start
    _ = (shortcut^[6]) (170 + 64 * (9 * u)) := by simpa only [Nat.one_mul, Nat.reducePow] using trace
    _ = _ := congrArg (shortcut^[6]) right.symm

private theorem tripling_minus_seven_meets {b : Nat} (bits : b % 64 = 13) :
    (shortcut^[6]) b = (shortcut^[6]) (3 * b - 7) := by
  let u := b / 64
  have start : b = 13 + 64 * u := by rw [← bits]; exact (Nat.mod_add_div _ _).symm
  have right : 3 * b - 7 = 32 + 64 * (3 * u) := by rw [start]; omega
  have trace := affine_meeting_from_two_samples (t := 6) (x := 13) (y := 32) (l := 1) (r := 3)
    (by decide) (by decide) u
  calc
    _ = (shortcut^[6]) (13 + 64 * u) := congrArg (shortcut^[6]) start
    _ = (shortcut^[6]) (32 + 64 * (3 * u)) := by simpa only [Nat.one_mul, Nat.reducePow] using trace
    _ = _ := congrArg (shortcut^[6]) right.symm

private theorem orbit_labels_agree_at_meeting (label : Nat → Bool) (stable : ∀ x, label (shortcut x) = label x)
    {s x y : Nat} (meet : (shortcut^[s]) x = (shortcut^[s]) y) : label x = label y := by
  have left := label_iterate_of_stable label stable s x
  rw [meet] at left
  exact left.symm.trans (label_iterate_of_stable label stable s y)

/-- A one-bit disagreement at the signed three-cycle gives an explicit
oriented comparison as soon as the two parity words separate. -/
theorem one_bit_shift_failure_at_cycle_exit (label : Nat → Bool)
    (stable : ∀ n, label (shortcut n) = label n) {k e w : Nat}
    (blocks : 0 < k) (phase : e < 3) (odd : w % 2 = 1)
    (good : label (2 ^ (3 * k + e) * w - 5) = true)
    (bad : label (2 * (2 ^ (3 * k + e) * w) - 5) = false) :
    let a := (9 : Nat) ^ k * w
    if e = 0 then
      let b := (a - 5) / 2
      label b = true ∧ label (3 * b + 4) = false ∧ b % 8 ≠ 4
    else if e = 1 then
      let b := (3 * a - 7) / 2
      label b = true ∧ label (9 * b + 17) = false ∧ b % 64 ≠ 17
    else
      let b := (9 * a - 5) / 2
      label b = false ∧ label (3 * b - 7) = true ∧ b % 64 ≠ 13 := by
  let a := (9 : Nat) ^ k * w
  have w_pos : 0 < w := by omega
  have a_big : 9 ≤ a := calc
    _ ≤ (9 : Nat) ^ k := Nat.pow_le_pow_right (by decide : 0 < (9 : Nat)) blocks
    _ ≤ a := Nat.le_mul_of_pos_right _ w_pos
  have a_odd : a % 2 = 1 := Nat.odd_iff.mp
    ((show Odd (9 : Nat) by decide).pow.mul (Nat.odd_iff.mpr odd))
  have binary : (2 : Nat) ^ (3 * k + e) = 8 ^ k * 2 ^ e := by rw [pow_add, pow_mul]; rfl
  have left_lift : (shortcut^[3 * k]) (2 ^ (3 * k + e) * w - 5) = 2 ^ e * a - 5 := by
    rw [binary, Nat.mul_assoc, shortcut_three_cycle_lift k _ (Nat.mul_pos (Nat.two_pow_pos _) w_pos)]
    dsimp only [a]
    rw [Nat.mul_left_comm]
  have bad_start : 2 * ((2 : Nat) ^ (3 * k + e) * w) = 8 ^ k * (2 * (2 ^ e * w)) := by rw [binary]; ring
  have right_lift : (shortcut^[3 * k]) (2 * (2 ^ (3 * k + e) * w) - 5) = 2 * (2 ^ e * a) - 5 := by
    rw [bad_start, shortcut_three_cycle_lift k _ (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) w_pos))]
    have expanded : (9 : Nat) ^ k * (2 * (2 ^ e * w)) = 2 * (2 ^ e * a) := by dsimp only [a]; ring
    rw [expanded]
  have left_color := (label_iterate_of_stable label stable (3 * k) _).trans good
  have right_color := (label_iterate_of_stable label stable (3 * k) _).trans bad
  rw [left_lift] at left_color
  rw [right_lift] at right_color
  obtain ⟨first, second, third⟩ := shortcut_three_cycle_exit_phases (by omega : 5 < a) a_odd
  have values : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases values with rfl | rfl | rfl
  · have source : label (a - 5) = true := by simpa only [pow_zero, Nat.one_mul] using left_color
    have partner : label (2 * a - 5) = false := by simpa only [pow_zero, Nat.one_mul] using right_color
    have after_source := (label_iterate_of_stable label stable 1 (a - 5)).trans source
    have after_partner := (label_iterate_of_stable label stable 2 (2 * a - 5)).trans partner
    change label (shortcut (a - 5)) = true at after_source
    rw [first] at after_source
    rw [second, show (3 * a - 7) / 2 = 3 * ((a - 5) / 2) + 4 by omega] at after_partner
    refine ⟨after_source, after_partner, fun bits => ?_⟩
    have eq := orbit_labels_agree_at_meeting label stable (tripling_plus_four_meets bits)
    rw [after_source, after_partner] at eq
    contradiction
  · have source : label (2 * a - 5) = true := by simpa only [pow_one] using left_color
    have partner : label (4 * a - 5) = false := by simpa only [pow_one, ← Nat.mul_assoc] using right_color
    have after_source := (label_iterate_of_stable label stable 2 (2 * a - 5)).trans source
    have after_partner := (label_iterate_of_stable label stable 3 (4 * a - 5)).trans partner
    rw [second] at after_source
    rw [third, show (27 * a - 29) / 2 = 9 * ((3 * a - 7) / 2) + 17 by omega] at after_partner
    refine ⟨after_source, after_partner, fun bits => ?_⟩
    have eq := orbit_labels_agree_at_meeting label stable (ninth_plus_seventeen_meets bits)
    rw [after_source, after_partner] at eq
    contradiction
  · have source : label (4 * a - 5) = true := by simpa only [Nat.reducePow] using left_color
    have partner : label (8 * a - 5) = false := by simpa only [Nat.reducePow, ← Nat.mul_assoc] using right_color
    have after_source := (label_iterate_of_stable label stable 3 (4 * a - 5)).trans source
    have after_partner := (label_iterate_of_stable label stable 3 (8 * a - 5)).trans partner
    have cycle : (shortcut^[3]) (8 * a - 5) = 9 * a - 5 := shortcut_three_cycle_at_phase (Or.inl rfl) (by omega)
    rw [cycle] at after_partner
    have last := (label_iterate_of_stable label stable 1 (9 * a - 5)).trans after_partner
    change label (shortcut (9 * a - 5)) = false at last
    have even : (9 * a - 5) % 2 = 0 := by omega
    rw [shortcut, if_pos even] at last
    rw [third, show (27 * a - 29) / 2 = 3 * ((9 * a - 5) / 2) - 7 by omega] at after_source
    refine ⟨last, after_source, fun bits => ?_⟩
    have eq := orbit_labels_agree_at_meeting label stable (tripling_minus_seven_meets bits)
    rw [last, after_source] at eq
    contradiction

#print axioms one_bit_shift_failure_at_cycle_exit

end CollatzResearch
