import NegativeShadowDescent
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem bridge_prefix_first :
    checkedComparisonWord (262144, 215487) "OOOOOOHO" = some ((2239488, 1840907), []) := by
  decide

private theorem bridge_prefix_second :
    checkedComparisonWord (2239488, 1840907) "OOHOHHOH" = some ((708588, 582475), []) := by
  decide

private theorem bridge_suffix_first :
    checkedComparisonWord (531441, 436856) "DDDDIIDDDI" = some ((20155392, 16568165), []) := by
  decide

private theorem bridge_suffix_second :
    checkedComparisonWord (20155392, 16568165) "IDIIIIIIIID" = some ((2097152, 1723902), []) := by
  decide

private theorem twice_start_from_bridge (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a : Nat} (big : label a = label (8 * a + 6)) :
    label (2 * a + 1) = label a := by
  rcases odd_run_label_split label halve odd (n := 2 * a + 1) (by omega) with down | up
  · rwa [show (2 * a + 1 - 1) / 2 = a by omega] at down
  · have upper : 2 * (2 * a + 1) + 1 = 4 * a + 3 := by omega
    have doubled : 8 * a + 6 = 2 * (4 * a + 3) := by omega
    rw [upper] at up
    rw [doubled, halve] at big
    exact up.trans big.symm

private theorem label_of_dropping_four (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (w : Nat) (drop : oddCrestDigit (4 * w + 3) = 3) :
    label (4 * w + 3) = label (3 * w + 2) := by
  obtain ⟨k, u, part, u_odd⟩ := power_two_odd_part (2 * w + 2) (by omega)
  have form : (4 * w + 3) + 1 = 2 ^ (k + 1) * u := by
    rw [pow_succ', Nat.mul_assoc, ← part]
    omega
  rw [odd_crest_digit_of_form form u_odd] at drop
  have smaller := odd_run_drop_by_crest label halve odd form drop
  rwa [show (4 * w + 3 - 1) / 2 = 2 * w + 1 by omega, odd w] at smaller

/-- A later dropping crest can connect two odd-run label pairs.
Its length does not occur in the hypotheses. -/
theorem later_crest_doubling_bridge (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (t : Nat) (drop : oddCrestDigit (708588 * t + 582475) = 3) :
    let a := 262144 * t + 215487
    label a = label (8 * a + 6) ∧ label (2 * a + 1) = label a := by
  let a := 262144 * t + 215487
  let y := 708588 * t + 582475
  have initial : label a = label y :=
    (ordinary_comparison_word_labels label halve odd bridge_prefix_first t).trans
      (ordinary_comparison_word_labels label halve odd bridge_prefix_second t)
  let w := 177147 * t + 145618
  have yl : 4 * w + 3 = y := by
    dsimp [w, y]
    ring
  have mid : 3 * w + 2 = 531441 * t + 436856 := by
    dsimp [w]
    ring
  have guarded : oddCrestDigit (4 * w + 3) = 3 := by
    rw [yl]
    exact drop
  have middle := label_of_dropping_four label halve odd w guarded
  rw [yl, mid] at middle
  have bridge := initial.trans (middle.trans
    ((ordinary_comparison_word_labels label halve odd bridge_suffix_first t).trans
      (ordinary_comparison_word_labels label halve odd bridge_suffix_second t)))
  have big : label a = label (8 * a + 6) := by
    change label a = label (2097152 * t + 1723902) at bridge
    rw [show 8 * a + 6 = 2097152 * t + 1723902 by dsimp [a]; ring]
    exact bridge
  exact ⟨big, twice_start_from_bridge label halve odd big⟩

#print axioms later_crest_doubling_bridge

/-- A uniform dropping phase on this subprogression gives the mixed
descent and the unconditional comparison at twice the start plus one. -/
theorem later_crest_bridge_477631 (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (q : Nat) :
    let a := 2097152 * q + 477631
    label a = label (8 * a + 6) ∧ label (2 * a + 1) = label a := by
  have form : 1291063 + 1 = 2 ^ (2 + 1) * 161383 := by decide
  have base : oddCrestDigit 1291063 = 3 := by
    rw [odd_crest_digit_of_form form (by decide)]
    decide
  have lifted := odd_crest_digit_lift form (by decide) (177147 * q)
  rw [base] at lifted
  change oddCrestDigit (1291063 + 32 * (177147 * q)) = 3 at lifted
  have drop : oddCrestDigit (708588 * (8 * q + 1) + 582475) = 3 := by
    rw [show 708588 * (8 * q + 1) + 582475 = 1291063 + 32 * (177147 * q) by ring]
    exact lifted
  have bridge := later_crest_doubling_bridge label halve odd (8 * q + 1) drop
  change label (262144 * (8 * q + 1) + 215487) =
      label (8 * (262144 * (8 * q + 1) + 215487) + 6) ∧
    label (2 * (262144 * (8 * q + 1) + 215487) + 1) =
      label (262144 * (8 * q + 1) + 215487) at bridge
  rwa [show 262144 * (8 * q + 1) + 215487 = 2097152 * q + 477631 by ring] at bridge

#print axioms later_crest_bridge_477631

theorem six_odd_from_mixed_bridge (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n : Nat}
    (binary : n % 2097152 = 477631) (ternary : n % 729 = 637) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n := by
  have source : n = 2097152 * (n / 2097152) + 477631 := by
    have h := Nat.mod_add_div n 2097152
    rw [binary, Nat.add_comm] at h
    exact h.symm
  have bridge := (later_crest_bridge_477631 label halve odd (n / 2097152)).1
  rw [← source] at bridge
  let q := n / 729
  let m := 512 * q + 447
  have form : n = 729 * q + 637 := by
    have h := Nat.mod_add_div n 729
    rw [ternary, Nat.add_comm] at h
    exact h.symm
  have lifts : m = 2 ^ 6 * (8 * q + 7) - 1 := by
    change 512 * q + 447 = 64 * (8 * q + 7) - 1
    rw [Nat.mul_add, Nat.add_sub_assoc (by decide : 1 ≤ 64 * 7), ← Nat.mul_assoc]
  have hit : (shortcut^[6]) m = 8 * n + 6 := by
    rw [lifts, all_odd_stretch (Nat.zero_lt_succ (8 * q + 6)), form]
    change 729 * (8 * q + 7) - 1 = 8 * (729 * q + 637) + 6
    rw [Nat.mul_add 729, Nat.add_sub_assoc (by decide : 1 ≤ 729 * 7)]
    ring
  have tagged := shortcut_iterate_label label halve odd 6 m
  rw [hit] at tagged
  have bounds (t : Nat) : 0 < 512 * t + 447 ∧ 512 * t + 447 < 729 * t + 637 := by omega
  have below : m < n := by rw [form]; exact (bounds q).2
  exact ⟨m, (bounds q).1, below, tagged.symm.trans bridge.symm⟩

#print axioms six_odd_from_mixed_bridge

/-- The adapted crest test for the branch represented at one quarter
of its original height. -/
def quarterBridgeSource (n : Nat) : Bool :=
  (n % 1048576 == 861951) && (oddCrestDigit (708588 * (n / 1048576) + 582475) == 3)

theorem quarter_bridge_source_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (covered : quarterBridgeSource n = true) :
    ∃ a, 0 < a ∧ n = 4 * a + 3 ∧ label a = label n := by
  obtain ⟨binary, drop⟩ := Bool.and_eq_true_iff.mp covered
  let t := n / 1048576
  let a := 262144 * t + 215487
  have form : n = 1048576 * t + 861951 := by
    have h := Nat.mod_add_div n 1048576
    rw [beq_iff_eq.mp binary, Nat.add_comm] at h
    exact h.symm
  have normal : 4 * a + 3 = 1048576 * t + 861951 := by
    dsimp [a]
    ring
  have eq : n = 4 * a + 3 := form.trans normal.symm
  have same := (later_crest_doubling_bridge label halve odd t (beq_iff_eq.mp drop)).1
  change label a = label (8 * a + 6) at same
  have doubled : 8 * a + 6 = 2 * n := by rw [eq]; ring
  rw [doubled, halve] at same
  exact ⟨a, Nat.add_pos_right _ (by decide), eq, same⟩

#print axioms quarter_bridge_source_sound

end CollatzResearch
