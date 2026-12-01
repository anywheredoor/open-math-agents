import OddNineHighUpper

namespace CollatzResearch

theorem odd_nine_eight_tripling_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (108 * j + 17) = label (192 * j + 28) ∧ label (192 * j + 27) = label (486 * j + 71) := by
  exact ⟨checkedPath_sound label halve odd_step (start := (108, 17)) (finish := (192, 28))
      (word := [.inverseOdd, .inverseOdd, .double, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (192, 27)) (finish := (486, 71))
      (word := [.odd, .odd, .half, .odd, .odd]) (by decide) j⟩

theorem odd_nine_twenty_six_tripling_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (108 * j + 53) = label (384 * j + 184) ∧ label (384 * j + 183) = label (486 * j + 233) := by
  exact ⟨checkedPath_sound label halve odd_step (start := (108, 53)) (finish := (384, 184))
      (word := [.inverseOdd, .inverseOdd, .double, .double, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (384, 183)) (finish := (486, 233))
      (word := [.odd, .odd, .odd, .half, .half, .odd]) (by decide) j⟩

theorem odd_nine_seventy_seven_tripling_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (324 * j + 317) = label (768 * j + 748) ∧ label (768 * j + 747) = label (1458 * j + 1421) := by
  exact ⟨checkedPath_sound label halve odd_step (start := (324, 317)) (finish := (768, 748))
      (word := [.inverseOdd, .double, .inverseOdd, .inverseOdd, .double, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (768, 747)) (finish := (1458, 1421))
      (word := [.odd, .odd, .half, .odd, .half, .odd, .odd]) (by decide) j⟩

theorem odd_nine_five_tripling_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (324 * j + 173) = label (1152 * j + 614) ∧
      label (1152 * j + 611) = label (162 * j + 86) ∧
      label (162 * j + 86) = label (1152 * j + 610) ∧
      label (1152 * j + 609) = label (1458 * j + 773) := by
  exact ⟨checkedPath_sound label halve odd_step (start := (324, 173)) (finish := (1152, 614))
      (word := [.double, .double, .inverseOdd, .inverseOdd, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (1152, 611)) (finish := (162, 86))
      (word := [.odd, .odd, .half, .half, .half, .half]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (162, 86)) (finish := (1152, 610))
      (word := [.double, .double, .inverseOdd, .double, .inverseOdd, .double]) (by decide) j,
    checkedPath_sound label halve odd_step (start := (1152, 609)) (finish := (1458, 773))
      (word := [.odd, .half, .odd, .half, .odd, .odd]) (by decide) j⟩

#print axioms odd_nine_eight_tripling_paths
#print axioms odd_nine_twenty_six_tripling_paths
#print axioms odd_nine_seventy_seven_tripling_paths
#print axioms odd_nine_five_tripling_paths

private theorem odd_tripling_failure_from_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat} (odd : q % 2 = 1)
    (next : label (3 * q + 1) = true) (bad : label (3 * q) = false) :
    label q = true ∧ label (3 * q) = false := by
  let k := q / 2
  have form : q = 2 * k + 1 := by omega
  have upper := halve (3 * k + 2)
  rw [show 2 * (3 * k + 2) = 3 * q + 1 by omega] at upper
  have good : label q = true := by
    rw [form, odd_step]
    exact upper.symm.trans next
  exact ⟨good, bad⟩

private theorem odd_nine_eight_form {w : Nat} (even : w % 2 = 0) (residue : w % 27 = 8) :
    w = 54 * (w / 54) + 8 := by
  have low := Nat.mod_mod_of_dvd w (by decide : 27 ∣ 54)
  have parity := Nat.mod_mod_of_dvd w (by decide : 2 ∣ 54)
  have bound := Nat.mod_lt w (by decide : 0 < 54)
  omega

private theorem odd_nine_twenty_six_form {w : Nat} (even : w % 2 = 0) (residue : w % 27 = 26) :
    w = 54 * (w / 54) + 26 := by
  have low := Nat.mod_mod_of_dvd w (by decide : 27 ∣ 54)
  have parity := Nat.mod_mod_of_dvd w (by decide : 2 ∣ 54)
  have bound := Nat.mod_lt w (by decide : 0 < 54)
  omega

private theorem odd_nine_seventy_seven_form {w : Nat} (even : w % 2 = 0) (residue : w % 81 = 77) :
    w = 162 * (w / 162) + 158 := by
  have low := Nat.mod_mod_of_dvd w (by decide : 81 ∣ 162)
  have parity := Nat.mod_mod_of_dvd w (by decide : 2 ∣ 162)
  have bound := Nat.mod_lt w (by decide : 0 < 162)
  omega

private theorem odd_nine_five_form {w : Nat} (even : w % 2 = 0) (residue : w % 81 = 5) :
    w = 162 * (w / 162) + 86 := by
  have low := Nat.mod_mod_of_dvd w (by decide : 81 ∣ 162)
  have parity := Nat.mod_mod_of_dvd w (by decide : 2 ∣ 162)
  have bound := Nat.mod_lt w (by decide : 0 < 162)
  omega

private theorem odd_nine_even_five_core (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n j : Nat}
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure label x)
    (form : n = 1458 * j + 773) (good : label (324 * j + 173) = true) :
    label (162 * j + 86) = true := by
  obtain ⟨upper, core, _, _⟩ := odd_nine_five_tripling_paths label halve odd_step j
  have next : label (1152 * j + 611 + 3) = true := by
    simpa only [Nat.add_assoc] using upper.symm.trans good
  cases shade : label (1152 * j + 611) with
  | false => exact (least _ (by omega) (by omega) ⟨shade, next⟩).elim
  | true => exact core.symm.trans shade

private theorem odd_nine_eight_smaller_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n j : Nat}
    (form : n = 486 * j + 71) (good : label (108 * j + 17) = true)
    (bad : label n = false) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧ label q = true ∧ label (3 * q) = false := by
  obtain ⟨upper, lower⟩ := odd_nine_eight_tripling_paths label halve odd_step j
  rw [← form] at lower
  have odd : (64 * j + 9) % 2 = 1 := by omega
  refine ⟨64 * j + 9, by omega, odd, by omega, odd_tripling_failure_from_labels label halve odd_step odd ?_ ?_⟩
  · rw [show 3 * (64 * j + 9) + 1 = 192 * j + 28 by omega]
    exact upper.symm.trans good
  · rw [show 3 * (64 * j + 9) = 192 * j + 27 by omega]
    exact lower.trans bad

private theorem odd_nine_twenty_six_smaller_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n j : Nat}
    (form : n = 486 * j + 233) (good : label (108 * j + 53) = true)
    (bad : label n = false) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧ label q = true ∧ label (3 * q) = false := by
  obtain ⟨upper, lower⟩ := odd_nine_twenty_six_tripling_paths label halve odd_step j
  rw [← form] at lower
  have odd : (128 * j + 61) % 2 = 1 := by omega
  refine ⟨128 * j + 61, by omega, odd, by omega, odd_tripling_failure_from_labels label halve odd_step odd ?_ ?_⟩
  · rw [show 3 * (128 * j + 61) + 1 = 384 * j + 184 by omega]
    exact upper.symm.trans good
  · rw [show 3 * (128 * j + 61) = 384 * j + 183 by omega]
    exact lower.trans bad

private theorem odd_nine_seventy_seven_smaller_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n j : Nat}
    (form : n = 1458 * j + 1421) (good : label (324 * j + 317) = true)
    (bad : label n = false) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧ label q = true ∧ label (3 * q) = false := by
  obtain ⟨upper, lower⟩ := odd_nine_seventy_seven_tripling_paths label halve odd_step j
  rw [← form] at lower
  have odd : (256 * j + 249) % 2 = 1 := by omega
  refine ⟨256 * j + 249, by omega, odd, by omega, odd_tripling_failure_from_labels label halve odd_step odd ?_ ?_⟩
  · rw [show 3 * (256 * j + 249) + 1 = 768 * j + 748 by omega]
    exact upper.symm.trans good
  · rw [show 3 * (256 * j + 249) = 768 * j + 747 by omega]
    exact lower.trans bad

private theorem odd_nine_five_smaller_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n j : Nat}
    (form : n = 1458 * j + 773) (good : label (162 * j + 86) = true)
    (bad : label n = false) :
    let q := 384 * j + 203
    5 * (3 * q) < 4 * n ∧ label q = true ∧ label (3 * q) = false := by
  obtain ⟨_, _, upper, lower⟩ := odd_nine_five_tripling_paths label halve odd_step j
  rw [← form] at lower
  have odd : (384 * j + 203) % 2 = 1 := by omega
  refine ⟨by omega, odd_tripling_failure_from_labels label halve odd_step odd ?_ ?_⟩
  · rw [show 3 * (384 * j + 203) + 1 = 1152 * j + 610 by omega]
    exact upper.symm.trans good
  · rw [show 3 * (384 * j + 203) = 1152 * j + 609 by omega]
    exact lower.trans bad

theorem odd_nine_five_high_core_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n w : Nat}
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure label x)
    (factor : n + 1 = 9 * w) (even : w % 2 = 0) (residue : w % 81 = 5)
    (good : label (2 * w + 1) = true) : label w = true := by
  have fit := odd_nine_five_form even residue
  have core := odd_nine_even_five_core label halve odd_step least (j := w / 162) (by omega)
    (by rwa [show 324 * (w / 162) + 173 = 2 * w + 1 by omega])
  exact (congrArg label fit).trans core

/-- The five-modulo-eighty-one comparison retains the exact smaller cofactor. -/
theorem odd_nine_five_high_tripling_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n w : Nat}
    (bad : label n = false)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure label x)
    (factor : n + 1 = 9 * w) (even : w % 2 = 0) (residue : w % 81 = 5)
    (good_upper : label (2 * w + 1) = true) :
    ∃ q, 27 * q + 23 = 64 * w ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧
      label w = true ∧ label q = true ∧ label (3 * q) = false := by
  let j := w / 162
  have fit : w = 162 * j + 86 := odd_nine_five_form even residue
  have core := odd_nine_five_high_core_label label halve odd_step least factor even residue good_upper
  obtain ⟨bound, good, failed⟩ := odd_nine_five_smaller_tripling label halve odd_step (j := j) (by omega)
    (by rwa [← fit]) bad
  exact ⟨384 * j + 203, by omega, by omega, bound, core, good, failed⟩

/-- A good upper arm forces a smaller failed tripling in four ternary classes. -/
theorem odd_nine_high_smaller_tripling_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n w : Nat}
    (bad : label n = false)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure label x)
    (factor : n + 1 = 9 * w) (even : w % 2 = 0) (good : label (2 * w + 1) = true)
    (residue : w % 27 = 8 ∨ w % 27 = 26 ∨ w % 81 = 77 ∨ w % 81 = 5) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧ label q = true ∧ label (3 * q) = false := by
  rcases residue with eight | twenty_six | seventy_seven | five
  · have fit := odd_nine_eight_form even eight
    exact odd_nine_eight_smaller_tripling label halve odd_step (j := w / 54) (by omega)
      (by rwa [show 108 * (w / 54) + 17 = 2 * w + 1 by omega]) bad
  · have fit := odd_nine_twenty_six_form even twenty_six
    exact odd_nine_twenty_six_smaller_tripling label halve odd_step (j := w / 54) (by omega)
      (by rwa [show 108 * (w / 54) + 53 = 2 * w + 1 by omega]) bad
  · have fit := odd_nine_seventy_seven_form even seventy_seven
    exact odd_nine_seventy_seven_smaller_tripling label halve odd_step (j := w / 162) (by omega)
      (by rwa [show 324 * (w / 162) + 317 = 2 * w + 1 by omega]) bad
  · obtain ⟨q, scale, odd, bound, _, base, failed⟩ :=
      odd_nine_five_high_tripling_labels label halve odd_step bad least factor even five good
    exact ⟨q, by omega, odd, bound, base, failed⟩

#print axioms odd_nine_five_high_core_label
#print axioms odd_nine_five_high_tripling_labels
#print axioms odd_nine_high_smaller_tripling_labels

end CollatzResearch
