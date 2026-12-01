import ScaledShortcut
import PowerOffsetDyadic

namespace CollatzResearch

private theorem smaller_offset_avoids_signed_cycle {r c : Nat}
    (offset : c = 1 ∨ (0 < r ∧ c = 2)) (j : Nat) :
    missesTenCycle (3 ^ r) ((scaledShortcut (3 ^ r))^[j] ((c : Int) * 3 ^ r - 7)) := by
  have q_pos : (0 : Int) < 3 ^ r := Int.pow_pos (by decide)
  have c_pos : (0 : Int) < c := by rcases offset with h | ⟨_, h⟩ <;> rw [h] <;> decide
  rcases Nat.lt_or_ge r 2 with small | large
  · have values : r = 0 ∨ r = 1 := by omega
    rcases values with zero | one
    · have first : c = 1 := by rcases offset with h | ⟨h, _⟩ <;> omega
      subst r
      subst c
      change missesTenCycle 1 ((scaledShortcut 1)^[j] (-6))
      cases j with
      | zero => decide
      | succ j =>
        rw [Function.iterate_succ_apply, show scaledShortcut 1 (-6) = -3 by decide]
        cases j with
        | zero => decide
        | succ j =>
          rw [Function.iterate_succ_apply, show scaledShortcut 1 (-3) = -4 by decide]
          exact small_region_misses (by decide) (by decide : inSmallRegion 1 (-4)) j
    · subst r
      rcases offset with first | ⟨_, second⟩
      · subst c
        change missesTenCycle 3 ((scaledShortcut 3)^[j] (-4))
        cases j with
        | zero => decide
        | succ j =>
          rw [Function.iterate_succ_apply, show scaledShortcut 3 (-4) = -2 by decide]
          exact small_region_misses (by decide) (by decide : inSmallRegion 3 (-2)) j
      · subst c
        exact small_region_misses (by decide) (by decide : inSmallRegion 3 (-1)) j
  · have q_nat : 9 ≤ (3 : Nat) ^ r := Nat.pow_le_pow_right (by decide : (0 : Nat) < 3) large
    have q_large : (9 : Int) ≤ 3 ^ r := by exact_mod_cast q_nat
    have grown := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ c by omega) q_pos.le
    exact small_region_misses q_pos (Or.inl (by omega)) j

private theorem signed_cycle_precision {H D r j : Nat} (rank : r ≤ D) (clock : j ≤ H + 2) :
    let B := 10 * (3 : Int) ^ r
    B + (2 : Int) ^ j * B < (2 : Int) ^ (H + 2 * D + 8) := by
  let B := 10 * (3 : Nat) ^ r
  have cap : B ≤ 2 ^ (2 * D + 4) := by
    dsimp only [B]
    rw [pow_add, pow_mul]
    have bound : (3 : Nat) ^ r ≤ 4 ^ D :=
      (Nat.pow_le_pow_left (by decide : (3 : Nat) ≤ 4) r).trans
        (Nat.pow_le_pow_right (by decide) rank)
    calc
      _ ≤ 16 * 4 ^ D := Nat.mul_le_mul (by decide) bound
      _ = _ := Nat.mul_comm _ _
  have j_bound : (2 : Nat) ^ j ≤ 2 ^ (H + 2) := Nat.pow_le_pow_right (by decide) clock
  have j_pos : 1 ≤ (2 : Nat) ^ (H + 2) := Nat.two_pow_pos _
  have small : B + (2 : Nat) ^ j * B < 2 ^ (H + 2 * D + 8) := calc
    _ ≤ 2 ^ (H + 2) * B + 2 ^ (H + 2) * B := Nat.add_le_add
      (by simpa only [one_mul] using Nat.mul_le_mul_right B j_pos)
      (Nat.mul_le_mul_right B j_bound)
    _ = 2 ^ (H + 3) * B := by rw [show H + 3 = H + 2 + 1 by omega, pow_succ]; ring
    _ ≤ 2 ^ (H + 3) * 2 ^ (2 * D + 4) := Nat.mul_le_mul_left _ cap
    _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  simpa only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using Int.ofNat_lt.mpr small

/-- A lift of the signed three-cycle cannot meet any of the indicated lower
power offsets within the two given clocks. -/
theorem power_plus_two_bounded_separation {H D m r c i j : Nat}
    (rank : r ≤ D) (before : r ≤ m) (offset : c = 1 ∨ (0 < r ∧ c = 2))
    (close : (2 : Nat) ^ (2 * H + 2 * D + 10) ∣ 3 ^ m + 7)
    (hi : i ≤ H) (hj : j ≤ H) :
    (shortcut^[i]) (3 ^ m + 2) ≠ (shortcut^[j]) (3 ^ (m - r) + c) := by
  let l := H + 2 * D + 8
  let q := (3 : Int) ^ r
  let x := (shortcut^[2]) (3 ^ m + 2)
  let y := (3 : Nat) ^ (m - r) + c
  let a := (c : Int) * q - 7
  let B := 10 * q
  have q_pos : 0 < q := Int.pow_pos (by decide)
  have q_odd : q % 2 = 1 := Int.odd_iff.mp ((show Odd (3 : Int) by decide).pow)
  have source : (2 : Int) ^ (H + l + 2) ∣ ((3 : Int) ^ m + 7) := by
    have exponent : H + l + 2 = 2 * H + 2 * D + 10 := by dsimp [l]; omega
    rw [exponent]
    exact_mod_cast close
  have after_two := scaled_shadow (q := 1) (i := 2) (l := H + l) (a := ((3 : Nat) ^ m + 2 : Nat))
    (b := -5) (by decide) (by
      push_cast
      rw [show 2 + (H + l) = H + l + 2 by omega, show (3 : Int) ^ m + 2 - (-5) = 3 ^ m + 7 by ring]
      exact source)
  have left : (2 : Int) ^ (i + l) ∣ (x : Int) + 10 := by
    have lift : (scaledShortcut 1)^[2] (↑((3 : Nat) ^ m + 2) : Int) = (x : Int) := by
      simpa only [one_mul] using iterate_scaled_nat (q := 1) (by decide) 2 (3 ^ m + 2)
    have translated : (2 : Int) ^ (H + l) ∣ (x : Int) + 10 := by
      simpa only [lift, show (scaledShortcut 1)^[2] (-5) = -10 by decide, sub_neg_eq_add] using after_two
    exact (pow_dvd_pow 2 (Nat.add_le_add_right hi l)).trans translated
  have right : (2 : Int) ^ ((j + 2) + l) ∣ q * (y : Int) - a := by
    have product : q * (3 : Int) ^ (m - r) = (3 : Int) ^ m := by
      dsimp only [q]
      rw [← pow_add, Nat.add_sub_of_le before]
    have identity : q * (y : Int) - a = (3 : Int) ^ m + 7 := by
      dsimp only [y, a]
      push_cast
      rw [mul_add, product]
      ring
    rw [identity]
    exact (pow_dvd_pow 2 (by omega : j + 2 + l ≤ H + l + 2)).trans source
  have c_range : (1 : Int) ≤ c ∧ (c : Int) ≤ 2 := by rcases offset with h | ⟨_, h⟩ <;> rw [h] <;> decide
  have nonnegative := Int.mul_nonneg (by omega : (0 : Int) ≤ c) q_pos.le
  have bounded := Int.mul_le_mul_of_nonneg_right c_range.2 q_pos.le
  have avoids := smaller_offset_avoids_signed_cycle offset (j + 2)
  have separate := scaled_crest_separation (i := i) (j := j + 2) (B := B) q_pos q_odd (le_refl _)
    (by dsimp [a, B]; omega) (by dsimp [a, B]; omega) left right
    (signed_cycle_precision rank (by omega : j + 2 ≤ H + 2)) avoids
  intro meet
  apply separate
  dsimp only [x, y]
  rw [← Function.iterate_add_apply, Nat.add_comm i 2, Function.iterate_add_apply,
    Nat.add_comm j 2, Function.iterate_add_apply, meet]

private theorem shortcut_clock_size (n k : Nat) :
    n ≤ 2 ^ k * ((shortcut^[k]) n) ∧ 2 ^ k * ((shortcut^[k]) n + 1) ≤ 3 ^ k * (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (shortcut^[k]) n
    have lower : v ≤ 2 * shortcut v := by unfold shortcut; split <;> omega
    have upper : 2 * (shortcut v + 1) ≤ 3 * (v + 1) := by unfold shortcut; split <;> omega
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    change n ≤ 2 ^ k * 2 * shortcut v ∧ 2 ^ k * 2 * (shortcut v + 1) ≤ 3 ^ k * 3 * (n + 1)
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_assoc]
      exact ih.1.trans (Nat.mul_le_mul_left _ lower)
    · calc
        _ = 2 ^ k * (2 * (shortcut v + 1)) := by ring
        _ ≤ 2 ^ k * (3 * (v + 1)) := Nat.mul_le_mul_left _ upper
        _ = 3 * (2 ^ k * (v + 1)) := by ring
        _ ≤ 3 * (3 ^ k * (n + 1)) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by ring

private theorem exponent_drop_for_short_meeting {H m r c i j : Nat}
    (before : r ≤ m) (c_cap : c ≤ 2) (hi : i ≤ H) (hj : j ≤ H)
    (meet : (shortcut^[i]) (3 ^ m + 2) = (shortcut^[j]) (3 ^ (m - r) + c)) : r ≤ H + 1 := by
  let y := (3 : Nat) ^ (m - r) + c
  let z := (shortcut^[j]) y
  let q := (3 : Nat) ^ (m - r)
  have source : (3 : Nat) ^ m ≤ 2 ^ i * z := by
    have at_i := (shortcut_clock_size ((3 : Nat) ^ m + 2) i).1
    rw [meet] at at_i
    exact (Nat.le_add_right _ _).trans at_i
  have target : (2 : Nat) ^ j * z ≤ 3 ^ j * (y + 1) :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (shortcut_clock_size y j).2
  have q_pos : 0 < q := Nat.pow_pos (by decide)
  have y_cap : y + 1 ≤ 4 * q := by change q + c + 1 ≤ 4 * q; omega
  have whole : q * 3 ^ r ≤ q * (4 * 3 ^ H) := calc
    _ = 3 ^ m := by dsimp only [q]; rw [← pow_add, Nat.sub_add_cancel before]
    _ ≤ 2 ^ i * z := source
    _ ≤ 2 ^ H * z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
    _ = 2 ^ (H - j) * (2 ^ j * z) := by rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ ≤ 2 ^ (H - j) * (3 ^ j * (y + 1)) := Nat.mul_le_mul_left _ target
    _ ≤ 3 ^ (H - j) * (3 ^ j * (y + 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ H * (y + 1) := by rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ ≤ 3 ^ H * (4 * q) := Nat.mul_le_mul_left _ y_cap
    _ = _ := by ring
  have cap : (3 : Nat) ^ r ≤ 4 * 3 ^ H := Nat.le_of_mul_le_mul_left whole q_pos
  by_contra! large
  have too_big : (3 : Nat) ^ (H + 2) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have nine : (3 : Nat) ^ 2 = 9 := by decide
  rw [pow_add, nine] at too_big
  have positive : 0 < (3 : Nat) ^ H := Nat.pow_pos (by decide)
  omega

/-- A bound on the clocks alone suffices. A greater exponent decrement would
already make equality impossible by the real size of the two orbit values. -/
theorem power_plus_two_separates_at_fixed_depth {H m r c i j : Nat}
    (before : r ≤ m) (offset : c = 1 ∨ (0 < r ∧ c = 2))
    (close : (2 : Nat) ^ (4 * H + 12) ∣ 3 ^ m + 7) (hi : i ≤ H) (hj : j ≤ H) :
    (shortcut^[i]) (3 ^ m + 2) ≠ (shortcut^[j]) (3 ^ (m - r) + c) := by
  intro meet
  have c_cap : c ≤ 2 := by rcases offset with h | ⟨_, h⟩ <;> omega
  have rank := exponent_drop_for_short_meeting before c_cap hi hj meet
  have exponent : 2 * H + 2 * (H + 1) + 10 = 4 * H + 12 := by omega
  exact power_plus_two_bounded_separation rank before offset (by rwa [exponent]) hi hj meet

/-- No fixed clock bound covers the offset-two family by meetings with
offset one at a no larger exponent or offset two at a smaller exponent. -/
theorem arbitrarily_large_power_plus_two_avoid_bounded_comparisons (H lower : Nat) :
    ∃ m ≥ lower, m % 4 = 2 ∧
      ∀ r ≤ m, ∀ c, (c = 1 ∨ (0 < r ∧ c = 2)) → ∀ i ≤ H, ∀ j ≤ H,
        (shortcut^[i]) (3 ^ m + 2) ≠ (shortcut^[j]) (3 ^ (m - r) + c) := by
  obtain ⟨m, above, residue, close⟩ := exists_power_three_near_signed_seven (4 * H + 12) lower
  exact ⟨m, above, residue, fun _ before _ offset _ hi _ hj =>
    power_plus_two_separates_at_fixed_depth before offset close hi hj⟩

#print axioms power_plus_two_bounded_separation
#print axioms power_plus_two_separates_at_fixed_depth
#print axioms arbitrarily_large_power_plus_two_avoid_bounded_comparisons

end CollatzResearch
