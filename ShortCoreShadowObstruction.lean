import MinusOneLiftClockDescent
import ScaledShortcut

namespace CollatzResearch

private theorem short_shadow_nonnegative {a : Int} (positive : 0 ≤ a) (i : Nat) :
    0 ≤ (scaledShortcut 81)^[i] a := by
  induction i with
  | zero => exact positive
  | succ i ih =>
    rw [Function.iterate_succ_apply', scaledShortcut]
    split <;> omega

private theorem short_shadow_left (i : Nat) : -71 ≤ (scaledShortcut 81)^[i] (-71) := by
  by_cases late : 4 ≤ i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
    rw [Function.iterate_add_apply, show (scaledShortcut 81)^[4] (-71) = 27 by decide]
    exact (by decide : (-71 : Int) ≤ 0).trans (short_shadow_nonnegative (by decide) j)
  · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> decide

private theorem short_shadow_right (i : Nat) : (scaledShortcut 81)^[i] (-213) ≤ -81 := by
  by_cases late : 7 ≤ i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 7 := ⟨i - 7, by omega⟩
    clear late
    rw [Function.iterate_add_apply, show (scaledShortcut 81)^[7] (-213) = -81 by decide]
    have fixed : (scaledShortcut 81)^[j] (-81) = -81 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; decide
    rw [fixed]
  · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- On the signed center `-71/81`, the two orbits stay apart at all
clocks accessible at the available binary precision. -/
theorem short_core_shadow_separates {q H i j : Nat} (left_clock : i ≤ H) (right_clock : j ≤ H)
    (close : (2 : Int) ^ (2 * H + 10) ∣ 81 * (q : Int) + 71) :
    (shortcut^[i]) q ≠ (shortcut^[j]) (3 * q) := by
  let l := H + 10
  let a := (scaledShortcut 81)^[i] (-71)
  let b := (scaledShortcut 81)^[j] (-213)
  have left_factor : (2 : Int) ^ (i + l) ∣ 81 * (q : Int) - (-71) :=
    (pow_dvd_pow 2 (by dsimp [l]; omega)).trans close
  have right_factor : (2 : Int) ^ (j + l) ∣ 81 * ((3 * q : Nat) : Int) - (-213) := by
    have scale : 81 * ((3 * q : Nat) : Int) - (-213) = 3 * (81 * (q : Int) + 71) := by push_cast; ring
    rw [scale]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 (by dsimp [l]; omega)).trans close) _
  have left := scaled_shadow (q := 81) (by decide) left_factor
  have right := scaled_shadow (q := 81) (by decide) right_factor
  rw [iterate_scaled_nat (by decide : (81 : Int) % 2 = 1)] at left right
  change (2 : Int) ^ l ∣ 81 * ((shortcut^[i]) q : Int) - a at left
  change (2 : Int) ^ l ∣ 81 * ((shortcut^[j]) (3 * q) : Int) - b at right
  have positive : 0 < a - b := by
    have lower := short_shadow_left i
    have upper := short_shadow_right j
    change -71 ≤ a at lower
    change b ≤ -81 at upper
    omega
  have a_upper : a ≤ (2 : Int) ^ H * 81 :=
    (scaled_iterate_bounds (q := 81) (a := -71) (B := 81) (by decide) (by decide) (by decide) (by decide) i).2.trans
      (Int.mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1 : Int) ≤ 2) left_clock) (by decide))
  have b_lower : -((2 : Int) ^ H * 213) ≤ b :=
    (neg_le_neg (Int.mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1 : Int) ≤ 2) right_clock) (by decide))).trans
      (scaled_iterate_bounds (q := 81) (a := -213) (B := 213) (by decide) (by decide) (by decide) (by decide) j).1
  have small : a - b < (2 : Int) ^ l := calc
    _ ≤ (2 : Int) ^ H * 294 := by omega
    _ < (2 : Int) ^ H * 1024 := Int.mul_lt_mul_of_pos_left (by decide) (Int.pow_pos (by decide))
    _ = _ := by dsimp only [l]; rw [pow_add]; rfl
  intro meet
  rw [meet] at left
  have same := Int.dvd_sub right left
  have gap : (2 : Int) ^ l ∣ a - b := by
    convert same using 1
    ring
  exact (Int.ne_of_gt positive) (Int.eq_zero_of_dvd_of_nonneg_of_lt positive.le small gap)

private theorem short_core_shadow_parameter (K : Nat) (precision : 3 ≤ K) :
    ∃ k, 2187 * k + 148 ≡ 0 [MOD 2 ^ K] := by
  obtain ⟨u, _, inverse⟩ := three_pow_has_odd_inverse_at_dyadic_precision (a := 7) precision
  let P := (2 : Nat) ^ K
  let r := (P - 1) * 148
  change 2187 * u ≡ 1 [MOD P] at inverse
  have transported := (inverse.mul_right r).add_right 148
  rw [Nat.mul_assoc, Nat.one_mul] at transported
  have wrap : r + 148 = P * 148 := calc
    _ = (P - 1) * 148 + 1 * 148 := rfl
    _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.two_pow_pos K)]
  rw [wrap] at transported
  exact ⟨u * r, transported.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))⟩

/-- Every bounded ordinary forward search misses some actual exponents in
the short-clock arithmetic family. -/
theorem power_one_short_lift_has_delayed_comparisons {v L : Nat} (first : 4 ≤ v) (clock : 3 ≤ L)
    (b H bound : Nat) :
    ∃ m w u, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ (3 : Nat) ^ b * w = 2 ^ L * u + 1 ∧
      (9 * u) % 16384 = 9945 ∧
      ∀ i j, i ≤ H → j ≤ H →
        (shortcut^[i]) (3456 * (u / 16384) + 233) ≠ (shortcut^[j]) (3 * (3456 * (u / 16384) + 233)) := by
  let K := 2 * H + 3
  obtain ⟨r, zero⟩ := short_core_shadow_parameter K (by dsimp [K]; omega)
  obtain ⟨m, w, u, size, period, odd, factor, binary, bits, residue⟩ :=
    power_one_short_lift_refinement_realized (K := K) first clock b r bound
  refine ⟨m, w, u, size, period, odd, factor, binary, bits, ?_⟩
  intro i j left right
  have small := Nat.modEq_zero_iff_dvd.mp (((residue.mul_left 2187).add_right 148).trans zero)
  have large : (2 : Nat) ^ (2 * H + 10) ∣ 81 * (3456 * (u / 16384) + 233) + 71 := by
    rw [show (2 : Nat) ^ (2 * H + 10) = 128 * 2 ^ K by
        dsimp only [K]
        rw [show 2 * H + 10 = 7 + (2 * H + 3) by omega, pow_add]
        rfl,
      show 81 * (3456 * (u / 16384) + 233) + 71 = 128 * (2187 * (u / 16384) + 148) by ring]
    exact Nat.mul_dvd_mul_left 128 small
  exact short_core_shadow_separates left right (by exact_mod_cast large)

#print axioms short_core_shadow_separates
#print axioms power_one_short_lift_has_delayed_comparisons

end CollatzResearch
