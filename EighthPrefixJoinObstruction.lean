import EighthPrefixGeneralPeriod

namespace CollatzResearch

private theorem power_three_exponent_eq {a b i j : Nat}
    (slopes : 3 ^ a * 2 ^ i = 3 ^ b * 2 ^ j) : a = b := by
  have left_dvd : (3 : Nat) ^ a ∣ 3 ^ b := by
    apply (((show Nat.Coprime 3 2 by decide).pow_left a).pow_right j).dvd_of_dvd_mul_left
    rw [Nat.mul_comm, ← slopes]
    exact dvd_mul_right _ _
  have right_dvd : (3 : Nat) ^ b ∣ 3 ^ a := by
    apply (((show Nat.Coprime 3 2 by decide).pow_left b).pow_right i).dvd_of_dvd_mul_left
    rw [Nat.mul_comm, slopes]
    exact dvd_mul_right _ _
  have exponent_order {s t : Nat} (h : (3 : Nat) ^ s ∣ 3 ^ t) : s ≤ t := by
    have power := Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < (3 : Nat))) h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : Nat))).mp power
  exact Nat.le_antisymm (exponent_order left_dvd) (exponent_order right_dvd)

/-- A uniform forward join between the affine terminal value and a smaller
comparison has to pay both the binary depth and the ternary slope gap. -/
theorem affine_forward_join_requires_binary_and_ternary_balance {a b i j common gap depth : Nat}
    (same : ∀ t, (shortcut^[i]) (a + (2 ^ depth * 3 ^ (common + gap)) * t) =
      (shortcut^[j]) (b + (3 ^ common) * t)) :
    i = depth + j ∧ oddSteps i a + gap = oddSteps j b := by
  have first : (shortcut^[i]) a = (shortcut^[j]) b := by simpa only [Nat.mul_zero, Nat.add_zero] using same 0
  have second := same (2 ^ (i + j))
  have source : (2 ^ depth * 3 ^ (common + gap)) * 2 ^ (i + j) =
      2 ^ i * (2 ^ j * (2 ^ depth * 3 ^ (common + gap))) := by
    rw [pow_add (2 : Nat) i j]
    ac_rfl
  have target : 3 ^ common * 2 ^ (i + j) = 2 ^ j * (2 ^ i * 3 ^ common) := by
    rw [pow_add (2 : Nat) i j]
    ac_rfl
  rw [source, target, (shortcut_translate_odd_count i a _).2,
    (shortcut_translate_odd_count j b _).2, first] at second
  have slope := Nat.add_left_cancel second
  let l := oddSteps i a
  let r := oddSteps j b
  change 3 ^ l * (2 ^ j * (2 ^ depth * 3 ^ (common + gap))) =
    3 ^ r * (2 ^ i * 3 ^ common) at slope
  have normalized : (3 : Nat) ^ (l + gap) * 2 ^ (depth + j) = 3 ^ r * 2 ^ i := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < (3 : Nat)) (n := common))
    rw [pow_add (3 : Nat) l gap, pow_add (2 : Nat) depth j]
    rw [pow_add (3 : Nat) common gap] at slope
    change 3 ^ l * (2 ^ j * (2 ^ depth * (3 ^ common * 3 ^ gap))) =
      3 ^ r * (2 ^ i * 3 ^ common) at slope
    calc
      _ = 3 ^ l * (2 ^ j * (2 ^ depth * (3 ^ common * 3 ^ gap))) := by ring
      _ = 3 ^ r * (2 ^ i * 3 ^ common) := slope
      _ = _ := by ring
  have odds : l + gap = r := power_three_exponent_eq normalized
  rw [odds] at normalized
  have binary := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < (3 : Nat))) normalized
  exact ⟨(Nat.pow_right_injective (by decide : 1 < (2 : Nat)) binary).symm, odds⟩

theorem multiple_period_uniform_forward_join_has_minimum_clock {periods u r i j : Nat}
    (multiple : 2 ≤ periods) (relation : 3 ^ (7 * periods + 2) * u = 16384 * r + 1)
    (same : ∀ t, (shortcut^[i]) (24576 * r - 17 + (24576 * 3 ^ (7 * periods + 2)) * t) =
      (shortcut^[j])
        ((shortcut^[11 * periods + 3]) (2 ^ (11 * (periods - 1)) * (u + 16384 * t) + 6))) :
    i = 13 + j ∧ 3 * periods ≤ 2 * j + 10 := by
  let b := (shortcut^[11 * periods + 3]) (2 ^ (11 * (periods - 1)) * u + 6)
  obtain ⟨d, d_le, d_floor, _, _, translations⟩ :=
    aligned_eighth_prefix_multiple_period_forward multiple relation
  let common := 7 * periods + 2 - d
  have slope : 24576 * (3 : Nat) ^ (7 * periods + 2) = 8192 * 3 ^ (common + (d + 1)) := by
    rw [show common + (d + 1) = 7 * periods + 2 + 1 by dsimp [common]; omega, pow_succ]
    ring
  have uniform : ∀ t, (shortcut^[i]) (24576 * r - 17 + (8192 * 3 ^ (common + (d + 1))) * t) =
      (shortcut^[j]) (b + 3 ^ common * t) := by
    intro t
    rw [← slope, ← translations]
    exact same t
  obtain ⟨clock, odds⟩ := affine_forward_join_requires_binary_and_ternary_balance (depth := 13) uniform
  have pays : d + 1 ≤ oddSteps j b := by
    rw [← odds]
    exact Nat.le_add_left _ _
  have bound := pays.trans (odd_steps_le_shortcuts j b)
  exact ⟨clock, by omega⟩

/-- A whole reset progression cannot be joined within a comparison clock
bounded independently of the number of eleven-step periods. -/
theorem multiple_period_reset_uniform_forward_join_has_minimum_clock {periods u r i j : Nat}
    (multiple : 2 ≤ periods) (relation : 3 ^ (7 * periods + 2) * u = 32 * r + 1)
    (same : ∀ t, (shortcut^[i]) (48 * r - 17 + (48 * 3 ^ (7 * periods + 2)) * t) =
      (shortcut^[j])
        ((shortcut^[11 * (periods - 1) + 5]) (2 ^ (11 * (periods - 1)) * (u + 32 * t) + 6))) :
    i = 4 + j ∧ 3 * periods + 8 ≤ 2 * j := by
  let b := (shortcut^[11 * (periods - 1) + 5]) (2 ^ (11 * (periods - 1)) * u + 6)
  obtain ⟨d, d_le, d_floor, _, _, translations⟩ :=
    reset_eighth_prefix_multiple_period_forward multiple relation
  let common := 7 * periods + 2 - d
  have slope : 48 * (3 : Nat) ^ (7 * periods + 2) = 16 * 3 ^ (common + (d + 1)) := by
    rw [show common + (d + 1) = 7 * periods + 2 + 1 by dsimp [common]; omega, pow_succ]
    ring
  have uniform : ∀ t, (shortcut^[i]) (48 * r - 17 + (16 * 3 ^ (common + (d + 1))) * t) =
      (shortcut^[j]) (b + 3 ^ common * t) := by
    intro t
    rw [← slope, ← translations]
    exact same t
  obtain ⟨clock, odds⟩ := affine_forward_join_requires_binary_and_ternary_balance (depth := 4) uniform
  have pays : d + 1 ≤ oddSteps j b := by
    rw [← odds]
    exact Nat.le_add_left _ _
  have bound := pays.trans (odd_steps_le_shortcuts j b)
  exact ⟨clock, by omega⟩

#print axioms multiple_period_uniform_forward_join_has_minimum_clock
#print axioms multiple_period_reset_uniform_forward_join_has_minimum_clock

end CollatzResearch
