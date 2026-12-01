import AlternatingRiseWindows

namespace CollatzResearch

theorem alternating_rise_step_iff_exponents {x y periods : Nat} :
    AlternatingRiseStep x periods y ↔
      0 < periods ∧ 16 ∣ y + 17 ∧ ∃ u, u % 2 = 1 ∧
        x + 17 = 2 ^ (11 * periods + 2) * u ∧ 2 * (y + 17) + 3 = 3 ^ (7 * periods + 2) * u := by
  constructor
  · intro step
    have exponents := alternating_rise_step_exact_exponents step
    obtain ⟨_, positive, _, _, _, _, reset⟩ := step
    exact ⟨positive, reset, exponents⟩
  · rintro ⟨positive, reset, u, odd, source, finish⟩
    let k := (2187 : Nat) ^ periods * u
    have binary : (2 : Nat) ^ (11 * periods + 2) = 2048 ^ periods * 4 := by
      rw [pow_add, pow_mul]
      rfl
    have ternary : (3 : Nat) ^ (7 * periods + 2) = 9 * 2187 ^ periods := by
      rw [pow_add, pow_mul, Nat.mul_comm]
      rfl
    have interior : 2 * (y + 17) + 3 = 9 * k := by
      rw [finish, ternary, Nat.mul_assoc]
    have large : 17 ≤ 4 * k := by omega
    have quarter : k % 4 = 3 := by omega
    have middle_form : (2187 : Nat) ^ periods * (4 * u) - 17 = 4 * k - 17 := by
      rw [Nat.mul_left_comm (2187 ^ periods) 4 u]
    refine ⟨4 * u, positive, by omega, ?_, ?_, ?_, reset⟩
    · rw [source, binary, Nat.mul_assoc]
    · rw [middle_form]
      omega
    · have exact_multiple : 9 * (4 * k - 17) + 5 = 8 * y := by omega
      rw [middle_form, elevenRise, exact_multiple, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

private theorem alternating_rise_step_translate {x periods y shift : Nat}
    (step : AlternatingRiseStep x periods y) (aligned : 16 ∣ shift) :
    AlternatingRiseStep (x + 2 ^ (11 * periods + 3) * shift) periods
      (y + 3 ^ (7 * periods + 2) * shift) := by
  obtain ⟨positive, reset, u, odd, source, finish⟩ := alternating_rise_step_iff_exponents.mp step
  have aligned_exit : 16 ∣ (y + 3 ^ (7 * periods + 2) * shift) + 17 := by
    rw [show y + 3 ^ (7 * periods + 2) * shift + 17 = (y + 17) + 3 ^ (7 * periods + 2) * shift by ac_rfl]
    exact Nat.dvd_add reset (Nat.dvd_mul_left_of_dvd aligned _)
  apply alternating_rise_step_iff_exponents.mpr
  refine ⟨positive, aligned_exit, u + 2 * shift, by omega, ?_, ?_⟩
  · rw [show x + 2 ^ (11 * periods + 3) * shift + 17 = (x + 17) + 2 ^ (11 * periods + 3) * shift by ac_rfl,
      source, pow_succ (2 : Nat) (11 * periods + 2)]
    ring
  · calc
      _ = (2 * (y + 17) + 3) + 2 * (3 ^ (7 * periods + 2) * shift) := by ring
      _ = _ := by rw [finish]; ring

theorem alternating_rise_schedule_translate {x y shift : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) (aligned : 16 ∣ shift) :
    AlternatingRisePath (x + 2 ^ (11 * schedule.sum + 3 * schedule.length) * shift) schedule
      (y + 3 ^ (7 * schedule.sum + 2 * schedule.length) * shift) := by
  induction path generalizing shift with
  | nil x => simpa using AlternatingRisePath.nil (x + shift)
  | @cons x middle y periods schedule step path ih =>
    let d := (2 : Nat) ^ (11 * schedule.sum + 3 * schedule.length)
    let a := (3 : Nat) ^ (7 * periods + 2)
    have first := alternating_rise_step_translate (shift := d * shift) step (Nat.dvd_mul_left_of_dvd aligned _)
    have rest := ih (shift := a * shift) (Nat.dvd_mul_left_of_dvd aligned _)
    have common : middle + a * (d * shift) = middle + d * (a * shift) := by ac_rfl
    change AlternatingRisePath (middle + d * (a * shift)) schedule
      (y + 3 ^ (7 * schedule.sum + 2 * schedule.length) * (a * shift)) at rest
    rw [← common] at rest
    have binary_exp : 11 * (periods :: schedule).sum + 3 * (periods :: schedule).length =
        (11 * periods + 3) + (11 * schedule.sum + 3 * schedule.length) := by simp [Nat.mul_add]; omega
    have ternary_exp : 7 * (periods :: schedule).sum + 2 * (periods :: schedule).length =
        (7 * schedule.sum + 2 * schedule.length) + (7 * periods + 2) := by simp [Nat.mul_add]; omega
    rw [binary_exp, ternary_exp,
      pow_add (2 : Nat) (11 * periods + 3) (11 * schedule.sum + 3 * schedule.length),
      pow_add (3 : Nat) (7 * schedule.sum + 2 * schedule.length) (7 * periods + 2),
      Nat.mul_assoc, Nat.mul_assoc]
    exact .cons first rest

theorem alternating_rise_path_exit_reset {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) (nonempty : schedule ≠ []) : 16 ∣ y + 17 := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @cons x middle y periods rest step tail ih =>
    by_cases empty : rest = []
    · subst rest
      cases tail
      exact (alternating_rise_step_iff_exponents.mp step).2.1
    · exact ih empty

theorem alternating_rise_same_schedule_entry_dvd_gap_with_reset {schedule : List Nat} {x₁ x₂ y₁ y₂ : Nat}
    (first : AlternatingRisePath x₁ schedule y₁) (second : AlternatingRisePath x₂ schedule y₂)
    (nonempty : schedule ≠ []) : 2 ^ (11 * schedule.sum + 3 * schedule.length + 4) ∣ x₂ - x₁ := by
  have reset₁ := alternating_rise_path_exit_reset first nonempty
  have reset₂ := alternating_rise_path_exit_reset second nonempty
  obtain ⟨k, gap⟩ : 16 ∣ y₂ - y₁ := by omega
  have coprime := ((show Nat.Coprime 2 3 by decide).pow_left (11 * schedule.sum + 3 * schedule.length + 4)).pow_right
    (7 * schedule.sum + 2 * schedule.length)
  apply coprime.dvd_of_dvd_mul_left
  rw [← alternating_rise_schedule_scales_gap first second, gap,
    pow_add (2 : Nat) (11 * schedule.sum + 3 * schedule.length) 4, show (2 : Nat) ^ 4 = 16 by decide]
  exact ⟨k, by rw [Nat.mul_assoc]⟩

def AlternatingWindowCenter (past future : List Nat) (x : Nat) : Prop :=
  ∃ a b, AlternatingRisePath a past x ∧ AlternatingRisePath x future b

def alternatingWindowCenterModulus (past future : List Nat) : Nat :=
  2 ^ (11 * future.sum + 3 * future.length + 4) * 3 ^ (7 * past.sum + 2 * past.length)

theorem alternating_rise_centers_dvd_gap {past future : List Nat} {x y : Nat} (nonempty : future ≠ [])
    (first : AlternatingWindowCenter past future x) (second : AlternatingWindowCenter past future y) :
    alternatingWindowCenterModulus past future ∣ y - x := by
  obtain ⟨_, _, past₁, future₁⟩ := first
  obtain ⟨_, _, past₂, future₂⟩ := second
  have coprime := ((show Nat.Coprime 2 3 by decide).pow_left (11 * future.sum + 3 * future.length + 4)).pow_right
    (7 * past.sum + 2 * past.length)
  exact coprime.mul_dvd_of_dvd_of_dvd (alternating_rise_same_schedule_entry_dvd_gap_with_reset future₁ future₂ nonempty)
    (alternating_rise_same_schedule_exit_dvd_gap past₁ past₂)

theorem alternating_rise_center_lift {past future : List Nat} {x : Nat}
    (center : AlternatingWindowCenter past future x) (t : Nat) :
    AlternatingWindowCenter past future (x + alternatingWindowCenterModulus past future * t) := by
  obtain ⟨a, b, before, after⟩ := center
  let d := (2 : Nat) ^ (11 * future.sum + 3 * future.length)
  let g := (3 : Nat) ^ (7 * past.sum + 2 * past.length)
  have past_aligned : 16 ∣ d * (16 * t) := Nat.dvd_mul_left_of_dvd (dvd_mul_right _ _) _
  have future_aligned : 16 ∣ g * (16 * t) := Nat.dvd_mul_left_of_dvd (dvd_mul_right _ _) _
  have old := alternating_rise_schedule_translate before past_aligned
  have new := alternating_rise_schedule_translate after future_aligned
  change AlternatingRisePath (a + 2 ^ (11 * past.sum + 3 * past.length) * (d * (16 * t))) past
    (x + g * (d * (16 * t))) at old
  change AlternatingRisePath (x + d * (g * (16 * t))) future
    (b + 3 ^ (7 * future.sum + 2 * future.length) * (g * (16 * t))) at new
  have middle : x + g * (d * (16 * t)) = x + alternatingWindowCenterModulus past future * t := by
    rw [alternatingWindowCenterModulus, pow_add (2 : Nat) (11 * future.sum + 3 * future.length) 4,
      show (2 : Nat) ^ 4 = 16 by decide]
    change x + g * (d * (16 * t)) = x + (d * 16 * g) * t
    ac_rfl
  rw [middle] at old
  rw [show d * (g * (16 * t)) = g * (d * (16 * t)) by ac_rfl, middle] at new
  exact ⟨_, _, old, new⟩

end CollatzResearch
