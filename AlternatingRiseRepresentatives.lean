import AlternatingRiseRealization

namespace CollatzResearch

private theorem alternating_rise_step_subtract_translation {large y₀ periods x shift : Nat}
    (step : AlternatingRiseStep large periods y₀) (aligned : 16 ∣ shift)
    (translated : large = x + 2 ^ (11 * periods + 3) * shift) :
    ∃ y, AlternatingRiseStep x periods y ∧ y₀ = y + 3 ^ (7 * periods + 2) * shift := by
  obtain ⟨positive, reset, u₀, odd, source, finish⟩ := alternating_rise_step_iff_exponents.mp step
  let b := (2 : Nat) ^ (11 * periods + 2)
  let a := (3 : Nat) ^ (7 * periods + 2)
  have scale : b * u₀ = (x + 17) + b * (2 * shift) := by
    rw [← source, translated, pow_succ (2 : Nat) (11 * periods + 2)]
    change x + (b * 2) * shift + 17 = (x + 17) + b * (2 * shift)
    ring
  have larger : b * (2 * shift) < b * u₀ := by rw [scale]; omega
  have removed : 2 * shift < u₀ := Nat.lt_of_mul_lt_mul_left larger
  let u := u₀ - 2 * shift
  have split : u₀ = u + 2 * shift := (Nat.sub_add_cancel removed.le).symm
  have start : x + 17 = b * u := by
    rw [split, Nat.mul_add] at scale
    exact (Nat.add_right_cancel scale).symm
  have shifted_finish : 2 * (y₀ + 17) + 3 = a * u + 2 * (a * shift) := by
    rw [finish, split]
    change a * (u + 2 * shift) = a * u + 2 * (a * shift)
    ring
  have enough : 81 ≤ a * u := by
    have lower : (3 : Nat) ^ 4 ≤ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact lower.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt removed))
  have shift_le : a * shift ≤ y₀ := by omega
  let y := y₀ - a * shift
  have target_split : y₀ = y + a * shift := (Nat.sub_add_cancel shift_le).symm
  have y_reset : 16 ∣ y + 17 := by
    have separated : y + 17 = (y₀ + 17) - a * shift := by dsimp only [y]; omega
    rw [separated]
    exact Nat.dvd_sub reset (Nat.dvd_mul_left_of_dvd aligned _)
  have final : 2 * (y + 17) + 3 = a * u := by rw [target_split] at shifted_finish; omega
  have u_odd : u % 2 = 1 := by dsimp only [u]; omega
  exact ⟨y, alternating_rise_step_iff_exponents.mpr ⟨positive, y_reset, u, u_odd, start, final⟩, target_split⟩

theorem alternating_rise_schedule_subtract_translation {large y₀ : Nat} {schedule : List Nat}
    (path : AlternatingRisePath large schedule y₀) {x shift : Nat} (aligned : 16 ∣ shift)
    (entry : large = x + 2 ^ (11 * schedule.sum + 3 * schedule.length) * shift) :
    ∃ y, AlternatingRisePath x schedule y ∧ y₀ = y + 3 ^ (7 * schedule.sum + 2 * schedule.length) * shift := by
  induction path generalizing x shift with
  | nil n => exact ⟨x, .nil x, by simpa using entry⟩
  | @cons large middle y₀ periods rest step tail ih =>
    let d := (2 : Nat) ^ (11 * rest.sum + 3 * rest.length)
    let a := (3 : Nat) ^ (7 * periods + 2)
    have binary_exp : 11 * (periods :: rest).sum + 3 * (periods :: rest).length =
        (11 * periods + 3) + (11 * rest.sum + 3 * rest.length) := by simp [Nat.mul_add]; omega
    have ternary_exp : 7 * (periods :: rest).sum + 2 * (periods :: rest).length =
        (7 * rest.sum + 2 * rest.length) + (7 * periods + 2) := by simp [Nat.mul_add]; omega
    rw [binary_exp, pow_add (2 : Nat) (11 * periods + 3) (11 * rest.sum + 3 * rest.length), Nat.mul_assoc] at entry
    obtain ⟨lower, first, middle_eq⟩ := alternating_rise_step_subtract_translation step
      (shift := d * shift) (Nat.dvd_mul_left_of_dvd aligned _) entry
    rw [show a * (d * shift) = d * (a * shift) by ac_rfl] at middle_eq
    obtain ⟨y, rest_path, final_eq⟩ := ih (shift := a * shift) (Nat.dvd_mul_left_of_dvd aligned _) middle_eq
    refine ⟨y, .cons first rest_path, ?_⟩
    rw [ternary_exp, pow_add (3 : Nat) (7 * rest.sum + 2 * rest.length) (7 * periods + 2), Nat.mul_assoc]
    exact final_eq

/-- A nonempty schedule is valid at the least nonnegative residue of
the shifted entry modulo its binary period. -/
theorem alternating_rise_path_has_shifted_representative {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) (nonempty : schedule ≠ []) :
    ∃ x₀ y₀, AlternatingRisePath x₀ schedule y₀ ∧
      x₀ + 17 = (x + 17) % 2 ^ (11 * schedule.sum + 3 * schedule.length + 4) := by
  obtain ⟨p, rest, rfl⟩ : ∃ p rest, schedule = p :: rest := by
    cases schedule with
    | nil => exact (nonempty rfl).elim
    | cons p rest => exact ⟨p, rest, rfl⟩
  obtain ⟨middle, head⟩ : ∃ middle, AlternatingRiseStep x p middle := by
    cases path with
    | cons step _ => exact ⟨_, step⟩
  obtain ⟨positive, _, u, odd, form, _⟩ := alternating_rise_step_iff_exponents.mp head
  let e := 11 * p + 2
  let bits := 11 * (p :: rest).sum + 3 * (p :: rest).length
  let modulus := (2 : Nat) ^ (bits + 4)
  let r := (x + 17) % modulus
  let q := (x + 17) / modulus
  have included : e + 1 ≤ bits + 4 := by
    dsimp only [e, bits]
    simp only [List.sum_cons, List.length_cons, Nat.mul_add]
    omega
  have not_twice : ¬(2 : Nat) ^ (e + 1) ∣ x + 17 := by
    change x + 17 = 2 ^ e * u at form
    rw [form, pow_succ (2 : Nat) e, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos e)]
    omega
  have r_pos : 0 < r := by
    by_contra! zero
    have whole : modulus ∣ x + 17 := Nat.dvd_iff_mod_eq_zero.mpr (by omega : r = 0)
    exact not_twice ((pow_dvd_pow 2 included).trans whole)
  have division : x + 17 = r + modulus * q := (Nat.mod_add_div _ _).symm
  have remainder : r = (x + 17) - modulus * q := by rw [division, Nat.add_sub_cancel]
  have multiple : (2 : Nat) ^ e ∣ r := by
    rw [remainder]
    exact Nat.dvd_sub ⟨u, form⟩ (Nat.dvd_mul_right_of_dvd (pow_dvd_pow 2 (by omega : e ≤ bits + 4)) _)
  have large : 17 ≤ r :=
    (by decide : 17 ≤ (2 : Nat) ^ 5).trans
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by dsimp only [e]; omega)).trans
        (Nat.le_of_dvd r_pos multiple))
  let x₀ := r - 17
  have canonical : x₀ + 17 = r := Nat.sub_add_cancel large
  have factor : modulus * q = 2 ^ bits * (16 * q) := by
    dsimp only [modulus]
    rw [pow_add (2 : Nat) bits 4, Nat.mul_assoc]
    rfl
  have shifted : x = x₀ + 2 ^ bits * (16 * q) := by rw [factor] at division; omega
  obtain ⟨target, lowered, _⟩ := alternating_rise_schedule_subtract_translation path (dvd_mul_right 16 q) shifted
  exact ⟨x₀, target, lowered, canonical⟩

private theorem alternating_rise_center_below_modulus {past future : List Nat} (nonempty : future ≠ [])
    (positive_past : ∀ p ∈ past, 0 < p) (positive_future : ∀ p ∈ future, 0 < p) :
    ∃ r, AlternatingWindowCenter past future r ∧ r + 17 < alternatingWindowCenterModulus past future := by
  have all_positive (p : Nat) (member : p ∈ past ++ future) : 0 < p := by
    rcases List.mem_append.mp member with before | after
    · exact positive_past p before
    · exact positive_future p after
  obtain ⟨x, y, _, path⟩ := alternating_rise_every_positive_schedule (past ++ future) all_positive
  have full_nonempty : past ++ future ≠ [] := by simp [nonempty]
  obtain ⟨x₀, y₀, canonical, remainder⟩ := alternating_rise_path_has_shifted_representative path full_nonempty
  obtain ⟨r, before, after⟩ := alternating_rise_path_split canonical
  obtain ⟨offset, equation⟩ := alternating_rise_schedule_affine past
  have source_small : x₀ + 17 < 2 ^ (11 * (past ++ future).sum + 3 * (past ++ future).length + 4) :=
    remainder ▸ Nat.mod_lt (x + 17) (Nat.two_pow_pos _)
  let d := (2 : Nat) ^ (11 * past.sum + 3 * past.length)
  let a := (3 : Nat) ^ (7 * past.sum + 2 * past.length)
  have full_bits : 11 * (past ++ future).sum + 3 * (past ++ future).length + 4 =
      (11 * past.sum + 3 * past.length) + (11 * future.sum + 3 * future.length + 4) := by
    simp only [List.sum_append, List.length_append, Nat.mul_add]
    omega
  have weighted := Nat.mul_lt_mul_of_pos_left source_small (Nat.pow_pos (by decide : 0 < (3 : Nat))
    (n := 7 * past.sum + 2 * past.length))
  have gain : d * (r + 17) ≤ a * (x₀ + 17) := by
    have equal : d * (r + 17) + offset = a * (x₀ + 17) := equation before
    omega
  have small : d * (r + 17) < d * alternatingWindowCenterModulus past future := by
    apply gain.trans_lt
    rw [full_bits, pow_add (2 : Nat), Nat.mul_left_comm] at weighted
    change a * (x₀ + 17) < d * ((2 : Nat) ^ (11 * future.sum + 3 * future.length + 4) * a)
    rw [Nat.mul_comm (2 ^ (11 * future.sum + 3 * future.length + 4)) a]
    exact weighted
  exact ⟨r, ⟨x₀, y₀, before, after⟩, Nat.lt_of_mul_lt_mul_left small⟩

/-- The least shifted representative is genuinely in the basic residue
interval, so membership can be expressed by a single congruence. -/
theorem alternating_rise_center_canonical_congruence {past future : List Nat} (nonempty : future ≠ [])
    (positive_past : ∀ p ∈ past, 0 < p) (positive_future : ∀ p ∈ future, 0 < p) :
    ∃ r, r + 17 < alternatingWindowCenterModulus past future ∧
      ∀ x, AlternatingWindowCenter past future x ↔
        Nat.ModEq (alternatingWindowCenterModulus past future) (x + 17) (r + 17) := by
  obtain ⟨r, center, bound⟩ := alternating_rise_center_below_modulus nonempty positive_past positive_future
  let m := alternatingWindowCenterModulus past future
  refine ⟨r, bound, fun x => ⟨?_, ?_⟩⟩
  · intro other
    have enough : r ≤ x := by
      by_contra! past_r
      have divides : m ∣ r - x := alternating_rise_centers_dvd_gap nonempty other center
      have too_big : m ≤ r - x := Nat.le_of_dvd (Nat.sub_pos_of_lt past_r) divides
      change r + 17 < m at bound
      omega
    have same : Nat.ModEq m r x := (Nat.modEq_iff_dvd' enough).mpr
      (alternating_rise_centers_dvd_gap nonempty center other)
    exact same.symm.add_right 17
  · intro equal
    change (x + 17) % m = (r + 17) % m at equal
    have rem : (x + 17) % m = r + 17 := equal.trans (Nat.mod_eq_of_lt bound)
    have div := Nat.mod_add_div (x + 17) m
    rw [rem] at div
    have form : x = r + m * ((x + 17) / m) := by omega
    exact form.symm ▸ alternating_rise_center_lift center ((x + 17) / m)

/-- These two affine congruences suffice for the whole centered path.
No separate check for earlier integrality or a lower cutoff is needed. -/
theorem alternating_rise_center_affine_congruence_test {past future : List Nat} (nonempty : future ≠ [])
    (positive_past : ∀ p ∈ past, 0 < p) (positive_future : ∀ p ∈ future, 0 < p) :
    ∃ c₁ c₂, ∀ x, AlternatingWindowCenter past future x ↔
      Nat.ModEq (2 ^ (11 * future.sum + 3 * future.length + 4))
        (3 ^ (7 * future.sum + 2 * future.length) * (x + 17)) c₂ ∧
      Nat.ModEq (3 ^ (7 * past.sum + 2 * past.length))
        (2 ^ (11 * past.sum + 3 * past.length) * (x + 17) + c₁) 0 := by
  obtain ⟨c₁, before⟩ := alternating_rise_schedule_affine past
  obtain ⟨c₂, after⟩ := alternating_rise_schedule_affine future
  obtain ⟨r, _, canonical⟩ := alternating_rise_center_canonical_congruence nonempty positive_past positive_future
  let b := (2 : Nat) ^ (11 * future.sum + 3 * future.length + 4)
  let t := (3 : Nat) ^ (7 * past.sum + 2 * past.length)
  let g := (3 : Nat) ^ (7 * future.sum + 2 * future.length)
  let d := (2 : Nat) ^ (11 * past.sum + 3 * past.length)
  have necessary {x : Nat} (center : AlternatingWindowCenter past future x) :
      Nat.ModEq b (g * (x + 17)) c₂ ∧ Nat.ModEq t (d * (x + 17) + c₁) 0 := by
    obtain ⟨u, v, left, right⟩ := center
    obtain ⟨k, form⟩ := alternating_rise_path_exit_reset right nonempty
    have divisible : b ∣ 2 ^ (11 * future.sum + 3 * future.length) * (v + 17) := by
      refine ⟨k, ?_⟩
      dsimp only [b]
      rw [form, pow_add (2 : Nat) _ 4, Nat.mul_assoc]
      rfl
    have residue := (Nat.modEq_zero_iff_dvd.mpr divisible).add_right c₂
    rw [after right, Nat.zero_add] at residue
    exact ⟨residue, Nat.modEq_zero_iff_dvd.mpr ⟨u + 17, before left⟩⟩
  have anchor : AlternatingWindowCenter past future r := (canonical r).mpr (Nat.ModEq.refl _)
  have reference := necessary anchor
  have binary_coprime : Nat.Coprime b g := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have ternary_coprime : Nat.Coprime t d := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have combined : Nat.Coprime b t := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  refine ⟨c₁, c₂, fun x => ⟨necessary, ?_⟩⟩
  rintro ⟨right, left⟩
  have binary := Nat.ModEq.cancel_left_of_coprime binary_coprime (right.trans reference.1.symm)
  have ternary := Nat.ModEq.cancel_left_of_coprime ternary_coprime
    (Nat.ModEq.add_right_cancel' c₁ (left.trans reference.2.symm))
  exact (canonical x).mpr ((Nat.modEq_and_modEq_iff_modEq_mul combined).mp ⟨binary, ternary⟩)

end CollatzResearch
