import AlternatingRiseLifts
import Mathlib.Data.Int.GCD

namespace CollatzResearch

private theorem exists_least_alternating_rise_center {past future : List Nat}
    (exists_center : ∃ x, AlternatingWindowCenter past future x) :
    ∃ first, AlternatingWindowCenter past future first ∧
      ∀ x, AlternatingWindowCenter past future x → first ≤ x := by
  classical
  exact ⟨Nat.find exists_center, Nat.find_spec exists_center, fun _ center => Nat.find_min' exists_center center⟩

/-- When the prescribed windows occur, their possible centers form
one complete progression from the smallest center onward. -/
theorem alternating_rise_centers_exact_progression {past future : List Nat} (nonempty : future ≠ [])
    (exists_center : ∃ x, AlternatingWindowCenter past future x) :
    ∃ first, ∀ x, AlternatingWindowCenter past future x ↔
      ∃ t, x = first + alternatingWindowCenterModulus past future * t := by
  obtain ⟨first, first_center, minimal⟩ := exists_least_alternating_rise_center exists_center
  refine ⟨first, ?_⟩
  intro x
  constructor
  · intro center
    have below : first ≤ x := minimal x center
    obtain ⟨t, gap⟩ := alternating_rise_centers_dvd_gap nonempty first_center center
    refine ⟨t, ?_⟩
    calc
      x = (x - first) + first := (Nat.sub_add_cancel below).symm
      _ = first + alternatingWindowCenterModulus past future * t := by rw [gap, Nat.add_comm]
  · rintro ⟨t, eq⟩
    rw [eq]
    exact alternating_rise_center_lift first_center t

/-- A positive period can end along any binary
progression that already satisfies the final restoration congruence. -/
theorem alternating_rise_step_hits_binary_progression {periods width r : Nat}
    (positive : 0 < periods) (wide : 4 ≤ width) (aligned : 16 ∣ r + 17) :
    ∃ x t, AlternatingRiseStep x periods (r + 2 ^ width * t) := by
  let m := (2 : Nat) ^ width
  let k := 2 * m
  let a := (3 : Nat) ^ (7 * periods + 2)
  let target := 2 * (r + 17) + 3
  have modulus_form : k = 2 ^ (width + 1) := by dsimp only [k, m]; rw [pow_succ']
  have coprime : Nat.Coprime a k := by
    rw [modulus_form]
    exact ((show Nat.Coprime 3 2 by decide).pow_left (7 * periods + 2)).pow_right _
  have modulus_pos : 0 < k := by rw [modulus_form]; exact Nat.two_pow_pos _
  obtain ⟨u₀, _, residue⟩ := Nat.exists_mul_mod_eq_of_coprime target coprime modulus_pos.ne'
  let u := u₀ + k * (r + 19)
  have modulus_two : 2 ≤ k := by
    rw [modulus_form]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width + 1 by omega)
  have gap_lower : 2 * (r + 19) ≤ k * (r + 19) :=
    Nat.mul_le_mul_right _ modulus_two
  have size : target ≤ u := by dsimp only [target, u]; omega
  have a_pos : 0 < a := Nat.pow_pos (by decide : 0 < (3 : Nat))
  have product_size : target ≤ a * u := size.trans (Nat.le_mul_of_pos_left _ a_pos)
  have congruent : Nat.ModEq k (a * u) target := by
    rw [show a * u = a * u₀ + k * (a * (r + 19)) by dsimp only [u]; ring,
      Nat.add_modulus_mul_modEq_iff]
    exact residue
  obtain ⟨t, gap⟩ := congruent.symm.dvd'
  let y := r + m * t
  have finish : 2 * (y + 17) + 3 = a * u := by
    symm
    calc
      a * u = (a * u - target) + target := (Nat.sub_add_cancel product_size).symm
      _ = _ := by rw [gap]; dsimp only [target, y, k]; ring
  have a_odd : a % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
  have u_odd : u % 2 = 1 := by
    have product : (a * u) % 2 = 1 := by rw [← finish]; omega
    simpa only [Nat.mul_mod a u, a_odd, Nat.one_mul, Nat.mod_mod] using product
  let x := (2 : Nat) ^ (11 * periods + 2) * u - 17
  have large : 17 ≤ u := by dsimp only [target] at size; omega
  have source : x + 17 = 2 ^ (11 * periods + 2) * u :=
    Nat.sub_add_cancel (large.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  have width_dvd : 16 ∣ m := pow_dvd_pow 2 wide
  have reset : 16 ∣ y + 17 := by
    dsimp only [y]
    rw [show r + m * t + 17 = (r + 17) + m * t by ac_rfl]
    exact Nat.dvd_add aligned (Nat.dvd_mul_right_of_dvd width_dvd _)
  exact ⟨x, t, alternating_rise_step_iff_exponents.mpr ⟨positive, reset, u, u_odd, source, finish⟩⟩

theorem alternating_rise_every_positive_schedule (schedule : List Nat) (positive : ∀ p ∈ schedule, 0 < p) :
    ∃ x y, 16 ∣ x + 17 ∧ AlternatingRisePath x schedule y := by
  induction schedule with
  | nil => exact ⟨15, 15, by decide, .nil 15⟩
  | cons p schedule ih =>
    obtain ⟨x, y, aligned, rest⟩ := ih (fun q h => positive q (List.mem_cons_of_mem _ h))
    let width := 11 * schedule.sum + 3 * schedule.length
    have head_pos := positive p List.mem_cons_self
    obtain ⟨start, t, first⟩ := alternating_rise_step_hits_binary_progression
      (width := width + 4) head_pos (by omega) aligned
    have last := alternating_rise_schedule_translate rest (shift := 16 * t) (dvd_mul_right _ _)
    rw [pow_add (2 : Nat) width 4, show (2 : Nat) ^ 4 = 16 by decide, Nat.mul_assoc] at first
    have start_aligned : 16 ∣ start + 17 := by
      obtain ⟨u, _, entry, _⟩ := alternating_rise_step_exact_exponents first
      rw [entry]
      exact Nat.dvd_mul_right_of_dvd (pow_dvd_pow 2 (by omega : 4 ≤ 11 * p + 2)) _
    exact ⟨start, _, start_aligned, .cons first last⟩

theorem alternating_rise_path_split {past future : List Nat} {x y : Nat}
    (path : AlternatingRisePath x (past ++ future) y) :
    ∃ m, AlternatingRisePath x past m ∧ AlternatingRisePath m future y := by
  induction past generalizing x with
  | nil => exact ⟨x, .nil _, path⟩
  | cons p past ih =>
    cases path with
    | cons first rest =>
      obtain ⟨m, before, after⟩ := ih rest
      exact ⟨m, .cons first before, after⟩

theorem alternating_rise_positive_windows_exact_progression {past future : List Nat} (nonempty : future ≠ [])
    (positive_past : ∀ p ∈ past, 0 < p) (positive_future : ∀ p ∈ future, 0 < p) :
    ∃ first, ∀ x, AlternatingWindowCenter past future x ↔
      ∃ t, x = first + alternatingWindowCenterModulus past future * t := by
  have all_positive (p : Nat) (member : p ∈ past ++ future) : 0 < p := by
    rcases List.mem_append.mp member with before | after
    · exact positive_past p before
    · exact positive_future p after
  obtain ⟨x, y, _, path⟩ := alternating_rise_every_positive_schedule (past ++ future) all_positive
  obtain ⟨m, before, after⟩ := alternating_rise_path_split path
  exact alternating_rise_centers_exact_progression nonempty ⟨m, x, y, before, after⟩

end CollatzResearch
