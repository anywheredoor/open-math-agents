import AlternatingRiseCofactors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace CollatzResearch

/-- Two blocks on either side determine an interior cofactor modulo
fixed powers of two and three, with the central period as parameter. -/
theorem alternating_rise_cofactor_two_sided_congruences {a b x y z i j p q : Nat}
    (first : AlternatingRiseStep a i b) (past : AlternatingRiseStep b j x)
    (present : AlternatingRiseStep x p y) (future : AlternatingRiseStep y q z) :
    let u := alternatingRiseCofactor x p
    Nat.ModEq (2 ^ 14) (3 ^ (7 * p + 2) * u) 1 ∧
      Nat.ModEq (3 ^ 9) (2 ^ (11 * p + 3) * u + 1) 0 := by
  obtain ⟨incoming, _⟩ := alternating_rise_consecutive_cofactor_equation past present
    (alternating_rise_shifted_target_mod_nine first)
  obtain ⟨outgoing, _⟩ := alternating_rise_consecutive_cofactor_equation present future
    (alternating_rise_shifted_target_mod_nine past)
  obtain ⟨_, prior_positive, _⟩ := past
  obtain ⟨_, next_positive, _⟩ := future
  constructor
  · rw [outgoing]
    have divisible : (2 : Nat) ^ 14 ∣ 2 ^ (11 * q + 3) * alternatingRiseCofactor y q :=
      Nat.dvd_mul_right_of_dvd (pow_dvd_pow 2 (by omega : 14 ≤ 11 * q + 3)) _
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr divisible).add_right 1
  · rw [← incoming]
    exact Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_mul_right_of_dvd (pow_dvd_pow 3 (by omega : 9 ≤ 7 * j + 2)) _)

private theorem cofactor_at_least_residue {p u r : Nat}
    (binary : Nat.ModEq (2 ^ 14) (3 ^ (7 * p + 2) * u) 1)
    (ternary : Nat.ModEq (3 ^ 9) (2 ^ (11 * p + 3) * u + 1) 0)
    (r_binary : Nat.ModEq (2 ^ 14) (3 ^ (7 * p + 2) * r) 1)
    (r_ternary : Nat.ModEq (3 ^ 9) (2 ^ (11 * p + 3) * r + 1) 0)
    (small : r < (2 : Nat) ^ 14 * 3 ^ 9) : r ≤ u := by
  have binary_coprime := ((show Nat.Coprime 2 3 by decide).pow_left 14).pow_right (7 * p + 2)
  have ternary_coprime := ((show Nat.Coprime 3 2 by decide).pow_left 9).pow_right (11 * p + 3)
  have common := ((show Nat.Coprime 2 3 by decide).pow_left 14).pow_right 9
  have b := Nat.ModEq.cancel_left_of_coprime binary_coprime (binary.trans r_binary.symm)
  have t := Nat.ModEq.cancel_left_of_coprime ternary_coprime
    (Nat.ModEq.add_right_cancel' 1 (ternary.trans r_ternary.symm))
  have combined := (Nat.modEq_and_modEq_iff_modEq_mul common).mp ⟨b, t⟩
  change u % ((2 : Nat) ^ 14 * 3 ^ 9) = r % ((2 : Nat) ^ 14 * 3 ^ 9) at combined
  rw [Nat.mod_eq_of_lt small] at combined
  rw [← combined]
  exact Nat.mod_le _ _

theorem alternating_rise_four_blocks_center_lower_bound {a b x y z i j p q : Nat}
    (first : AlternatingRiseStep a i b) (past : AlternatingRiseStep b j x)
    (present : AlternatingRiseStep x p y) (future : AlternatingRiseStep y q z) :
    7255161053184 ≤ x + 17 := by
  obtain ⟨binary, ternary⟩ := alternating_rise_cofactor_two_sided_congruences first past present future
  obtain ⟨odd, _, entry, _⟩ := alternating_rise_interior_cofactor present (alternating_rise_shifted_target_mod_nine past)
  let u := alternatingRiseCofactor x p
  have u_odd : u % 2 = 1 := odd
  have minimum (r : Nat)
      (b : Nat.ModEq (2 ^ 14) (3 ^ (7 * p + 2) * r) 1)
      (t : Nat.ModEq (3 ^ 9) (2 ^ (11 * p + 3) * r + 1) 0)
      (small : r < (2 : Nat) ^ 14 * 3 ^ 9) (large : 7255161053184 ≤ (3 * 2 ^ (11 * p + 2)) * r) :
      7255161053184 ≤ x + 17 := by
    have lower : r ≤ u := cofactor_at_least_residue binary ternary b t small
    rw [entry]
    exact large.trans (Nat.mul_le_mul_left _ lower)
  have p_pos : 0 < p := by obtain ⟨_, positive, _⟩ := present; exact positive
  by_cases large : 4 ≤ p
  · have power : (2 : Nat) ^ 46 ≤ 2 ^ (11 * p + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by norm_num : 7255161053184 ≤ 3 * (2 : Nat) ^ 46).trans
      ((Nat.mul_le_mul_left 3 power).trans (entry ▸ Nat.le_mul_of_pos_right _ (by omega : 0 < u)))
  · have small : p ≤ 3 := by omega
    interval_cases p
    · exact minimum 295213259 (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq]) (by norm_num) (by norm_num)
    · exact minimum 93616321 (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq]) (by norm_num) (by norm_num)
    · exact minimum 24568163 (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq]) (by norm_num) (by norm_num)

private theorem alternating_rise_step_with_small_entry_has_small_period {x y p : Nat}
    (step : AlternatingRiseStep x p y) (small : x + 17 < 2 ^ 46) : p ≤ 3 := by
  obtain ⟨u, odd, entry, _⟩ := alternating_rise_step_exact_exponents step
  by_contra! large
  have lower : (2 : Nat) ^ 46 ≤ 2 ^ (11 * p + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [entry] at small
  exact (not_le_of_gt small) (lower.trans (Nat.le_mul_of_pos_right _ (by omega)))

private theorem alternating_rise_step_under_three_halves {x y p : Nat}
    (step : AlternatingRiseStep x p y) (small : p ≤ 3) : 2 * (y + 17) < 3 * (x + 17) := by
  obtain ⟨u, odd, entry, finish⟩ := alternating_rise_step_exact_exponents step
  have slope : (3 : Nat) ^ (7 * p + 2) < 3 * 2 ^ (11 * p + 2) := by interval_cases p <;> decide
  have bound := Nat.mul_lt_mul_of_pos_right slope (by omega : 0 < u)
  rw [Nat.mul_assoc, ← entry, ← finish] at bound
  omega

theorem alternating_rise_four_blocks_initial_lower_bound {a b x y z i j p q : Nat}
    (first : AlternatingRiseStep a i b) (past : AlternatingRiseStep b j x)
    (present : AlternatingRiseStep x p y) (future : AlternatingRiseStep y q z) :
    3224516023638 ≤ a + 17 := by
  have center := alternating_rise_four_blocks_center_lower_bound first past present future
  by_contra! small
  have strictly : a + 17 < 2 ^ 46 := small.trans_le (by norm_num)
  have first_bound := alternating_rise_step_under_three_halves first
    (alternating_rise_step_with_small_entry_has_small_period first strictly)
  have sufficient : 3 * 3224516023638 ≤ 2 * (2 : Nat) ^ 46 := by norm_num
  have next : b + 17 < 2 ^ 46 := by omega
  have second_bound := alternating_rise_step_under_three_halves past
    (alternating_rise_step_with_small_entry_has_small_period past next)
  omega

theorem alternating_rise_four_block_path_initial_lower_bound {x y : Nat} {periods : List Nat}
    (path : AlternatingRisePath x periods y) (long : 4 ≤ periods.length) : 3224516023638 ≤ x + 17 := by
  cases path with
  | nil => simp at long
  | cons first tail =>
    cases tail with
    | nil => simp at long
    | cons second tail =>
      cases tail with
      | nil => simp at long
      | cons third tail =>
        cases tail with
        | nil => simp at long
        | cons fourth _ => exact alternating_rise_four_blocks_initial_lower_bound first second third fourth

#print axioms alternating_rise_cofactor_two_sided_congruences
#print axioms alternating_rise_four_block_path_initial_lower_bound

end CollatzResearch
