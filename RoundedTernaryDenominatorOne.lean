import RoundedTernaryArithmetic
import EighthPrefixPhase

namespace CollatzResearch

theorem two_pow_mod_three (a : Nat) :
    ((2 : Nat) ^ a) % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases even : a % 2 = 0
    · rw [if_pos even, if_neg (by omega : (a + 1) % 2 ≠ 0)]
    · rw [if_neg even, if_pos (by omega : (a + 1) % 2 = 0)]

private theorem denominator_one_orbit_of_exact_form {m p : Nat}
    (form : 3 * p = 2 ^ (2 * m + 1) + 1) :
    (shortcut^[2 * m + 1]) p = 3 ^ m + 1 := by
  have power : (2 : Nat) ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ']
  have odd : p % 2 ≠ 0 := by rw [power] at form; omega
  have first : shortcut p = 2 ^ (2 * m) + 1 := by
    simp only [shortcut, if_neg odd]
    rw [form, power]
    omega
  rw [Function.iterate_succ_apply, first]
  simpa only [Nat.mul_one] using shortcut_positive_cycle_powers m 1

/-- The odd ceiling branch at denominator one reaches a power of three plus one. -/
theorem rounded_denominator_one_orbit {a p : Nat}
    (a_pos : 0 < a) (anchor : DyadicTernaryRounded a 1 p)
    (above : (2 : Nat) ^ a < 3 * p) (odd : p % 2 = 1) :
    ∃ m, a = 2 * m + 1 ∧ (shortcut^[a]) p = 3 ^ m + 1 := by
  have cap : 3 * p < 2 ^ a + 3 := anchor.1
  have even : ((2 : Nat) ^ a) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1 ≤ a))
  have form : 3 * p = 2 ^ a + 1 := by omega
  have residue : ((2 : Nat) ^ a) % 3 = 2 := by omega
  rw [two_pow_mod_three] at residue
  have a_odd : a % 2 = 1 := by split at residue <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
  exact ⟨m, rfl, denominator_one_orbit_of_exact_form form⟩

/-- Every such power comparison comes from an odd ceiling at denominator one. -/
theorem rounded_denominator_one_represents_power (m : Nat) :
    ∃ p, 0 < p ∧ DyadicTernaryRounded (2 * m + 1) 1 p ∧
      (shortcut^[2 * m + 1]) p = 3 ^ m + 1 := by
  have residue : ((2 : Nat) ^ (2 * m + 1)) % 3 = 2 := by
    rw [two_pow_mod_three, if_neg (by omega : (2 * m + 1) % 2 ≠ 0)]
  obtain ⟨p, form⟩ : 3 ∣ (2 : Nat) ^ (2 * m + 1) + 1 :=
    Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  refine ⟨p, by omega, ?_, denominator_one_orbit_of_exact_form form.symm⟩
  change 3 * p < 2 ^ (2 * m + 1) + 3 ∧ (2 : Nat) ^ (2 * m + 1) < 3 * (p + 1)
  omega

private theorem power_three_modulus_128 {i : Nat} (residue : i % 32 = 28) :
    ((3 : Nat) ^ i) % 128 = 49 := by
  have exponent : i = 32 * (i / 32) + 28 := by rw [Nat.add_comm, ← residue]; exact (Nat.mod_add_div _ _).symm
  have cycle : ((3 : Nat) ^ 32) % 128 = 1 := by decide
  have start : ((3 : Nat) ^ 28) % 128 = 49 := by decide
  rw [exponent, pow_add, pow_mul, Nat.mul_mod, start, Nat.pow_mod ((3 : Nat) ^ 32) (i / 32) 128, cycle, one_pow]
  decide

/-- One class of the denominator-one power family joins the preceding exponent. -/
theorem power_three_plus_one_joins_previous_at_twenty_nine (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {m : Nat} (residue : m % 32 = 29) :
    label ((3 : Nat) ^ m + 1) = label (3 ^ (m - 1) + 1) := by
  let q := (3 : Nat) ^ (m - 1)
  have q_residue : q % 128 = 49 := power_three_modulus_128 (by omega)
  let t := q / 128
  have q_form : q = 49 + 128 * t := by rw [← q_residue]; exact (Nat.mod_add_div _ _).symm
  have native := ordinary_comparison_word_labels label halve odd_step (word := "HHOHHHO")
    (show checkedComparisonWord (384, 148) "HHOHHHO" = some ((27, 11), []) by decide) t
  have lower := ordinary_comparison_word_labels label halve odd_step (word := "HOHOOHH")
    (show checkedComparisonWord (128, 50) "HOHOOHH" = some ((27, 11), []) by decide) t
  change label (384 * t + 148) = label (27 * t + 11) at native
  change label (128 * t + 50) = label (27 * t + 11) at lower
  have source : (3 : Nat) ^ m + 1 = 384 * t + 148 := by
    rw [show m = (m - 1) + 1 by omega, pow_succ']
    change 3 * q + 1 = _
    rw [q_form]
    omega
  change label (3 ^ m + 1) = label (q + 1)
  rw [source, q_form, show 49 + 128 * t + 1 = 128 * t + 50 by omega]
  exact native.trans lower.symm

#print axioms rounded_denominator_one_orbit
#print axioms power_three_plus_one_joins_previous_at_twenty_nine

end CollatzResearch
