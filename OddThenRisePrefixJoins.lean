import OddThenRisePrefixComparisons
import Mathlib.Tactic.NormNum

namespace CollatzResearch

private theorem one_rise_exit_path : checkedPath (7962624, 2306389)
    [.odd, .half, .half, .half, .half, .half, .half, .half, .half, .half, .odd, .half, .half, .half, .odd]
    = some (6561, 1901) := by
  norm_num [checkedPath, checkedMove, Option.bind]

private theorem eighth_prefix_path : checkedPath (524288, 151860)
    [.half, .half, .odd, .half, .half, .odd, .half, .half, .odd, .odd, .half, .odd, .odd, .odd,
      .half, .half, .odd, .half, .half] = some (6561, 1901) := by
  norm_num [checkedPath, checkedMove, Option.bind]

private theorem one_rise_eighth_progression
    {z v : Nat} (scale : 16 * (z + 5) = 243 * v + 81) (residue : z % 32768 = 12629) :
    ∃ t, z = 7962624 * t + 2306389 := by
  have weighted : Nat.ModEq 243 (16 * (z + 5)) (16 * (76 + 5)) := by
    change (16 * (z + 5)) % 243 = (16 * (76 + 5)) % 243
    simp only [scale, Nat.mul_add_mod_self_left]
  have coprime : Nat.Coprime 243 16 := ((show Nat.Coprime 3 2 by decide).pow_left 5).pow_right 4
  have ternary : z % 243 = 76 :=
    Nat.ModEq.add_right_cancel' 5 (Nat.ModEq.cancel_left_of_coprime coprime weighted)
  let q := z / 243
  have z_form : z = 243 * q + 76 := by
    rw [Nat.add_comm, ← ternary]
    exact (Nat.mod_add_div z 243).symm
  have representative : (243 * 9491 + 76) % 32768 = 12629 := by norm_num
  have weighted_binary : Nat.ModEq 32768 (243 * q + 76) (243 * 9491 + 76) :=
    (congrArg (· % 32768) z_form).symm.trans (residue.trans representative.symm)
  have dyadic_coprime : Nat.Coprime 32768 243 :=
    ((show Nat.Coprime 2 3 by decide).pow_left 15).pow_right 5
  have binary : q % 32768 = 9491 :=
    Nat.ModEq.cancel_left_of_coprime dyadic_coprime
      (Nat.ModEq.add_right_cancel' 76 weighted_binary)
  let t := q / 32768
  have t_form : q = 32768 * t + 9491 := by
    rw [Nat.add_comm, ← binary]
    exact (Nat.mod_add_div q 32768).symm
  refine ⟨t, ?_⟩
  calc
    z = 243 * q + 76 := z_form
    _ = 243 * (32768 * t + 9491) + 76 := congrArg (fun q => 243 * q + 76) t_form
    _ = 7962624 * t + 2306389 := by
      simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem one_rise_eighth_comparison_formula (t : Nat) :
    oddThenRisePrefixComparison 3 1 (7962624 * t + 2306389) = 524288 * t + 151860 := by
  have numerator : 16 * (7962624 * t + 2306389 + 5) - 81 = 243 * (524288 * t + 151861) := by
    rw [Nat.add_assoc, Nat.mul_add 16, ← Nat.mul_assoc 16,
      Nat.add_sub_assoc (by norm_num : 81 ≤ 16 * (2306389 + 5)), Nat.mul_add 243, ← Nat.mul_assoc 243]
  change (16 * (7962624 * t + 2306389 + 5) - 81) / 243 - 1 = 524288 * t + 151860
  rw [numerator, Nat.mul_div_cancel_left _ (by norm_num : 0 < 243),
    Nat.add_sub_assoc (by norm_num : 1 ≤ 151861)]

theorem eighth_prefix_comparison_joins_after_one_rise (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {z v : Nat} (scale : 16 * (z + 5) = 243 * v + 81) (residue : z % 32768 = 12629) :
    label (oddThenRisePrefixComparison 3 1 z) = label z := by
  obtain ⟨t, native⟩ := one_rise_eighth_progression scale residue
  have left := checkedPath_sound label halve odd_step one_rise_exit_path t
  have right := checkedPath_sound label halve odd_step eighth_prefix_path t
  rw [native, one_rise_eighth_comparison_formula]
  exact right.trans left.symm

theorem false_with_true_eighth_avoids_one_rise_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (bad : label p = false) (eighth : label (p / 8) = true)
    (run : ElevenRiseRun (pureOddThenHalf k u) 1) :
    ((elevenRise^[1]) (pureOddThenHalf k u)) % 32768 ≠ 12629 := by
  intro residue
  let z := (elevenRise^[1]) (pureOddThenHalf k u)
  have affine : (2 : Nat) ^ (3 * 1 + 1) * (z + 5) = 3 ^ (2 * 1 + 2) + 3 ^ (2 * 1 + k + 3) * u :=
    pure_odd_then_rise_affine_form u_odd run
  have scale : 16 * (z + 5) = 243 * (3 ^ k * u) + 81 := by
    rw [← Nat.mul_assoc, show (243 : Nat) = 3 ^ 5 by decide, ← pow_add]
    simpa only [show (2 : Nat) ^ (3 * 1 + 1) = 16 by decide,
      show (3 : Nat) ^ (2 * 1 + 2) = 81 by decide, show 2 * 1 + k + 3 = 5 + k by omega,
      add_comm 81] using affine
  have good := pure_odd_then_rise_prefix_comparison_true label halve odd_step form u_odd
    (depth := 3) (by omega) (by simpa only [show (2 : Nat) ^ 3 = 8 by decide] using eighth) run
  have still_bad : label z = false := pure_odd_then_rise_exit_false label halve odd_step form u_odd bad run
  rw [eighth_prefix_comparison_joins_after_one_rise label halve odd_step scale residue, still_bad] at good
  contradiction

#print axioms eighth_prefix_comparison_joins_after_one_rise
#print axioms false_with_true_eighth_avoids_one_rise_exit

end CollatzResearch
