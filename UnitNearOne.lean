import UnitTripling
import TernaryTriplingDescent

namespace CollatzResearch

private theorem scaled_power_bound (c k : Nat) (checked : c * 3 ^ k ≤ 4 ^ k)
    {s : Nat} (range : k ≤ s) : c * 3 ^ s ≤ 4 ^ s := by
  let j := s - k
  have decompose : s = k + j := by dsimp [j]; omega
  rw [decompose, pow_add, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul checked (Nat.pow_le_pow_left (by decide) j)

/-- The near-one dichotomy supplies a unit failure at scale at most
`195*t`. Its ternary residue is controlled unless the witness in the
multiple-of-three branch is itself nonconvergent. -/
theorem near_one_failure_has_unit_failure_with_ternary_alternative (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {r t : Nat} (positive : 0 < t) (multiple : 3 ^ r ∣ t)
    (fails : FailedTripling label (16 * t + 1)) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ≤ 195 * t ∧ FailedTripling label u ∧
      (UnitReplacementResidue (3 ^ r) u ∨
        ∃ p, 0 < p ∧ p ≤ 3 * t ∧ 3 ^ (r + 1) ∣ p ∧ label p = false) := by
  rcases near_one_failure_ternary_gain label halve odd_step positive multiple fails with
    ⟨reduced, _, divisibility⟩ | ⟨p, pp, po, p_bound, p_multiple, p_bad⟩
  · have residue : 12 * t + 1 ≡ 1 [MOD 3 ^ r] := by
      have small := (pow_dvd_pow (3 : Nat) (Nat.le_succ r)).trans divisibility
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr small).add_right 1
    exact ⟨12 * t + 1, by omega, by omega, by omega, by omega, reduced,
      Or.inl (Or.inl residue)⟩
  · cases color : label p with
    | true =>
      obtain ⟨u, up, uo, unit, size, fail, residues⟩ :=
        failed_tripling_has_unit_failure_with_residue label halve odd_step pp po ⟨color, p_bad⟩
      exact ⟨u, up, uo, unit, by omega, fail, Or.inl (residues r p_multiple)⟩
    | false =>
      obtain ⟨s, sp, so, bound, fail⟩ := false_has_failed_tripling_below_twice label halve odd_step base pp color
      obtain ⟨u, up, uo, unit, size, fail_u⟩ := failed_tripling_has_unit_failure label halve odd_step sp so fail
      exact ⟨u, up, uo, unit, by omega, fail_u, Or.inr ⟨p, pp, p_bound, p_multiple, color⟩⟩

/-- After nine exact factor replacements, even the unit replacement loss
fits strictly within the original near-one size. -/
theorem deep_near_one_failure_has_smaller_unit_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {r s a : Nat} (deep : 9 ≤ s) (positive : 0 < a) (multiple : 3 ^ r ∣ 3 ^ s * a)
    (fails : FailedTripling label (1 + 16 * 4 ^ s * a)) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u < 1 + 16 * 4 ^ s * a ∧
      u ≤ 195 * (3 ^ s * a) ∧ FailedTripling label u ∧
      (UnitReplacementResidue (3 ^ r) u ∨
        ∃ p, 0 < p ∧ p ≤ 3 * (3 ^ s * a) ∧ 3 ^ (r + 1) ∣ p ∧ label p = false) := by
  have compressed := (failed_tripling_near_one_high_part_compression label halve odd_step s a).mp fails
  have rewritten : FailedTripling label (16 * (3 ^ s * a) + 1) := by
    simpa only [Nat.mul_assoc, Nat.add_comm] using compressed
  have high_pos : 0 < (3 : Nat) ^ s * a := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  obtain ⟨u, up, uo, unit, size, fail, residue⟩ :=
    near_one_failure_has_unit_failure_with_ternary_alternative label halve odd_step base high_pos multiple rewritten
  have scale : 13 * (3 ^ s * a) ≤ 4 ^ s * a := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right a (scaled_power_bound 13 9 (by decide) deep)
  refine ⟨u, up, uo, unit, ?_, size, fail, residue⟩
  rw [Nat.mul_assoc 16]
  omega

/-- On the odd-valuation branch the transfer to smaller unit cofactors
already works after seven exact binary-to-ternary replacements. -/
theorem odd_valuation_failure_has_smaller_unit_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {s a : Nat} (deep : 7 ≤ s) (odd_a : a % 2 = 1)
    (fails : FailedTripling label (1 + 32 * 4 ^ s * a)) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u < 1 + 32 * 4 ^ s * a ∧
      u ≤ 195 * (3 ^ s * a) ∧ FailedTripling label u := by
  obtain ⟨p, pp, po, p_bound, p_fails⟩ := failed_tripling_odd_binary_valuation_descends
    label halve odd_step base s a odd_a fails
  obtain ⟨u, up, uo, unit, u_bound, u_fails⟩ := failed_tripling_has_unit_failure label halve odd_step
    pp po p_fails
  have size : u ≤ 195 * (3 ^ s * a) := by
    calc
      _ ≤ 65 * p := u_bound
      _ ≤ 65 * (3 * 3 ^ s * a) := Nat.mul_le_mul_left 65 p_bound
      _ = _ := by rw [Nat.mul_assoc 3, ← Nat.mul_assoc]
  have scale : 7 * (3 ^ s * a) ≤ 4 ^ s * a := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right a (scaled_power_bound 7 7 (by decide) deep)
  refine ⟨u, up, uo, unit, ?_, size, u_fails⟩
  rw [Nat.mul_assoc 32]
  omega

end CollatzResearch

#print axioms CollatzResearch.near_one_failure_has_unit_failure_with_ternary_alternative
#print axioms CollatzResearch.deep_near_one_failure_has_smaller_unit_failure
#print axioms CollatzResearch.odd_valuation_failure_has_smaller_unit_failure
