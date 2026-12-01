import PowerOffsetDyadic
import PowerOffsetLowComparison

namespace CollatzResearch

/-- Each low-valuation residue with a checked join occurs at arbitrarily
large exponents in the offset-two residue class. -/
theorem arbitrarily_large_power_exponents_meet_at_low_valuation {v : Nat}
    (lower : 4 ≤ v) (upper : v ≤ 10) (bound : Nat) :
    let row := lowPowerOffsetComparison v
    ∃ m ≥ bound, m % 4 = 2 ∧ ∃ u,
      (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1) ∧
      u % 2 ^ row.mergeClock = row.mergeResidue ∧
      (shortcut^[row.mergeClock + (v + 1)]) (3 ^ m + 2) =
        (shortcut^[row.mergeClock + (v + 1)]) (3 ^ (m + row.higherExponent) + 1) := by
  let row := lowPowerOffsetComparison v
  let period := (2 : Nat) ^ row.mergeClock
  let a := (2 : Nat) ^ v * (2 * row.mergeResidue + 1)
  let K := v + 1 + row.mergeClock
  have small_r : row.mergeResidue < period := by
    have possible : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega
    rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have radix : (2 : Nat) ^ K = 2 * 2 ^ v * period := by
    dsimp only [K, period]
    rw [pow_add, pow_succ']
  have multiple : 16 ∣ a := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 lower) _
  have small : a < 2 ^ K := calc
    _ < (2 : Nat) ^ v * (2 * period) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    _ = _ := by rw [radix]; ring
  obtain ⟨m, above, residue, bits⟩ := exists_power_three_plus_seven_residue
    (K := K) (by dsimp [K]; omega) multiple small bound
  let N := (3 : Nat) ^ m + 7
  let q := N / 2 ^ K
  let u := row.mergeResidue + period * q
  have formula : N = a + (2 : Nat) ^ K * q :=
    (Nat.mod_add_div N (2 ^ K)).symm.trans (congrArg (fun x => x + (2 : Nat) ^ K * q) bits)
  have factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1) := formula.trans (by
    rw [radix]
    dsimp only [a, u]
    ring)
  have u_bits : u % 2 ^ row.mergeClock = row.mergeResidue :=
    (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt small_r)
  obtain ⟨left, right⟩ := power_offsets_after_low_valuation lower upper factor
  refine ⟨m, above, residue, u, factor, u_bits, ?_⟩
  calc
    _ = (shortcut^[row.mergeClock]) (row.nativeMultiplier * u + row.nativeConstant) := by
      rw [Function.iterate_add_apply, left]
    _ = (shortcut^[row.mergeClock]) (row.comparisonMultiplier * u + row.comparisonConstant) :=
      low_power_offset_meets_on_residue lower upper u_bits
    _ = _ := by rw [Function.iterate_add_apply, right]

#print axioms arbitrarily_large_power_exponents_meet_at_low_valuation

end CollatzResearch
