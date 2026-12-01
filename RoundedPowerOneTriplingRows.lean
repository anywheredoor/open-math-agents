import RoundedPowerOneSignedClock
import RoundedPowerOneFiftyReference
import PowerOneCofactorRealization
import Mathlib.Tactic.NormNum

namespace CollatzResearch

/-- A checked reference and its residue certificate for the smaller triple. -/
def PowerOneTriplingRow (s e t d r : Nat) : Prop :=
  e < 3 ∧ 0 < d ∧ d ≤ t ∧ 5 ≤ 3 * s + 4 + e ∧
  15 * (3 : Nat) ^ (3 * s + 4 + e) ≤ 8 * 2 ^ (3 * s + 6 + e + (t - d)) ∧
  PowerOneMinusOneReference (powerOneFifteenOffset e) s t d ∧
  Nat.Coprime 243 ((2 : Nat) ^ (t - d) % 243) ∧
  ((2 : Nat) ^ (t - d) % 243) * (3 * r + 1) + 1 ≡ 0 [MOD 243]

set_option maxRecDepth 4500 in
theorem power_one_tripling_row_fifteen : PowerOneTriplingRow 3 0 8 1 37 := by
  unfold PowerOneTriplingRow PowerOneMinusOneReference
  decide

set_option maxRecDepth 4500 in
theorem power_one_tripling_row_seventeen : PowerOneTriplingRow 3 2 11 2 9 := by
  unfold PowerOneTriplingRow PowerOneMinusOneReference
  decide

set_option maxRecDepth 4500 in
theorem power_one_tripling_row_twenty_six : PowerOneTriplingRow 6 2 14 1 61 := by
  unfold PowerOneTriplingRow PowerOneMinusOneReference
  decide

set_option maxRecDepth 4500 in
theorem power_one_tripling_row_twenty_nine : PowerOneTriplingRow 7 2 17 2 15 := by
  unfold PowerOneTriplingRow PowerOneMinusOneReference
  decide

theorem power_one_tripling_row_fifty : PowerOneTriplingRow 14 2 30 3 27 := by
  unfold PowerOneTriplingRow
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, ?_, by decide, by decide⟩
  exact power_one_fifty_clock_minus_one_reference

theorem power_one_tripling_row_candidate {m s e t d r w L u : Nat}
    (row : PowerOneTriplingRow s e t d r) (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : t ≤ L)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1) :
    let n := (2 : Nat) ^ (L - (t - d)) * u - 1
    0 < n ∧ 5 * (n + 1) < 3 ^ m + 1 ∧ n + 1 = 2 ^ (L - (t - d)) * u ∧ n ≡ 3 * r [MOD 243] ∧
      (shortcut^[t + (3 * s + 6 + e)]) (3 ^ m + 1) = (shortcut^[d]) n ∧
      (shortcut^[L + (3 * s + 6 + e)]) (3 ^ (m - 1) + 1) = u := by
  obtain ⟨phase, extra_pos, extra, ternary, scale, ref, coprime, seed⟩ := row
  let n := (2 : Nat) ^ (L - (t - d)) * u - 1
  have weaker : (3 : Nat) ^ (3 * s + 4 + e) ≤ 2 ^ (3 * s + 6 + e + (t - d)) := by omega
  obtain ⟨n_pos, _, shift, bridge, walk, cofactor⟩ :=
    power_three_plus_one_signed_clock m_large phase w_pos extra_pos extra clock factor binary weaker ref
  change (2 : Nat) ^ (t - d) * (n + 1) + 1 = 3 ^ (3 * s + 4 + e) * w at bridge
  have less := power_one_affine_descendant_fivefold_bound m_large w_pos (by omega) factor bridge scale
  have zero : (2 : Nat) ^ (t - d) * (n + 1) + 1 ≡ 0 [MOD 243] := by
    rw [bridge, Nat.modEq_zero_iff_dvd]
    exact (Nat.pow_dvd_pow 3 ternary).trans (dvd_mul_right _ _)
  have reduced : (2 : Nat) ^ (t - d) ≡ (2 : Nat) ^ (t - d) % 243 [MOD 243] := by
    exact (Nat.mod_mod _ _).symm
  have same := ((reduced.mul_right (n + 1)).add_right 1).symm.trans (zero.trans seed.symm)
  have products := Nat.ModEq.add_right_cancel' 1 same
  have successors := Nat.ModEq.cancel_left_of_coprime coprime products
  exact ⟨n_pos, less, shift, Nat.ModEq.add_right_cancel' 1 successors, walk, cofactor⟩

/-- The input conditions of every checked row occur at arbitrarily large exponents. -/
theorem power_one_tripling_row_realized (s e : Nat) {L : Nat} (precision : 3 ≤ L) (bound : Nat) :
    ∃ m w u, max bound 2 ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w ∧
      (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1 := by
  obtain ⟨m, w, size, period, odd, factor, close⟩ := power_one_realizes_secondary_shadow (v := 3 * s + 6 + e)
    (by omega) precision (3 * s + 4 + e) (max bound 2)
  have positive : 0 < w := by omega
  have nonzero : 1 ≤ (3 : Nat) ^ (3 * s + 4 + e) * w := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have cast : (((3 : Nat) ^ (3 * s + 4 + e) * w - 1 : Nat) : Int) =
      (3 : Int) ^ (3 * s + 4 + e) * w - 1 := by
    rw [Nat.cast_sub nonzero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← cast] at close
  have divides : (2 : Nat) ^ L ∣ (3 : Nat) ^ (3 * s + 4 + e) * w - 1 := by exact_mod_cast close
  obtain ⟨u, centered⟩ := divides
  exact ⟨m, w, u, size, period, odd, factor,
    (Nat.sub_add_cancel nonzero).symm.trans (congrArg (· + 1) centered)⟩

#print axioms power_one_tripling_row_fifteen
#print axioms power_one_tripling_row_seventeen
#print axioms power_one_tripling_row_twenty_six
#print axioms power_one_tripling_row_twenty_nine
#print axioms power_one_tripling_row_fifty
#print axioms power_one_tripling_row_candidate
#print axioms power_one_tripling_row_realized

end CollatzResearch
