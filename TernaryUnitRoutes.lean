import UnitTripling

namespace CollatzResearch

private theorem tripling_word_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a b : Nat} {word : String} {charges : List AffineBranch}
    (checked : checkedComparisonWord (a, b) word = some ((3 * a, 3 * b), charges))
    (t : Nat) (fails : FailedTripling label (a * t + b)) :
    ∃ p ∈ charges, FailedTripling label (affineValue p t) :=
  checked_comparison_word_failure label halve odd_step checked t fails.1
    (by simpa only [affineValue, Nat.mul_add, Nat.mul_assoc] using fails.2)

/-- This route starting near five uses two smaller unit cofactors, each
shifted around one. A failure forces one of those two comparisons to fail. -/
theorem failure_five_mod_256_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (t : Nat) (fails : FailedTripling label (256 * t + 5)) :
    FailedTripling label (48 * t + 1) ∨ FailedTripling label (54 * t + 1) := by
  obtain ⟨c, member, bad⟩ := tripling_word_failure label halve odd_step
    (word := "OHHHCOOHHICODDDDIIII") (charges := [(48, 1), (54, 1)]) (by decide) t fails
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact Or.inl bad
  · exact Or.inr bad

theorem five_mod_256_failure_gains_ternary_factor (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {t r : Nat} (high : 3 ^ r ∣ t) (fails : FailedTripling label (256 * t + 5)) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < 256 * t + 5 ∧
      3 ^ (r + 1) ∣ p - 1 ∧ FailedTripling label p := by
  have lifted (d : Nat) : 3 ^ (r + 1) ∣ 3 * (d * t) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 3 (dvd_mul_of_dvd_right high d)
  rcases failure_five_mod_256_descends label halve odd_step t fails with first | second
  · refine ⟨48 * t + 1, by omega, by omega, by omega, by omega, ?_, first⟩
    rw [show 48 * t + 1 - 1 = 3 * (16 * t) by omega]
    exact lifted 16
  · refine ⟨54 * t + 1, by omega, by omega, by omega, by omega, ?_, second⟩
    rw [show 54 * t + 1 - 1 = 3 * (18 * t) by omega]
    exact lifted 18

/-- Compress either near-one witness supplied by a deep failure near five. -/
theorem deep_near_five_failure_descends_near_one (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (s a : Nat) (failed : FailedTripling label (5 + 256 * 4 ^ (s + 2) * a)) :
    FailedTripling label (1 + 48 * 3 ^ (s + 2) * a) ∨
      FailedTripling label (1 + 96 * 3 ^ (s + 2) * a) := by
  let t := 4 ^ (s + 2) * a
  have source : FailedTripling label (256 * t + 5) := by
    simpa only [t, Nat.add_comm, Nat.mul_assoc] using failed
  rcases failure_five_mod_256_descends label halve odd_step t source with first | second
  · have before : 48 * t + 1 = 1 + 16 * 4 ^ (s + 2) * (3 * a) := by
      dsimp [t]
      rw [Nat.add_comm]
      congr 1
      change (16 * 3) * (4 ^ (s + 2) * a) = 16 * 4 ^ (s + 2) * (3 * a)
      ac_rfl
    have after : 16 * 3 ^ (s + 2) * (3 * a) = 48 * 3 ^ (s + 2) * a := by
      change 16 * 3 ^ (s + 2) * (3 * a) = (16 * 3) * 3 ^ (s + 2) * a
      ac_rfl
    rw [before, failed_tripling_near_one_high_part_compression label halve odd_step, after] at first
    exact Or.inl first
  · have before : 54 * t + 1 = 1 + 16 * 4 ^ s * (54 * a) := by
      dsimp [t]
      rw [Nat.add_comm, pow_add]
      congr 1
      change 54 * (4 ^ s * 16 * a) = 16 * 4 ^ s * (54 * a)
      ac_rfl
    have after : 16 * 3 ^ s * (54 * a) = 96 * 3 ^ (s + 2) * a := by
      rw [pow_add]
      calc
        _ = (16 * 54) * (3 ^ s * a) := by ac_rfl
        _ = (96 * 9) * (3 ^ s * a) := rfl
        _ = _ := by change (96 * 9) * (3 ^ s * a) = 96 * (3 ^ s * 9) * a; ac_rfl
    rw [before, failed_tripling_near_one_high_part_compression label halve odd_step, after] at second
    exact Or.inr second

private theorem ternary_factor_of_scaled_shift {d r k x y : Nat}
    (coprime : Nat.Coprime 3 d) (relation : d * y = 3 ^ k * x) (multiple : 3 ^ r ∣ x) :
    3 ^ (r + k) ∣ y := by
  have transferred : 3 ^ k * 3 ^ r ∣ d * y := by rw [relation]; exact Nat.mul_dvd_mul_left _ multiple
  have bound : 3 ^ (r + k) ∣ d * y := by simpa only [← pow_add, Nat.add_comm] using transferred
  exact (coprime.pow_left (r + k)).dvd_of_dvd_mul_left bound

/-- In this near-one residue class the two smaller charges retain a
ternary center, either at one or at one half. -/
theorem failure_105_mod_128_ternary_descent (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {t r : Nat} (high : 3 ^ r ∣ 128 * t + 104) (fails : FailedTripling label (128 * t + 105)) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < 128 * t + 105 ∧
      (p ≡ 1 [MOD 3 ^ (r + 1)] ∨ 2 * p ≡ 1 [MOD 3 ^ (r + 1)]) ∧ FailedTripling label p := by
  obtain ⟨c, member, bad⟩ := tripling_word_failure label halve odd_step
    (word := "OHCOHHICOHODDIIDII") (charges := [(96, 79), (72, 59)]) (by decide) t fails
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have factor : 3 ^ (r + 1) ∣ 96 * t + 79 - 1 := ternary_factor_of_scaled_shift
      (d := 4) (k := 1) (by decide) (by omega) high
    have residue : 96 * t + 79 ≡ 1 [MOD 3 ^ (r + 1)] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 96 * t + 79)).mpr factor).symm
    exact ⟨96 * t + 79, by omega, by omega, by omega, by omega, Or.inl residue, bad⟩
  · have factor : 3 ^ (r + 2) ∣ 2 * (72 * t + 59) - 1 := ternary_factor_of_scaled_shift
      (d := 8) (k := 2) (by decide) (by omega) high
    have smaller := (pow_dvd_pow 3 (by omega : r + 1 ≤ r + 2)).trans factor
    have residue : 2 * (72 * t + 59) ≡ 1 [MOD 3 ^ (r + 1)] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * (72 * t + 59))).mpr smaller).symm
    exact ⟨72 * t + 59, by omega, by omega, by omega, by omega, Or.inr residue, bad⟩

end CollatzResearch

#print axioms CollatzResearch.five_mod_256_failure_gains_ternary_factor
#print axioms CollatzResearch.deep_near_five_failure_descends_near_one
#print axioms CollatzResearch.failure_105_mod_128_ternary_descent
