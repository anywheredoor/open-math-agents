import PowerOffsetDyadic
import PowerOffsetAdaptiveJoin

namespace CollatzResearch

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 1024 in
private theorem adaptive_join_cofactor_residue (k : Nat) :
    ∃ w < 4096, (3 ^ 101 * 9 ^ k * w : Nat) % 4096 = 3993 := by
  let j := 101 + 2 * k
  let a := j % 1024
  let w := (3993 * (3 : Nat) ^ (1024 - a)) % 4096
  have a_small : a < 1024 := Nat.mod_lt _ (by decide)
  have period : (3 : Nat) ^ 1024 ≡ 1 [MOD 4096] := by decide
  have r_period : (3 : Nat) ^ j ≡ 3 ^ a [MOD 4096] := by
    have form : j = a + 1024 * (j / 1024) := (Nat.mod_add_div _ _).symm
    conv_lhs => rw [form, pow_add, pow_mul]
    simpa only [one_pow, Nat.mul_one] using (period.pow (j / 1024)).mul_left (3 ^ a)
  have r_cancel : (3 : Nat) ^ a * (3993 * 3 ^ (1024 - a)) = 3993 * 3 ^ 1024 := by
    rw [Nat.mul_left_comm, ← pow_add, Nat.add_sub_of_le a_small.le]
  have raw : (3 : Nat) ^ j * w ≡ 3993 [MOD 4096] := by
    have w_period : w ≡ 3993 * 3 ^ (1024 - a) [MOD 4096] := Nat.mod_mod _ _
    have combine := r_period.mul w_period
    rw [r_cancel] at combine
    exact combine.trans (by simpa only [Nat.mul_one] using period.mul_left 3993)
  refine ⟨w, Nat.mod_lt _ (by decide), ?_⟩
  have scale : (3 : Nat) ^ 101 * 9 ^ k = 3 ^ j := by
    dsimp only [j]
    rw [pow_add, pow_mul]
    rfl
  rw [scale]
  exact raw

/-- Every additional cycle length in the adaptive join actually occurs,
at arbitrarily large exponents in the offset-two residue class. -/
theorem arbitrarily_large_power_exponents_admit_adaptive_join (k lower : Nat) :
    ∃ m ≥ lower, m % 4 = 2 ∧ ∃ w,
      (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * w ∧ (3 ^ 101 * 9 ^ k * w : Nat) % 4096 = 3993 ∧
      (shortcut^[12 + 3 * k + 160]) (3 ^ m + 2) = (shortcut^[12 + 3 * k + 160]) (3 ^ (m + 33) + 1) := by
  obtain ⟨w₀, w₀_small, w₀_residue⟩ := adaptive_join_cofactor_residue k
  let t := 160 + 3 * k
  let B := (2 : Nat) ^ t
  let K := t + 12
  have radix : (2 : Nat) ^ K = B * 4096 := by dsimp only [K, B]; rw [pow_add]; rfl
  have divides : 16 ∣ B * w₀ :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 4 ≤ t by dsimp [t]; omega)) _
  have small : B * w₀ < 2 ^ K := by rw [radix]; exact Nat.mul_lt_mul_of_pos_left w₀_small (Nat.two_pow_pos _)
  obtain ⟨m, above, m_residue, bits⟩ := exists_power_three_plus_seven_residue
    (K := K) (by dsimp [K, t]; omega) divides small lower
  let N := (3 : Nat) ^ m + 7
  let z := N / 2 ^ K
  let w := w₀ + 4096 * z
  have decomposed : N = B * w₀ + (2 : Nat) ^ K * z := by
    change N % 2 ^ K = B * w₀ at bits
    exact (Nat.mod_add_div N (2 ^ K)).symm.trans (congrArg (fun r => r + 2 ^ K * z) bits)
  have source : N = B * w := decomposed.trans (by
    rw [radix]
    change B * w₀ + (B * 4096) * z = B * (w₀ + 4096 * z)
    rw [Nat.mul_add, Nat.mul_assoc])
  have residue : (3 ^ 101 * 9 ^ k * w : Nat) % 4096 = 3993 := by
    have w_bits : w % 4096 = w₀ % 4096 := by
      change (w₀ + 4096 * z) % 4096 = w₀ % 4096
      exact Nat.add_mul_mod_self_left w₀ 4096 z
    rw [Nat.mul_mod (3 ^ 101 * 9 ^ k) w, w_bits, ← Nat.mul_mod]
    exact w₀_residue
  exact ⟨m, above, m_residue, w, source, residue,
    power_plus_two_meets_power_plus_one_thirty_three_above source residue⟩

#print axioms arbitrarily_large_power_exponents_admit_adaptive_join

end CollatzResearch
