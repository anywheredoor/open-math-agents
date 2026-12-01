import PowerThreeDyadicResidues
import Mathlib.Tactic.NormNum

namespace CollatzResearch

private theorem three_pow_mod_sixteen_by_exponent (j : Nat) :
    ((3 : Nat) ^ j) % 16 = (3 ^ (j % 4)) % 16 := by
  have split : j % 4 + 4 * (j / 4) = j := Nat.mod_add_div j 4
  have period : ((3 : Nat) ^ 4) % 16 = 1 := by decide
  calc
    _ = (3 ^ (j % 4) * ((3 : Nat) ^ 4) ^ (j / 4)) % 16 := by rw [← pow_mul, ← pow_add, split]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod ((3 : Nat) ^ 4) (j / 4) 16, period, one_pow]
      simp only [Nat.one_mod, Nat.mul_one, Nat.mod_mod]

/-- At a fixed valuation of the earlier `+5` factor, every odd
cofactor residue is realized by arbitrarily large exponents. -/
theorem power_one_realizes_odd_cofactor {v L U : Nat} (valuation : 4 ≤ v)
    (precision : 1 ≤ L) (U_odd : U % 2 = 1) (bound : Nat) :
    ∃ m w, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ w ≡ U [MOD 2 ^ L] := by
  have U_pos : 0 < U := by omega
  let V := (2 : Nat) ^ v * U
  let R := V - 5
  have five_le : 5 ≤ V := calc
    _ ≤ (2 : Nat) ^ 4 := by decide
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) valuation
    _ ≤ V := Nat.le_mul_of_pos_right _ U_pos
  have plus : R + 5 = V := Nat.sub_add_cancel five_le
  have divisible_eight : 8 ∣ V :=
    (Nat.pow_dvd_pow 2 (by omega : 3 ≤ v)).trans (dvd_mul_right _ _)
  have R_mod : R % 8 = 3 := by
    have zero : (R + 5) % 8 = 0 := by rw [plus]; exact Nat.mod_eq_zero_of_dvd divisible_eight
    omega
  let n := v + L - 3
  have modulus : n + 3 = v + L := by dsimp [n]; omega
  obtain ⟨j, beyond, hits⟩ := three_pow_represents_dyadic_residue_above n R bound (Or.inr R_mod)
  rw [modulus] at hits
  have high : (3 : Nat) ^ j + 5 ≡ 2 ^ v * U [MOD 2 ^ (v + L)] := by
    simpa only [plus] using hits.add_right 5
  have low := high.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_right v L))
  have right_zero : (2 : Nat) ^ v * U ≡ 0 [MOD 2 ^ v] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨w, form⟩ := Nat.modEq_zero_iff_dvd.mp (low.trans right_zero)
  have cofactor_mod : w ≡ U [MOD 2 ^ L] := by
    rw [pow_add, form] at high
    exact Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos v).ne' high
  have w_odd : w % 2 = 1 := by
    have parity := cofactor_mod.of_dvd (Nat.pow_dvd_pow 2 precision)
    exact (show w % 2 = U % 2 from parity).trans U_odd
  have divisible_sixteen : 16 ∣ (3 : Nat) ^ j + 5 := by
    rw [form]
    exact (Nat.pow_dvd_pow 2 valuation).trans (dvd_mul_right _ _)
  have small_mod : ((3 : Nat) ^ j) % 16 = 11 := by
    have zero := Nat.mod_eq_zero_of_dvd divisible_sixteen
    omega
  have reduced := three_pow_mod_sixteen_by_exponent j
  rw [small_mod] at reduced
  have digit : j % 4 = 3 := by
    have cases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases cases with zero | one | two | three
    · rw [zero] at reduced; norm_num at reduced
    · rw [one] at reduced; norm_num at reduced
    · rw [two] at reduced; norm_num at reduced
    · exact three
  exact ⟨j + 1, w, by omega, by omega, w_odd, by simpa only [Nat.add_sub_cancel] using form, cofactor_mod⟩

/-- A ternary multiple of the cofactor can realize any odd center at
any prescribed dyadic precision for each fixed first valuation. -/
theorem power_one_realizes_secondary_center {v L rho : Nat} (valuation : 4 ≤ v)
    (precision : 3 ≤ L) (rho_odd : rho % 2 = 1) (a bound : Nat) :
    ∃ m w, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ (2 : Int) ^ L ∣ (3 : Int) ^ a * w - (rho : Int) := by
  obtain ⟨U, U_odd, inverse⟩ := three_pow_has_odd_inverse_at_dyadic_precision (a := a) precision
  have product_odd : (U * rho) % 2 = 1 := by rw [Nat.mul_mod, U_odd, rho_odd]
  obtain ⟨m, w, beyond, even, odd, factor, residue⟩ :=
    power_one_realizes_odd_cofactor valuation (by omega : 1 ≤ L) product_odd bound
  have reference := inverse.mul_right rho
  rw [Nat.mul_assoc, Nat.one_mul] at reference
  have target := (residue.mul_left ((3 : Nat) ^ a)).trans reference
  have divides := target.symm.dvd
  exact ⟨m, w, beyond, even, odd, factor, by push_cast at divides; exact divides⟩

theorem power_one_realizes_secondary_shadow {v L : Nat} (valuation : 4 ≤ v)
    (precision : 3 ≤ L) (a bound : Nat) :
    ∃ m w, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ (2 : Int) ^ L ∣ (3 : Int) ^ a * w - 1 :=
  power_one_realizes_secondary_center (rho := 1) valuation precision (by decide) a bound

#print axioms power_one_realizes_odd_cofactor
#print axioms power_one_realizes_secondary_center
#print axioms power_one_realizes_secondary_shadow

end CollatzResearch
