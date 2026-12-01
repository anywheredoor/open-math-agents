import LateForwardDescent
import Mathlib.Algebra.Order.Ring.Nat
import PowerThreeDyadicResidues

namespace CollatzResearch

theorem shortcut_iterate_plus_one_growth (j n : Nat) :
    (2 : Nat) ^ j * ((shortcut^[j]) n + 1) ≤ 3 ^ j * (n + 1) := by
  have step (m : Nat) : 2 * (shortcut m + 1) ≤ 3 * (m + 1) := by
    unfold shortcut
    split <;> omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ (2 : Nat), pow_succ (3 : Nat)]
    calc
      _ = 2 ^ j * (2 * (shortcut ((shortcut^[j]) n) + 1)) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ j * (3 * ((shortcut^[j]) n + 1)) := Nat.mul_le_mul_left _ (step _)
      _ = 3 * (2 ^ j * ((shortcut^[j]) n + 1)) := by ac_rfl
      _ ≤ 3 * (3 ^ j * (n + 1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem smaller_tail_growth {i j Z : Nat} (ordered : j ≤ i) (positive : 0 < Z) :
    (2 : Nat) ^ i * ((shortcut^[j]) (Z - 1) + 1) ≤ 3 ^ i * Z := by
  have growth := shortcut_iterate_plus_one_growth j (Z - 1)
  rw [Nat.sub_add_cancel positive] at growth
  calc
    _ = 2 ^ (i - j) * (2 ^ j * ((shortcut^[j]) (Z - 1) + 1)) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel ordered]
    _ ≤ 3 ^ (i - j) * (2 ^ j * ((shortcut^[j]) (Z - 1) + 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ 3 ^ (i - j) * (3 ^ j * Z) := Nat.mul_le_mul_left _ growth
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel ordered]

/-- A large binary factor of the upper ternary endpoint plus one forces
any matching smaller arm to run for more shortcuts than the larger arm. -/
theorem odd_nine_phase_tail_order {Y Z K u i j : Nat}
    (factor : Y + 1 = (2 : Nat) ^ (K + 1) * u) (u_pos : 0 < u)
    (separated : 3 * Z ≤ Y) (z_pos : 0 < Z) (clock : i ≤ K + 1) (ordered : j ≤ i) :
    (shortcut^[j]) (Z - 1) < (shortcut^[i]) (Y - 1) := by
  cases i with
  | zero =>
    have stop : j = 0 := by omega
    simp only [stop, Function.iterate_zero_apply]
    omega
  | succ i =>
    have larger_form : Y - 1 = 2 * (2 ^ K * u - 1) := by
      rw [pow_succ' (2 : Nat) K, Nat.mul_assoc] at factor
      omega
    have half : shortcut (Y - 1) = 2 ^ K * u - 1 := by
      rw [larger_form, shortcut, if_pos (by omega : 2 * (2 ^ K * u - 1) % 2 = 0)]
      omega
    have room : i ≤ K := by omega
    have power_split : (2 : Nat) ^ i * 2 ^ (K - i) = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le room]
    have input : (2 : Nat) ^ K * u = 2 ^ i * (2 ^ (K - i) * u) := by rw [← Nat.mul_assoc, power_split]
    have positive : 0 < (2 : Nat) ^ (K - i) * u := Nat.mul_pos (Nat.two_pow_pos _) u_pos
    have endpoint : (shortcut^[i + 1]) (Y - 1) + 1 = 3 ^ i * (2 ^ (K - i) * u) := by
      rw [Function.iterate_succ_apply, half, input, all_odd_stretch positive,
        Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) positive)]
    have larger_scale : (2 : Nat) ^ (i + 1) * ((shortcut^[i + 1]) (Y - 1) + 1) = 3 ^ i * (Y + 1) := calc
      _ = 2 ^ (i + 1) * (3 ^ i * (2 ^ (K - i) * u)) := congrArg (2 ^ (i + 1) * ·) endpoint
      _ = 3 ^ i * (2 * ((2 ^ i * 2 ^ (K - i)) * u)) := by rw [pow_succ' (2 : Nat) i]; ac_rfl
      _ = _ := by rw [power_split, factor, pow_succ' (2 : Nat) K, Nat.mul_assoc]
    have bound : (2 : Nat) ^ (i + 1) * ((shortcut^[j]) (Z - 1) + 1) <
        (2 : Nat) ^ (i + 1) * ((shortcut^[i + 1]) (Y - 1) + 1) := calc
      _ ≤ 3 ^ (i + 1) * Z := smaller_tail_growth ordered z_pos
      _ = 3 ^ i * (3 * Z) := by rw [pow_succ (3 : Nat), Nat.mul_assoc]
      _ ≤ 3 ^ i * Y := Nat.mul_le_mul_left _ separated
      _ < 3 ^ i * (Y + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos (by decide))
      _ = _ := larger_scale.symm
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left bound)

/-- Every ternary exponent admits arbitrarily large odd cofactors with
the binary precision used by the clock obstruction. -/
theorem odd_nine_phase_barrier_residue_realized {K : Nat} (precision : 3 ≤ K) (a bound : Nat) :
    ∃ u v, bound ≤ u ∧ u % 2 = 1 ∧ 0 < v ∧ (3 : Nat) ^ a * u + 1 = 2 ^ K * v := by
  obtain ⟨inverse, inverse_odd, near⟩ := three_pow_has_odd_inverse_at_dyadic_precision (a := a) precision
  let P := (2 : Nat) ^ K
  let u := P * bound + (P - 1) * inverse
  have p_pos : 0 < P := Nat.two_pow_pos _
  have p_even : 2 ∣ P := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ K)
  have u_large : bound ≤ u := (Nat.le_mul_of_pos_left bound p_pos).trans (Nat.le_add_right _ _)
  have u_odd : u % 2 = 1 := by
    have even : P % 2 = 0 := Nat.mod_eq_zero_of_dvd p_even
    have almost : (P - 1) % 2 = 1 := by omega
    have prod1 : (P * bound) % 2 = 0 := Nat.mod_eq_zero_of_dvd (p_even.trans (dvd_mul_right _ _))
    have prod2 : ((P - 1) * inverse) % 2 = 1 := by rw [Nat.mul_mod, almost, inverse_odd]
    dsimp only [u]
    rw [Nat.add_mod, prod1, prod2]
  have upper : (3 : Nat) ^ a * u + 1 ≡ (P - 1) * (3 ^ a * inverse) + 1 [MOD P] := by
    have residue : u ≡ (P - 1) * inverse [MOD P] := Nat.ModEq.modulus_mul_add
    have product := (residue.mul_left ((3 : Nat) ^ a)).add_right 1
    have same : (3 : Nat) ^ a * ((P - 1) * inverse) = (P - 1) * (3 ^ a * inverse) := by ac_rfl
    rw [same] at product
    exact product
  have wrap := (near.mul_left (P - 1)).add_right 1
  rw [Nat.mul_one, Nat.sub_add_cancel p_pos] at wrap
  have zero := Nat.modEq_zero_iff_dvd.mpr (show P ∣ P from dvd_refl _)
  obtain ⟨v, factor⟩ := Nat.modEq_zero_iff_dvd.mp (upper.trans (wrap.trans zero))
  have v_pos : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro none
    rw [none, Nat.mul_zero] at factor
    omega
  exact ⟨u, v, u_large, u_odd, v_pos, factor⟩

#print axioms odd_nine_phase_tail_order
#print axioms odd_nine_phase_barrier_residue_realized

end CollatzResearch
