import PowerOneShiftedJoins
import LateForwardDescent
import PowerOneCofactorRealization
import AffineOrbitPaths

namespace CollatzResearch

/-- A comparison after the odd runs can remove an even number of binary factors
while preserving the core of the neighboring integer. -/
theorem minus_one_lift_odd_exit_meeting {h j t u : Nat} (positive : 0 < u)
    (checked : powerOneShiftedJoinCheck (2 * j) 1 0 1 t (3 ^ h * u) = true) :
    (shortcut^[t + (h + 2 * j)]) ((2 : Nat) ^ (h + 2 * j) * u - 1) =
      (shortcut^[t + h]) ((2 : Nat) ^ h * u - 1) := by
  have joined := power_one_shifted_join_sound checked
  have left : (3 : Nat) ^ (h + 2 * j) * u = 3 ^ (2 * j) * (3 ^ h * u) := by
    rw [pow_add]
    ac_rfl
  simp only [Function.iterate_add_apply, all_odd_stretch positive, left]
  simpa only [Nat.pow_zero, Nat.one_mul] using joined

theorem minus_one_lift_even_drop_data {h j u : Nat} (h_pos : 0 < h) (j_pos : 0 < j) (u_pos : 0 < u)
    (divisor : 3 ∣ (2 : Nat) ^ (h + 2 * j) * u - 1) :
    let x := (2 : Nat) ^ (h + 2 * j) * u - 1
    let y := (2 : Nat) ^ h * u - 1
    0 < y ∧ y < x ∧ 3 ∣ y ∧ y + 1 = 2 ^ h * u ∧ x + 1 = 2 ^ (2 * j) * (y + 1) := by
  let x := (2 : Nat) ^ (h + 2 * j) * u - 1
  let y := (2 : Nat) ^ h * u - 1
  have enough : 2 ≤ (2 : Nat) ^ h * u := calc
    _ = (2 : Nat) ^ 1 := by decide
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) h_pos
    _ ≤ 2 ^ h * u := Nat.le_mul_of_pos_right _ u_pos
  have y_plus : y + 1 = 2 ^ h * u := Nat.sub_add_cancel (by omega)
  have x_plus : x + 1 = 2 ^ (2 * j) * (y + 1) := by
    dsimp only [x]
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) u_pos), y_plus, pow_add]
    ac_rfl
  have grow : 2 ≤ (2 : Nat) ^ (2 * j) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 1 ≤ 2 * j)
  have less : y + 1 < x + 1 := calc
    _ < 2 * (y + 1) := by omega
    _ ≤ 2 ^ (2 * j) * (y + 1) := Nat.mul_le_mul_right _ grow
    _ = _ := x_plus.symm
  have dyadic : (2 : Nat) ^ (2 * j) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using (by decide : (2 : Nat) ^ 2 ≡ 1 [MOD 3]).pow j
  have succ_mod : x + 1 ≡ y + 1 [MOD 3] := by
    rw [x_plus]
    simpa only [Nat.one_mul] using dyadic.mul_right (y + 1)
  have same : x ≡ y [MOD 3] := Nat.ModEq.add_right_cancel' 1 succ_mod
  have y_divides : 3 ∣ y := Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr divisor))
  exact ⟨Nat.sub_pos_of_lt (by omega), Nat.lt_of_succ_lt_succ less, y_divides, y_plus, x_plus⟩

theorem minus_one_lift_odd_exit_eight {r : Nat} (residue : r % 256 = 147 ∨ r % 256 = 185) :
    powerOneShiftedJoinCheck 2 1 0 1 8 r = true := by
  change r % 2 ^ 8 = 147 ∨ r % 2 ^ 8 = 185 at residue
  rcases residue with bits | bits <;> unfold powerOneShiftedJoinCheck <;> dsimp only <;> rw [bits] <;> decide

/-- Both comparisons hold on the same cofactor class, allowing two consecutive drops. -/
theorem minus_one_lift_odd_exit_two_drops {r : Nat} (bits : r % 16384 = 9945) :
    powerOneShiftedJoinCheck 2 1 0 1 11 r = true ∧
      powerOneShiftedJoinCheck 2 1 0 1 14 (9 * r) = true := by
  have low : r % 2048 = 1753 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 16384), bits]
  have high : (9 * r) % 16384 = 7585 := by
    rw [Nat.mul_mod, bits]
  constructor
  · unfold powerOneShiftedJoinCheck
    dsimp only
    rw [show (2 : Nat) ^ 11 = 2048 by decide, low]
    decide
  · unfold powerOneShiftedJoinCheck
    dsimp only
    rw [show (2 : Nat) ^ 14 = 16384 by decide, high]
    decide

private theorem power_one_secondary_quotient_residue {v L K U : Nat} (first : 4 ≤ v)
    (clock : 3 ≤ L) (b bound : Nat) :
    ∃ m w u, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ (3 : Nat) ^ b * w = 2 ^ L * u + 1 ∧ u ≡ U [MOD 2 ^ K] := by
  let rho := 2 ^ L * U + 1
  have two_dvd : 2 ∣ (2 : Nat) ^ L := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ L)
  have rho_odd : rho % 2 = 1 := by
    dsimp only [rho]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (two_dvd.trans (dvd_mul_right _ _))]
  obtain ⟨m, w, large, phase, odd, factor, close⟩ :=
    power_one_realizes_secondary_center (rho := rho) (L := L + K) first (by omega) rho_odd b bound
  have residue : rho ≡ (3 : Nat) ^ b * w [MOD 2 ^ (L + K)] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    exact close
  have core_residue : 1 ≡ (3 : Nat) ^ b * w [MOD 2 ^ L] :=
    (Nat.ModEq.modulus_mul_add (m := 2 ^ L) (a := U) (b := 1)).symm.trans
      (residue.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_right L K)))
  have product : 1 ≤ (3 : Nat) ^ b * w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨u, quotient⟩ := (Nat.modEq_iff_dvd' product).mp core_residue
  have exact_factor : (3 : Nat) ^ b * w = 2 ^ L * u + 1 :=
    (Nat.sub_add_cancel product).symm.trans (congrArg (· + 1) quotient)
  rw [exact_factor, pow_add] at residue
  change (2 : Nat) ^ L * U + 1 ≡ 2 ^ L * u + 1 [MOD 2 ^ L * 2 ^ K] at residue
  have quotient_residue := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.two_pow_pos L))
    (Nat.ModEq.add_right_cancel' 1 residue)
  exact ⟨m, w, u, large, phase, odd, factor, exact_factor, quotient_residue.symm⟩

/-- The two-drop residue occurs at arbitrarily large exponents for each
first valuation and each sufficiently long second clock. -/
theorem power_one_lift_two_drops_realized {v L : Nat} (first : 4 ≤ v) (clock : 3 ≤ L)
    (b h bound : Nat) :
    ∃ m w u, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ (3 : Nat) ^ b * w = 2 ^ L * u + 1 ∧
      ((3 : Nat) ^ h * u) % 16384 = 9945 := by
  obtain ⟨inverse, _, congruent⟩ := three_pow_has_odd_inverse_at_dyadic_precision (a := h) (L := 14) (by decide)
  obtain ⟨m, w, u, large, phase, odd, factor, exact_factor, residue⟩ :=
    power_one_secondary_quotient_residue (K := 14) (U := inverse * 9945) first clock b bound
  have reference := congruent.mul_right 9945
  rw [Nat.mul_assoc, Nat.one_mul] at reference
  have lifts := (residue.mul_left ((3 : Nat) ^ h)).trans reference
  exact ⟨m, w, u, large, phase, odd, factor, exact_factor, lifts⟩

/-- Every dyadic refinement of the short-clock parameter is represented at
arbitrarily large exponents. -/
theorem power_one_short_lift_refinement_realized {v L K : Nat} (first : 4 ≤ v) (clock : 3 ≤ L)
    (b j bound : Nat) :
    ∃ m w u, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧
      (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧ (3 : Nat) ^ b * w = 2 ^ L * u + 1 ∧
      (9 * u) % 16384 = 9945 ∧ u / 16384 ≡ j [MOD 2 ^ K] := by
  obtain ⟨m, w, u, large, phase, odd, factor, binary, high⟩ :=
    power_one_secondary_quotient_residue (K := 14 + K) (U := 16384 * j + 1105) first clock b bound
  have small : u ≡ 1105 [MOD 16384] :=
    (high.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_right 14 K))).trans
      (Nat.ModEq.modulus_mul_add (m := 16384) (a := j) (b := 1105))
  have seed : u % 16384 = 1105 := small
  have form : 16384 * (u / 16384) + 1105 = u := by
    rw [Nat.add_comm, ← seed]
    exact Nat.mod_add_div u 16384
  rw [pow_add, ← form] at high
  have quotient := Nat.ModEq.mul_left_cancel' (by decide : (16384 : Nat) ≠ 0)
    (Nat.ModEq.add_right_cancel' 1105 high)
  exact ⟨m, w, u, large, phase, odd, factor, binary, small.mul_left 9, quotient⟩

/-- The good and failing arms of the short core have ordinary paths
to the corresponding arms of the same smaller cofactor. -/
theorem minus_one_short_core_compresses (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    label (2048 * k + 1105) = label (432 * k + 233) ∧
      label (3 * (2048 * k + 1105)) = label (3 * (432 * k + 233)) := by
  constructor
  · exact checkedPath_sound label halve odd_step (start := (2048, 1105)) (finish := (432, 233))
      (word := [.odd, .half, .odd, .half, .half, .odd, .odd, .odd, .half, .half, .inverseOdd,
        .double, .inverseOdd]) (by decide) k
  · rw [show 3 * (2048 * k + 1105) = 6144 * k + 3315 by omega,
      show 3 * (432 * k + 233) = 1296 * k + 699 by omega]
    exact checkedPath_sound label halve odd_step (start := (6144, 3315)) (finish := (1296, 699))
      (word := [.odd, .odd, .half, .half, .odd, .half, .odd, .odd, .odd, .half, .half, .inverseOdd,
        .double, .inverseOdd, .inverseOdd]) (by decide) k

#print axioms minus_one_lift_odd_exit_meeting
#print axioms minus_one_lift_even_drop_data
#print axioms minus_one_lift_odd_exit_two_drops
#print axioms power_one_lift_two_drops_realized
#print axioms power_one_short_lift_refinement_realized
#print axioms minus_one_short_core_compresses

end CollatzResearch
