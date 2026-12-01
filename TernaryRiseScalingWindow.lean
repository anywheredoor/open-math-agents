import TernaryFloorResidueArithmetic

namespace CollatzResearch

/-- A first crossing selects a suitable point in the rise run, using
at most six rises per binary place of the partner scaling. -/
theorem exists_adaptive_rise_scaling_window {c Q z : Nat} (c_pos : 0 < c) (Q_pos : 0 < Q)
    (lo : 4 * Q < z) (hi : z ≤ 6 * Q) :
    ∃ j, 0 < j ∧ j ≤ 6 * c ∧
      4 * 2 ^ (3 * j + c) * Q < 9 ^ j * z ∧
      9 ^ j * z ≤ 5 * 2 ^ (3 * j + c) * Q := by
  let crossed (j : Nat) := 4 * 2 ^ (3 * j + c) * Q < 9 ^ j * z
  have bound : crossed (6 * c) := by
    have power : (2 : Nat) ^ (3 * (6 * c) + c) < 9 ^ (6 * c) := by
      rw [show 3 * (6 * c) + c = 19 * c by omega, pow_mul 2 19 c, pow_mul 9 6 c]
      exact Nat.pow_lt_pow_left (by decide : (2 : Nat) ^ 19 < 9 ^ 6) c_pos.ne'
    unfold crossed
    calc
      _ = (2 : Nat) ^ (3 * (6 * c) + c) * (4 * Q) := by ac_rfl
      _ < 9 ^ (6 * c) * (4 * Q) := Nat.mul_lt_mul_of_pos_right power (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ lo.le
  let exists_cross : ∃ j, crossed j := ⟨6 * c, bound⟩
  let h := Nat.find exists_cross
  have at_h : crossed h := Nat.find_spec exists_cross
  have h_cap : h ≤ 6 * c := Nat.find_min' exists_cross bound
  have not_zero : ¬crossed 0 := by
    intro false_cross
    have two : 2 ≤ (2 : Nat) ^ c := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) c_pos
    have cap := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 4 two)
    simp only [crossed, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.one_mul] at false_cross
    omega
  have h_pos : 0 < h := by
    by_contra! zero
    rw [show h = 0 by omega] at at_h
    exact not_zero at_h
  let prev := h - 1
  have prev_lt : prev < h := by dsimp only [prev]; omega
  have before : ¬crossed prev := Nat.find_min exists_cross prev_lt
  have prev_le : 9 ^ prev * z ≤ 4 * 2 ^ (3 * prev + c) * Q := Nat.le_of_not_gt before
  have change_nine : (9 : Nat) ^ h = 9 * 9 ^ prev := by
    conv_lhs => rw [show h = prev + 1 by dsimp only [prev]; omega, pow_succ']
  have change_eight : (2 : Nat) ^ (3 * h + c) = 8 * 2 ^ (3 * prev + c) := by
    conv_lhs =>
      rw [show 3 * h + c = 3 + (3 * prev + c) by dsimp only [prev]; omega, pow_add]
    rfl
  refine ⟨h, h_pos, h_cap, at_h, ?_⟩
  calc
    _ = 9 * (9 ^ prev * z) := by rw [change_nine, Nat.mul_assoc]
    _ ≤ 9 * (4 * 2 ^ (3 * prev + c) * Q) := Nat.mul_le_mul_left _ prev_le
    _ = 36 * (2 ^ (3 * prev + c) * Q) := by ring
    _ ≤ 40 * (2 ^ (3 * prev + c) * Q) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [change_eight]; ring

private theorem scaled_ternary_ratio_forces_exponent {j d v : Nat}
    (low : 4 * 3 ^ d < 9 ^ j * v) (high : 9 ^ j * v ≤ 5 * 3 ^ d) :
    2 * j ≤ d := by
  by_contra! not_enough
  let k := 2 * j - d
  have k_pos : 0 < k := by dsimp only [k]; omega
  have factored : (9 : Nat) ^ j = 3 ^ d * 3 ^ k := by
    dsimp only [k]
    rw [← pow_add, Nat.add_sub_of_le not_enough.le, pow_mul]
    rfl
  rw [factored, Nat.mul_assoc, Nat.mul_comm 4] at low
  rw [factored, Nat.mul_assoc, Nat.mul_comm 5] at high
  have lower := Nat.lt_of_mul_lt_mul_left low
  have upper := Nat.le_of_mul_le_mul_left high (Nat.pow_pos (by decide : 0 < (3 : Nat)))
  have tri : (3 : Nat) ∣ 3 ^ k * v :=
    dvd_mul_of_dvd_left (show (3 : Nat) ∣ 3 ^ k from Nat.pow_dvd_pow 3 k_pos) _
  obtain ⟨u, eq⟩ := tri
  omega

/-- The exact divisibility at the chosen window prevents running out
of ternary places before that window is reached. -/
theorem adaptive_rise_window_forces_ternary_clock {M j d z : Nat} (M_pos : 0 < M) (div : M ∣ z)
    (low : 4 * M * 3 ^ d < 9 ^ j * z) (high : 9 ^ j * z ≤ 5 * M * 3 ^ d) : 2 * j ≤ d := by
  obtain ⟨v, form⟩ := div
  rw [form, show 9 ^ j * (M * v) = M * (9 ^ j * v) by ac_rfl,
    show 4 * M * 3 ^ d = M * (4 * 3 ^ d) by ac_rfl] at low
  rw [form, show 9 ^ j * (M * v) = M * (9 ^ j * v) by ac_rfl,
    show 5 * M * 3 ^ d = M * (5 * 3 ^ d) by ac_rfl] at high
  exact scaled_ternary_ratio_forces_exponent (Nat.lt_of_mul_lt_mul_left low)
    (Nat.le_of_mul_le_mul_left high M_pos)

#print axioms exists_adaptive_rise_scaling_window
#print axioms adaptive_rise_window_forces_ternary_clock

end CollatzResearch
