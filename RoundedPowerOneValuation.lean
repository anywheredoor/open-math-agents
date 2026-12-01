import LateForwardDescent

namespace CollatzResearch

theorem shortcut_iterate_cancel_binary_factor (k w : Nat) :
    (shortcut^[k]) ((2 : Nat) ^ k * w) = w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ' (2 : Nat), Nat.mul_assoc]
    have first : shortcut (2 * (2 ^ k * w)) = 2 ^ k * w := by
      simp only [shortcut, if_pos (by omega : (2 * (2 ^ k * w)) % 2 = 0)]
      omega
    rw [first, ih]

/-- A power-of-two factor of `3^m + 5` synchronizes the two adjacent
power starts at a clock where one arm has become the odd-run cofactor. -/
theorem power_three_plus_one_valuation_paths {m k w : Nat} (m_pos : 0 < m) (w_pos : 0 < w)
    (factor : (3 : Nat) ^ m + 5 = 2 ^ (k + 3) * w) :
    (shortcut^[k + 3]) (3 ^ m + 1) = 3 ^ (k + 1) * w - 1 ∧
    (shortcut^[k + 3]) (3 ^ (m - 1) + 1) = w := by
  let W := (2 : Nat) ^ (k + 1) * w
  have binary : (2 : Nat) ^ (k + 3) * w = 4 * W := by
    dsimp only [W]
    rw [show k + 3 = 2 + (k + 1) by omega, pow_add, Nat.mul_assoc]
    rfl
  have scaled : (3 : Nat) ^ m + 5 = 4 * W := factor.trans binary
  have W_pos : 0 < W := Nat.mul_pos (Nat.two_pow_pos _) w_pos
  have at_source : (3 : Nat) ^ m + 1 = 4 * (W - 1) := by omega
  have square : (shortcut^[2]) (3 ^ m + 1) = W - 1 := by
    rw [at_source]
    simpa using shortcut_iterate_cancel_binary_factor 2 (W - 1)
  have m_lower : (3 : Nat) ^ m = 3 * 3 ^ (m - 1) := by
    calc
      _ = 3 ^ (m - 1 + 1) := congrArg (fun i : Nat => (3 : Nat) ^ i) (by omega)
      _ = _ := pow_succ' 3 (m - 1)
  let V := (3 : Nat) ^ (m - 1) + 1
  have relation : 3 * V + 2 = 4 * W := by
    dsimp only [V]
    rw [m_lower] at scaled
    omega
  have first_lower : shortcut V = V / 2 := by
    simp only [shortcut, if_pos (by omega : V % 2 = 0)]
  have second_lower : shortcut (V / 2) = W := by
    simp only [shortcut, if_neg (by omega : V / 2 % 2 ≠ 0)]
    omega
  have square_lower : (shortcut^[2]) V = W := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first_lower, second_lower]
  constructor
  · rw [show k + 3 = (k + 1) + 2 by omega, Function.iterate_add_apply, square]
    exact all_odd_stretch w_pos
  · change (shortcut^[k + 3]) V = w
    rw [show k + 3 = (k + 1) + 2 by omega, Function.iterate_add_apply, square_lower]
    exact shortcut_iterate_cancel_binary_factor (k + 1) w

#print axioms power_three_plus_one_valuation_paths

end CollatzResearch
