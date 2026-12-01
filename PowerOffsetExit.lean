import DyadicMixing
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem shortcut_three_cycle_block {u : Nat} (positive : 0 < u) :
    (shortcut^[3]) (8 * u - 5) = 9 * u - 5 := by
  have first : shortcut (8 * u - 5) = 12 * u - 7 := by
    rw [shortcut, if_neg (by omega)]
    omega
  have second : shortcut (12 * u - 7) = 18 * u - 10 := by
    rw [shortcut, if_neg (by omega)]
    omega
  have third : shortcut (18 * u - 10) = 9 * u - 5 := by
    rw [shortcut, if_pos (by omega)]
    omega
  rw [Function.iterate_succ_apply, first, Function.iterate_succ_apply, second, Function.iterate_one, third]

/-- Each three-step signed-cycle block spends three binary factors and
introduces two ternary factors in the positive lift. -/
theorem shortcut_three_cycle_lift (k u : Nat) (positive : 0 < u) :
    (shortcut^[3 * k]) (8 ^ k * u - 5) = 9 ^ k * u - 5 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have previous : 0 < 8 ^ k * u := Nat.mul_pos (Nat.pow_pos (by decide)) positive
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, Function.iterate_add_apply]
    rw [show 8 ^ (k + 1) * u = 8 * (8 ^ k * u) by rw [pow_succ]; ring]
    rw [shortcut_three_cycle_block previous]
    rw [show 9 * (8 ^ k * u) = 8 ^ k * (9 * u) by ring, ih (9 * u) (by omega), pow_succ]
    ring_nf

/-- Exact values at the shortcut where the positive lift first leaves the
signed parity pattern, according to the remaining two-adic exponent. -/
theorem shortcut_three_cycle_exit_phases {u : Nat} (size : 5 < u) (odd : u % 2 = 1) :
    shortcut (u - 5) = (u - 5) / 2 ∧
    (shortcut^[2]) (2 * u - 5) = (3 * u - 7) / 2 ∧
    (shortcut^[3]) (4 * u - 5) = (27 * u - 29) / 2 := by
  have first : shortcut (2 * u - 5) = 3 * u - 7 := by
    rw [shortcut, if_neg (by omega)]
    omega
  have second : shortcut (4 * u - 5) = 6 * u - 7 := by
    rw [shortcut, if_neg (by omega)]
    omega
  have third : shortcut (6 * u - 7) = 9 * u - 10 := by
    rw [shortcut, if_neg (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [shortcut, if_pos (by omega)]
  · rw [Function.iterate_succ_apply, first, Function.iterate_one, shortcut, if_pos (by omega)]
  · rw [Function.iterate_succ_apply, second, Function.iterate_succ_apply, third, Function.iterate_one,
      shortcut, if_neg (by omega)]
    omega

/-- A valuation of `3^m + 7` gives the exact first off-cycle value of
`3^m + 2`. The three cases correspond to that valuation modulo three. -/
theorem power_plus_two_signed_cycle_exit {m k e w : Nat} (blocks : 0 < k) (phase : e < 3)
    (odd : w % 2 = 1) (factor : (3 : Nat) ^ m + 7 = 2 ^ (3 * k + e) * w) :
    let q := 9 ^ k * w
    (shortcut^[3 * k + e + 1]) (3 ^ m + 2) =
      if e = 0 then (q - 5) / 2 else if e = 1 then (3 * q - 7) / 2 else (27 * q - 29) / 2 := by
  let q := (9 : Nat) ^ k * w
  have positive : 0 < w := by omega
  have q_odd : q % 2 = 1 := Nat.odd_iff.mp
    ((show Odd (9 : Nat) by decide).pow.mul (Nat.odd_iff.mpr odd))
  have q_size : 5 < q := by
    have bound : 9 ≤ (9 : Nat) ^ k := Nat.pow_le_pow_right (by decide : (0 : Nat) < 9) blocks
    have le_q : (9 : Nat) ^ k ≤ q := Nat.le_mul_of_pos_right _ positive
    omega
  have expanded : (3 : Nat) ^ m + 7 = 8 ^ k * (2 ^ e * w) := by
    rw [factor, pow_add, pow_mul, Nat.mul_assoc]
    rfl
  have start : (3 : Nat) ^ m + 2 = 8 ^ k * (2 ^ e * w) - 5 := calc
    _ = (3 ^ m + 7) - 5 := (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
    _ = _ := congrArg (fun n : Nat => n - 5) expanded
  have followed : (shortcut^[3 * k]) ((3 : Nat) ^ m + 2) = 2 ^ e * q - 5 := by
    rw [start, shortcut_three_cycle_lift _ _ (Nat.mul_pos (Nat.two_pow_pos _) positive)]
    dsimp only [q]
    rw [Nat.mul_left_comm]
  have step := shortcut_three_cycle_exit_phases q_size q_odd
  rw [show 3 * k + e + 1 = e + 1 + 3 * k by omega, Function.iterate_add_apply, followed]
  have values : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases values with rfl | rfl | rfl
  · dsimp only
    rw [pow_zero, Nat.one_mul, Nat.zero_add, Function.iterate_one, if_pos (rfl : (0 : Nat) = 0)]
    exact step.1
  · exact step.2.1
  · exact step.2.2

#print axioms shortcut_three_cycle_lift
#print axioms shortcut_three_cycle_exit_phases
#print axioms power_plus_two_signed_cycle_exit

end CollatzResearch
