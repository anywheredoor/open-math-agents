import DyadicMixing

namespace CollatzResearch

theorem all_odd_stretch {k u : Nat} (positive : 0 < u) :
    (shortcut^[k]) (2 ^ k * u - 1) = 3 ^ k * u - 1 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have first : (2 : Nat) ^ (k + 1) * u - 1 = 2 * (2 ^ k * u) - 1 := by
      rw [pow_succ]
      ac_rfl
    have odd_step (v : Nat) (hv : 0 < v) : shortcut (2 * v - 1) = 3 * v - 1 := by
      have parity : (2 * v - 1) % 2 ≠ 0 := by omega
      simp only [shortcut, if_neg parity]
      omega
    rw [Function.iterate_succ_apply, first,
      odd_step _ (Nat.mul_pos (Nat.two_pow_pos k) positive),
      show 3 * (2 ^ k * u) - 1 = 2 ^ k * (3 * u) - 1 by ac_rfl,
      ih (Nat.mul_pos (by decide) positive), pow_succ, Nat.mul_assoc]

private theorem six_steps_of_sixtyfour_fifteen (t : Nat) :
    (shortcut^[6]) (64 * t + 15) = 81 * t + 20 ∧
      ∀ j ≤ 6, 64 * t + 15 ≤ (shortcut^[j]) (64 * t + 15) := by
  have first : shortcut (64 * t + 15) = 96 * t + 23 := by
    simp only [shortcut, if_neg (show (64 * t + 15) % 2 ≠ 0 by omega)]
    omega
  have second : shortcut (96 * t + 23) = 144 * t + 35 := by
    simp only [shortcut, if_neg (show (96 * t + 23) % 2 ≠ 0 by omega)]
    omega
  have third : shortcut (144 * t + 35) = 216 * t + 53 := by
    simp only [shortcut, if_neg (show (144 * t + 35) % 2 ≠ 0 by omega)]
    omega
  have fourth : shortcut (216 * t + 53) = 324 * t + 80 := by
    simp only [shortcut, if_neg (show (216 * t + 53) % 2 ≠ 0 by omega)]
    omega
  have fifth : shortcut (324 * t + 80) = 162 * t + 40 := by
    simp only [shortcut, if_pos (show (324 * t + 80) % 2 = 0 by omega)]
    omega
  have sixth : shortcut (162 * t + 40) = 81 * t + 20 := by
    simp only [shortcut, if_pos (show (162 * t + 40) % 2 = 0 by omega)]
    omega
  constructor
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      first, second, third, fourth, fifth, sixth]
  · intro j hj
    have which : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        first, second, third, fourth, fifth, sixth] <;> omega

/-- Arbitrarily long forward checks can miss an exact short comparison
with a smaller positive start. These starts are all fifteen modulo sixty-four. -/
theorem arbitrarily_late_forward_descent_with_smaller_component (H : Nat) :
    ∃ n m : Nat, 0 < m ∧ m < n ∧ n % 64 = 15 ∧ n % 6 = 3 ∧
      (shortcut^[6]) n = shortcut m ∧
      (∀ j ≤ H + 6, n ≤ (shortcut^[j]) n) := by
  let k := 54 * H + 16
  have cycle : (2 : Nat) ^ 54 ≡ 1 [MOD 81] := by decide
  have seed : (2 : Nat) ^ 16 ≡ 7 [MOD 81] := by decide
  have multiple : (2 : Nat) ^ k ≡ 7 [MOD 81] := by
    dsimp [k]
    rw [pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (cycle.pow H).mul seed
  let t := 3 * ((2 : Nat) ^ k / 81)
  have decomp : (2 : Nat) ^ k = 7 + 27 * t := by
    have rem : (2 : Nat) ^ k % 81 = 7 := multiple
    simpa only [t, rem, ← Nat.mul_assoc] using (Nat.mod_add_div ((2 : Nat) ^ k) 81).symm
  let n := 64 * t + 15
  let m := 54 * t + 13
  let y := 81 * t + 20
  obtain ⟨after_six, first_six⟩ := six_steps_of_sixtyfour_fifteen t
  have other : shortcut m = y := by
    dsimp [m, y]
    simp only [shortcut, if_neg (show (54 * t + 13) % 2 ≠ 0 by omega)]
    omega
  have y_eq : y = 2 ^ k * 3 - 1 := by dsimp [y]; rw [decomp]; omega
  refine ⟨n, m, by dsimp [m]; omega, by dsimp [n, m]; omega,
    by dsimp [n]; omega, by dsimp [n, t]; omega, after_six.trans other.symm, ?_⟩
  intro j lj
  by_cases early : j ≤ 6
  · exact first_six j early
  let i := j - 6
  have ki : i ≤ k := by dsimp [i, k]; omega
  let u := (2 : Nat) ^ (k - i) * 3
  have y_form : y = 2 ^ i * u - 1 := by
    dsimp [u]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le ki]
    exact y_eq
  have later : (shortcut^[i]) y = 3 ^ i * u - 1 := by
    rw [y_form]
    exact all_odd_stretch (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  have larger : y ≤ (shortcut^[i]) y := by
    rw [later, y_form]
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 3) i)) 1
  have position : j = i + 6 := by dsimp [i]; omega
  have endpt : (shortcut^[j]) n = (shortcut^[i]) y := by
    rw [position, Function.iterate_add_apply]
    exact congrArg (shortcut^[i]) after_six
  exact (show n ≤ y by dsimp [n, y]; omega).trans (endpt ▸ larger)

end CollatzResearch

#print axioms CollatzResearch.arbitrarily_late_forward_descent_with_smaller_component
