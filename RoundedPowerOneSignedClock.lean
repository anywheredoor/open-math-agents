import RoundedPowerOneSignedDescent

namespace CollatzResearch

/-- A minus-one reference can produce a smaller candidate after the two clocks.
The displayed linear identity records its ternary residue. -/
theorem power_three_plus_one_signed_clock {m s e t d w L u : Nat}
    (m_large : 2 ≤ m) (phase : e < 3) (w_pos : 0 < w)
    (extra_pos : 0 < d) (extra : d ≤ t) (clock : t ≤ L)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1)
    (scale : (3 : Nat) ^ (3 * s + 4 + e) ≤ 2 ^ (3 * s + 6 + e + (t - d)))
    (reference : PowerOneMinusOneReference (powerOneFifteenOffset e) s t d) :
    let n := (2 : Nat) ^ (L - (t - d)) * u - 1
    0 < n ∧ n < 3 ^ m + 1 ∧ n + 1 = 2 ^ (L - (t - d)) * u ∧
      2 ^ (t - d) * (n + 1) + 1 = 3 ^ (3 * s + 4 + e) * w ∧
      (shortcut^[t + (3 * s + 6 + e)]) (3 ^ m + 1) = (shortcut^[d]) n ∧
      (shortcut^[L + (3 * s + 6 + e)]) (3 ^ (m - 1) + 1) = u := by
  let z := (3 : Nat) ^ (2 * s + 4 + e) * w
  let V := (2 : Nat) ^ (L - (t - d)) * u
  have offset_bound : powerOneFifteenOffset e ≤ 10 := by
    have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have z_power : 3 ^ 4 ≤ (3 : Nat) ^ (2 * s + 4 + e) := Nat.pow_le_pow_right (by decide) (by omega)
  have room : powerOneFifteenOffset e ≤ z :=
    offset_bound.trans ((by decide : 10 ≤ (3 : Nat) ^ 4).trans (z_power.trans (Nat.le_mul_of_pos_right _ w_pos)))
  have u_pos : 0 < u := by
    have large_power : 3 ^ 1 ≤ (3 : Nat) ^ (3 * s + 4 + e) := Nat.pow_le_pow_right (by decide) (by omega)
    have large : 2 ≤ (3 : Nat) ^ (3 * s + 4 + e) * w :=
      (by decide : 2 ≤ (3 : Nat) ^ 1).trans (large_power.trans (Nat.le_mul_of_pos_right _ w_pos))
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero, Nat.zero_add] at binary
    exact (by decide : ¬ 2 ≤ 1) (binary ▸ large)
  have combined : (3 : Nat) ^ s * z = 3 ^ (3 * s + 4 + e) * w := by
    dsimp only [z]
    rw [← Nat.mul_assoc, ← pow_add, show s + (2 * s + 4 + e) = 3 * s + 4 + e by omega]
  have time_form : L - t + d = L - (t - d) := by omega
  obtain ⟨walk, cofactor⟩ := power_one_recenter_at_minus_one room u_pos clock (combined.trans binary) reference
  rw [time_form] at walk
  rw [combined] at cofactor
  have split : t - d ≤ L := by omega
  have less := power_one_lift_below_original_power m_large split factor binary scale
  have V_large : 2 ≤ V := calc
    _ = (2 : Nat) ^ 1 := by decide
    _ ≤ 2 ^ (L - (t - d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ V := Nat.le_mul_of_pos_right _ u_pos
  have shift : V - 1 + 1 = V := Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans V_large)
  have positive : 0 < V - 1 := Nat.sub_pos_of_lt ((by decide : 1 < 2).trans_le V_large)
  have bridge : (2 : Nat) ^ (t - d) * (V - 1 + 1) + 1 = 3 ^ (3 * s + 4 + e) * w := by
    rw [shift, binary]
    dsimp only [V]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le split]
  have first_clock : 3 * (s + 1) + 3 + e = 3 * s + 6 + e := by omega
  have first_factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * (s + 1) + 3 + e) * w := first_clock ▸ factor
  obtain ⟨native, earlier, _⟩ := power_three_plus_one_fifteen_paths m_large phase w_pos first_factor
  rw [first_clock, show 2 * (s + 1) + 2 + e = 2 * s + 4 + e by omega] at native
  rw [first_clock, show 3 * (s + 1) + 1 + e = 3 * s + 4 + e by omega] at earlier
  refine ⟨positive, less, shift, bridge, ?_, ?_⟩
  · rw [Function.iterate_add_apply, native]
    exact walk
  · rw [Function.iterate_add_apply, earlier]
    exact cofactor

/-- Eliminating the earlier cofactor retains all the ternary digits supplied
by the original power. -/
theorem power_one_affine_descendant_identity {m v b delta w n : Nat}
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w)
    (bridge : (2 : Nat) ^ delta * (n + 1) + 1 = 3 ^ b * w) :
    (2 : Nat) ^ (v + delta) * (n + 1) + 2 ^ v = 3 ^ (m - 1 + b) + 5 * 3 ^ b := calc
  _ = 2 ^ v * (2 ^ delta * (n + 1) + 1) := by rw [pow_add]; ring
  _ = 2 ^ v * (3 ^ b * w) := congrArg (fun z : Nat => 2 ^ v * z) bridge
  _ = 3 ^ b * (3 ^ (m - 1) + 5) := by rw [factor]; ring
  _ = _ := by rw [pow_add]; ring

theorem power_one_affine_descendant_ternary_prefix {m v b delta w n a : Nat}
    (earlier : a ≤ m - 1) (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w)
    (bridge : (2 : Nat) ^ delta * (n + 1) + 1 = 3 ^ b * w) :
    (2 : Nat) ^ (v + delta) * (n + 1) + 2 ^ v ≡ 5 * 3 ^ b [MOD 3 ^ (a + b)] := by
  rw [power_one_affine_descendant_identity factor bridge]
  have zero : (3 : Nat) ^ (m - 1 + b) ≡ 0 [MOD 3 ^ (a + b)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ (Nat.add_le_add_right earlier b))
  simpa only [Nat.zero_add] using zero.add_right (5 * 3 ^ b)

theorem power_one_affine_descendant_fivefold_bound {m v b delta w n : Nat}
    (m_large : 2 ≤ m) (w_pos : 0 < w) (precision : 6 ≤ v)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w)
    (bridge : (2 : Nat) ^ delta * (n + 1) + 1 = 3 ^ b * w)
    (scale : 15 * (3 : Nat) ^ b ≤ 8 * 2 ^ (v + delta)) :
    5 * (n + 1) < (3 : Nat) ^ m + 1 := by
  let A := (3 : Nat) ^ (m - 1)
  let P := (2 : Nat) ^ (v + delta)
  have size : 64 ≤ A + 5 := calc
    _ = (2 : Nat) ^ 6 := by decide
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) precision
    _ ≤ 2 ^ v * w := Nat.le_mul_of_pos_right _ w_pos
    _ = _ := factor.symm
  have times_three : (3 : Nat) ^ m = 3 * A := by
    dsimp only [A]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have step : P * (n + 1) < 3 ^ b * (A + 5) := calc
    _ < P * (n + 1) + 2 ^ v := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    _ = 2 ^ v * (2 ^ delta * (n + 1) + 1) := by dsimp only [P]; rw [pow_add]; ring
    _ = 3 ^ b * (A + 5) := by rw [bridge]; change _ = 3 ^ b * (3 ^ (m - 1) + 5); rw [factor]; ring
  have compare : 8 * (A + 5) ≤ 3 * (3 * A + 1) := by omega
  have large : 3 * P * (5 * (n + 1)) < 3 * P * (3 ^ m + 1) := calc
    _ = 15 * (P * (n + 1)) := by ring
    _ < 15 * (3 ^ b * (A + 5)) := Nat.mul_lt_mul_of_pos_left step (by decide)
    _ = (15 * 3 ^ b) * (A + 5) := by ring
    _ ≤ (8 * P) * (A + 5) := Nat.mul_le_mul_right _ scale
    _ = P * (8 * (A + 5)) := by ring
    _ ≤ P * (3 * (3 * A + 1)) := Nat.mul_le_mul_left _ compare
    _ = _ := by rw [times_three]; ring
  exact Nat.lt_of_mul_lt_mul_left large

#print axioms power_three_plus_one_signed_clock
#print axioms power_one_affine_descendant_ternary_prefix
#print axioms power_one_affine_descendant_fivefold_bound

end CollatzResearch
