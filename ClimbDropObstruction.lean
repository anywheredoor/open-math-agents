import LateForwardDescent
import Mathlib.Tactic.Ring

namespace CollatzResearch

/-- On a negative start `-d`, the signed shortcut has magnitude `negativeShortcut d`. -/
private def negativeShortcut (d : Nat) : Nat :=
  if d % 2 = 0 then d / 2 else (3 * d - 1) / 2

private theorem shadow_step {k n d : Nat} (close : 2 ^ (k + 1) ∣ n + d) :
    2 ^ k ∣ shortcut n + negativeShortcut d := by
  obtain ⟨q, eq⟩ := close
  rw [pow_succ', Nat.mul_assoc] at eq
  have parity : n % 2 = d % 2 := by omega
  by_cases even : n % 2 = 0
  · refine ⟨q, ?_⟩
    simp only [shortcut, negativeShortcut, even, ← parity, if_true]
    omega
  · refine ⟨3 * q, ?_⟩
    rw [show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ac_rfl]
    simp only [shortcut, negativeShortcut, even, ← parity, if_false]
    omega

private theorem shadow_iterate {i l n d : Nat} (close : 2 ^ (i + l) ∣ n + d) :
    2 ^ l ∣ (shortcut^[i]) n + (negativeShortcut^[i]) d := by
  induction i generalizing n d with
  | zero => simpa only [Nat.zero_add, Function.iterate_zero_apply] using close
  | succ i ih =>
    rw [Nat.succ_add] at close
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (shadow_step close)

private theorem negative_ten_cycle (i : Nat) :
    let d := (negativeShortcut^[i]) 10
    d = 10 ∨ d = 5 ∨ d = 7 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem negative_small_cycle (j d : Nat) (small : d = 1 ∨ d = 2 ∨ d = 4) :
    let e := (negativeShortcut^[j]) d
    e = 1 ∨ e = 2 ∨ e = 4 := by
  induction j with
  | zero => exact small
  | succ j ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- When `x` is sufficiently close to `-1` modulo a power of two, neither
post-climb endpoint obtained by dropping one or two factors of three meets
the original endpoint within the prescribed forward clocks. -/
theorem post_climb_drop_clock_obstruction {H x c i j : Nat} (positive : 0 < x)
    (close : 2 ^ (H + 4) ∣ x + 1) (cofactor : c = 3 ∨ c = 1) (hi : i ≤ H) (hj : j ≤ H) :
    (shortcut^[i]) (9 * x - 1) ≠ (shortcut^[j]) (c * x - 1) := by
  have source_close (k a : Nat) (hk : k ≤ H) (ha : 0 < a) :
      2 ^ (k + 4) ∣ (a * x - 1) + (a + 1) := by
    obtain ⟨q, eq⟩ := (pow_dvd_pow 2 (Nat.add_le_add_right hk 4)).trans close
    have product : 0 < a * x := Nat.mul_pos ha positive
    rw [show (a * x - 1) + (a + 1) = a * (x + 1) by rw [Nat.mul_add]; omega, eq]
    exact ⟨a * q, by ac_rfl⟩
  have left_close := shadow_iterate (source_close i 9 hi (by decide))
  have hc : 0 < c := by rcases cofactor with rfl | rfl <;> decide
  have right_close := shadow_iterate (source_close j c hj hc)
  have small : c + 1 = 1 ∨ c + 1 = 2 ∨ c + 1 = 4 := by
    rcases cofactor with rfl | rfl <;> decide
  have left_cycle := negative_ten_cycle i
  have right_cycle := negative_small_cycle j (c + 1) small
  dsimp only at left_cycle right_cycle
  change 16 ∣ (shortcut^[i]) (9 * x - 1) + (negativeShortcut^[i]) 10 at left_close
  change 16 ∣ (shortcut^[j]) (c * x - 1) + (negativeShortcut^[j]) (c + 1) at right_close
  intro meet
  rw [meet] at left_close
  omega

/-- The obstruction also applies to the original starts, allowing different
clocks on the two arms and any number of initial odd steps. -/
theorem climb_drop_clock_obstruction {H K u h i j : Nat} (positive : 0 < u)
    (close : 2 ^ (H + 6) ∣ 3 ^ K * u + 1) (drop : h = 0 ∨ h = 1)
    (hi : i ≤ H) (hj : j ≤ H) :
    (shortcut^[i]) (2 ^ (K + 2) * u - 1) ≠
      (shortcut^[j]) (2 ^ (K + h) * u - 1) := by
  let x := 3 ^ K * u
  have hx : 0 < x := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have left_end : (shortcut^[K + 2]) (2 ^ (K + 2) * u - 1) = 9 * x - 1 := by
    rw [all_odd_stretch positive, pow_add]
    congr 1
    change 3 ^ K * 9 * u = 9 * (3 ^ K * u)
    ac_rfl
  have right_end : (shortcut^[K + h]) (2 ^ (K + h) * u - 1) = 3 ^ h * x - 1 := by
    rw [all_odd_stretch positive, pow_add]
    congr 1
    dsimp [x]
    ac_rfl
  have cofactor : (3 : Nat) ^ h = 3 ∨ (3 : Nat) ^ h = 1 := by
    rcases drop with rfl | rfl <;> decide
  have h_two : h ≤ 2 := by omega
  intro meet
  have advanced := congrArg (shortcut^[K + 2]) meet
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.add_comm (K + 2) i, Function.iterate_add_apply, left_end,
    show K + 2 + j = (j + (2 - h)) + (K + h) by omega,
    Function.iterate_add_apply, right_end] at advanced
  exact post_climb_drop_clock_obstruction (H := H + 2) hx
    (by simpa only [Nat.add_assoc] using close) cofactor (by omega) (by omega) advanced

private theorem choose_odd_multiple_close_to_negative_one {a : Nat} (odd : Odd a)
    (r L : Nat) : ∃ u, r ≤ u ∧ u ≡ r [MOD 3] ∧ 2 ^ L ∣ a * u + 1 := by
  obtain ⟨b, a_odd⟩ := odd
  induction L with
  | zero => exact ⟨r, le_rfl, Nat.ModEq.refl r, by simp⟩
  | succ L ih =>
    obtain ⟨u, lower, residue, q, eq⟩ := ih
    by_cases even : q % 2 = 0
    · refine ⟨u, lower, residue, ?_⟩
      rw [pow_succ, eq]
      exact Nat.mul_dvd_mul_left _ (by omega)
    · refine ⟨u + 3 * 2 ^ L, by omega, ?_, ?_⟩
      · change u % 3 = r % 3 at residue
        change (u + 3 * 2 ^ L) % 3 = r % 3
        omega
      · have add_shift : a * (u + 3 * 2 ^ L) + 1 = a * u + 1 + 2 ^ L * (3 * a) := by
          rw [Nat.mul_add, show a * (3 * 2 ^ L) = 2 ^ L * (3 * a) by ac_rfl]
          omega
        rw [add_shift, eq, ← Nat.mul_add, pow_succ]
        exact Nat.mul_dvd_mul_left _ (by omega)

/-- A path of a specified length using ordinary shortcut edges in either direction. -/
inductive ShortcutPath : Nat → Nat → Nat → Prop where
  | zero (n : Nat) : ShortcutPath 0 n n
  | step (k start next finish : Nat) (edge : shortcut start = next ∨ shortcut next = start)
      (tail : ShortcutPath k next finish) : ShortcutPath (k + 1) start finish

theorem shortcut_path_common_future {k n m : Nat} (path : ShortcutPath k n m) :
    ∃ i j, i + j ≤ k ∧ (shortcut^[i]) n = (shortcut^[j]) m := by
  induction path with
  | zero n => exact ⟨0, 0, by simp, rfl⟩
  | step k start next finish edge tail ih =>
    obtain ⟨i, j, clocks, meet⟩ := ih
    rcases edge with forward | backward
    · refine ⟨i + 1, j, by omega, ?_⟩
      rw [Function.iterate_succ_apply, forward]
      exact meet
    · cases i with
      | zero =>
        rw [Function.iterate_zero_apply] at meet
        refine ⟨0, j + 1, by omega, ?_⟩
        rw [Function.iterate_zero_apply, Function.iterate_succ_apply', ← meet, backward]
      | succ i =>
        rw [Function.iterate_succ_apply, backward] at meet
        exact ⟨i, j, by omega, meet⟩

/-- At any prescribed climb length `K + 2` and any forward clock bound, the
two natural shortened starts can both fail to meet within that bound. Starts
in the sector `3 mod 6` with this property can be arbitrarily large. -/
theorem unbounded_climb_drop_obstructions (H K B : Nat) :
    ∃ u, B < u ∧ 1 < u ∧ u % 2 = 1 ∧ (2 ^ (K + 2) * u - 1) % 6 = 3 ∧
      ∀ h, h = 0 ∨ h = 1 →
        0 < 2 ^ (K + h) * u - 1 ∧ 2 ^ (K + h) * u - 1 < 2 ^ (K + 2) * u - 1 ∧
        (∀ i ≤ H, ∀ j ≤ H, (shortcut^[i]) (2 ^ (K + 2) * u - 1) ≠
          (shortcut^[j]) (2 ^ (K + h) * u - 1)) ∧
        ∀ k ≤ H, ¬ ShortcutPath k (2 ^ (K + 2) * u - 1) (2 ^ (K + h) * u - 1) := by
  let a := 2 ^ (K + 2)
  let r := a + 3 * (B + 1)
  have odd_coefficient : Odd ((3 : Nat) ^ K) := (show Odd (3 : Nat) from ⟨1, rfl⟩).pow
  obtain ⟨u, lower, residue, close⟩ := choose_odd_multiple_close_to_negative_one
    odd_coefficient r (H + 6)
  have even : 2 ∣ 3 ^ K * u + 1 := (pow_dvd_pow 2 (show 1 ≤ H + 6 by omega)).trans close
  have odd_u : u % 2 = 1 := by
    obtain ⟨b, hb⟩ := odd_coefficient
    rw [hb, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at even
    omega
  have a_pos : 0 < a := Nat.two_pow_pos (K + 2)
  have bounds : B < u ∧ 1 < u := by change a + 3 * (B + 1) ≤ u at lower; omega
  obtain ⟨large, one_lt⟩ := bounds
  have mod_a : u ≡ a [MOD 3] := residue.trans (by
    change (a + 3 * (B + 1)) % 3 = a % 3
    omega)
  have a_square : a * a ≡ 1 [MOD 3] := by
    dsimp [a]
    rw [← pow_add, show K + 2 + (K + 2) = 2 * (K + 2) by omega, pow_mul]
    simpa only [one_pow] using (show (2 : Nat) ^ 2 ≡ 1 [MOD 3] by decide).pow (K + 2)
  have product : (a * u) % 3 = 1 := (mod_a.mul_left a).trans a_square
  have even_product : a * u = 2 * (2 ^ (K + 1) * u) := by
    dsimp [a]
    rw [show K + 2 = (K + 1) + 1 by omega, pow_succ', Nat.mul_assoc]
  have sector : (a * u - 1) % 6 = 3 := by omega
  refine ⟨u, large, one_lt, odd_u, sector, ?_⟩
  intro h drop
  let smaller := 2 ^ (K + h) * u
  have smaller_ge : u ≤ smaller := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right u (Nat.two_pow_pos (K + h))
  have power_lt : (2 : Nat) ^ (K + h) < a := by
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have smaller_lt : smaller < a * u := Nat.mul_lt_mul_of_pos_right power_lt (by omega)
  refine ⟨by change 0 < smaller - 1; omega, by change smaller - 1 < a * u - 1; omega,
    fun i hi j hj => climb_drop_clock_obstruction (by omega) close drop hi hj, ?_⟩
  intro k hk path
  obtain ⟨i, j, clocks, meet⟩ := shortcut_path_common_future path
  exact climb_drop_clock_obstruction (by omega) close drop (by omega) (by omega) meet

private theorem nine_pow_lifts_bit (k : Nat) :
    ∃ d : Nat, Odd d ∧ 9 ^ (2 ^ k) = 1 + 2 ^ (k + 3) * d := by
  induction k with
  | zero => exact ⟨1, ⟨0, rfl⟩, by decide⟩
  | succ k ih =>
    obtain ⟨d, odd_d, eq⟩ := ih
    refine ⟨d + 2 ^ (k + 2) * d ^ 2, ?_, ?_⟩
    · obtain ⟨b, hb⟩ := odd_d
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', Nat.mul_assoc]
      exact ⟨b + 2 ^ (k + 1) * d ^ 2, by omega⟩
    · rw [pow_succ (2 : Nat) k, pow_mul, eq,
        show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ (2 : Nat) (k + 3),
        show k + 3 = (k + 2) + 1 by omega, pow_succ (2 : Nat) (k + 2)]
      ring

theorem seven_nine_pow_close (k B : Nat) :
    ∃ t, B ≤ t ∧ 2 ^ (k + 3) ∣ 7 * 9 ^ t + 1 := by
  induction k with
  | zero =>
    have seven : 7 * (9 : Nat) ^ B ≡ 7 [MOD 8] := by
      simpa only [one_pow, Nat.mul_one] using ((show (9 : Nat) ≡ 1 [MOD 8] by decide).pow B).mul_left 7
    exact ⟨B, le_rfl, by change 8 ∣ 7 * 9 ^ B + 1; change (7 * 9 ^ B) % 8 = 7 at seven; omega⟩
  | succ k ih =>
    obtain ⟨t, lower, q, eq⟩ := ih
    have power : (2 : Nat) ^ (k + 1 + 3) = 2 ^ (k + 3) * 2 := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    by_cases even : q % 2 = 0
    · exact ⟨t, lower, by rw [power, eq]; exact Nat.mul_dvd_mul_left _ (by omega)⟩
    · obtain ⟨d, odd_d, lift⟩ := nine_pow_lifts_bit k
      have shift : 7 * 9 ^ (t + 2 ^ k) + 1 = 2 ^ (k + 3) * (q + 7 * 9 ^ t * d) := by
        calc
          _ = (7 * 9 ^ t + 1) + 2 ^ (k + 3) * (7 * 9 ^ t * d) := by
            rw [pow_add, lift]
            ring
          _ = _ := by rw [eq, Nat.mul_add]
      have shifted_odd : Odd (7 * (9 : Nat) ^ t * d) :=
        ((show Odd (7 : Nat) from ⟨3, rfl⟩).mul ((show Odd (9 : Nat) from ⟨4, rfl⟩).pow)).mul odd_d
      obtain ⟨b, hb⟩ := shifted_odd
      exact ⟨t + 2 ^ k, lower.trans (Nat.le_add_right t _),
        by rw [power, shift, hb]; exact Nat.mul_dvd_mul_left _ (by omega)⟩

theorem seven_nine_pow_close_mod_243 (k B r : Nat) :
    ∃ t, B ≤ t ∧ t ≡ r [MOD 243] ∧ 2 ^ (k + 3) ∣ 7 * 9 ^ t + 1 := by
  obtain ⟨t, lower, close⟩ := seven_nine_pow_close k B
  obtain ⟨d, _, eq⟩ := nine_pow_lifts_bit k
  let v := 122 ^ k * (r + 243 - t % 243)
  let s := t + 2 ^ k * v
  have inverse : 2 ^ k * 122 ^ k ≡ 1 [MOD 243] := by
    rw [← mul_pow]
    simpa only [one_pow] using (show (2 : Nat) * 122 ≡ 1 [MOD 243] by decide).pow k
  have shift : 2 ^ k * v ≡ r + 243 - t % 243 [MOD 243] := by
    dsimp [v]
    rw [← mul_assoc]
    simpa only [one_mul] using inverse.mul_right (r + 243 - t % 243)
  have residue : s ≡ r [MOD 243] := (shift.add_left t).trans (by
    change (t + (r + 243 - t % 243)) % 243 = r % 243
    have rem_lt := Nat.mod_lt t (by decide : 0 < 243)
    have divide := Nat.mod_add_div t 243
    have sum : t + (r + 243 - t % 243) = r + 243 * (t / 243 + 1) := by omega
    rw [sum, Nat.add_mod, Nat.mul_mod]
    simp)
  have period : (9 : Nat) ^ (2 ^ k) ≡ 1 [MOD 2 ^ (k + 3)] := by
    rw [eq]
    exact (Nat.modEq_of_dvd' (by omega) (show 2 ^ (k + 3) ∣ 1 + 2 ^ (k + 3) * d - 1 from
      ⟨d, by omega⟩)).symm
  have same : (9 : Nat) ^ s ≡ 9 ^ t [MOD 2 ^ (k + 3)] := by
    dsimp [s]
    rw [pow_add (9 : Nat) t (2 ^ k * v), pow_mul (9 : Nat) (2 ^ k) v]
    simpa only [one_pow, mul_one] using (period.pow v).mul_left (9 ^ t)
  exact ⟨s, lower.trans (Nat.le_add_right _ _), residue, Nat.modEq_zero_iff_dvd.mp
    (((same.mul_left 7).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr close))⟩

theorem seven_even_climb_mod_six (t : Nat) : (2 ^ (2 * t + 2) * 7 - 1) % 6 = 3 := by
  have mod_three : ((2 : Nat) ^ (2 * t + 2) * 7) % 3 = 1 := by
    rw [show 2 * t + 2 = 2 * (t + 1) by omega, pow_mul]
    change ((2 : Nat) ^ 2) ^ (t + 1) * 7 ≡ 7 [MOD 3]
    simpa only [one_pow, Nat.one_mul] using
      (((show (2 : Nat) ^ 2 ≡ 1 [MOD 3] by decide).pow (t + 1)).mul_right 7)
  have even_product : (2 : Nat) ^ (2 * t + 2) * 7 = 2 * (2 ^ (2 * t + 1) * 7) := by
    rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ', Nat.mul_assoc]
  omega

/-- Keeping the odd part fixed at seven still gives arbitrarily long climbs
in the sector `3 mod 6` with both shortened starts outside the path bound. -/
theorem fixed_seven_climb_drop_obstructions (H B : Nat) :
    ∃ K, B ≤ K ∧ (2 ^ (K + 2) * 7 - 1) % 6 = 3 ∧
      ∀ h, h = 0 ∨ h = 1 → ∀ k ≤ H,
        ¬ ShortcutPath k (2 ^ (K + 2) * 7 - 1) (2 ^ (K + h) * 7 - 1) := by
  obtain ⟨t, lower, low⟩ := seven_nine_pow_close (H + 3) B
  have coeff : (3 : Nat) ^ (2 * t) = 9 ^ t := by rw [pow_mul]; rfl
  have close : 2 ^ (H + 6) ∣ 3 ^ (2 * t) * 7 + 1 := by
    rw [coeff, Nat.mul_comm (9 ^ t) 7]
    simpa only [Nat.add_assoc] using low
  refine ⟨2 * t, by omega, seven_even_climb_mod_six t, ?_⟩
  intro h drop k hk path
  obtain ⟨i, j, clocks, meet⟩ := shortcut_path_common_future path
  exact climb_drop_clock_obstruction (by decide) close drop (by omega) (by omega) meet

end CollatzResearch

#print axioms CollatzResearch.post_climb_drop_clock_obstruction
#print axioms CollatzResearch.climb_drop_clock_obstruction
#print axioms CollatzResearch.shortcut_path_common_future
#print axioms CollatzResearch.unbounded_climb_drop_obstructions
#print axioms CollatzResearch.fixed_seven_climb_drop_obstructions
