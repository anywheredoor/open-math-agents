import RoundedPowerOneComparisons
import RoundedPowerOneValuation
import RoundedPowerPlusTwo
import SharperTripling

namespace CollatzResearch

def powerOneFifteenOffset : Nat → Nat
  | 0 => 5
  | 1 => 7
  | _ => 10

private theorem signed_fifteen_phase {e : Nat} (phase : e < 3) :
    (scaledShortcut 1)^[e + 2] (-7) = -(powerOneFifteenOffset e : Int) ∧
    signedShortcutOddCount 1 (e + 2) (-7) = e + 1 := by
  have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

private theorem power_three_plus_one_fifteen_native {m k e w : Nat} (phase : e < 3)
    (factor : (3 : Nat) ^ m + 15 = 2 ^ (3 * k + 3 + e) * (3 * w)) :
    (shortcut^[3 * k + 3 + e]) (3 ^ m + 1) = 3 ^ (2 * k + 2 + e) * w - powerOneFifteenOffset e := by
  let v := 3 * k + 3 + e
  let x := (3 : Nat) ^ m + 1
  have first := power_three_plus_one_earlier_lift (j := 0) (t := 1) (s := 0) (c := -7)
    (Nat.zero_le m) (by omega) factor (by decide) (by decide)
  have split : (2 : Int) ^ (v - 1) = 8 ^ k * 2 ^ (e + 2) := by
    dsimp only [v]
    rw [show 3 * k + 3 + e - 1 = 3 * k + (e + 2) by omega, pow_add, pow_mul]
    rfl
  have entry : (shortcut x : Int) = -7 + 8 ^ k * (2 ^ (e + 2) * (3 * (w : Int))) := by
    change ((shortcut^[1]) ((3 : Nat) ^ m + 1) : Int) = _
    rw [Nat.sub_zero, pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat] at first
    change ((shortcut^[1]) ((3 : Nat) ^ m + 1) : Int) = 2 ^ (v - 1) * (3 * (w : Int)) - 7 at first
    rw [first, split]
    ring
  have transport (j n : Nat) : ((shortcut^[j]) n : Int) = (scaledShortcut 1)^[j] (n : Int) := by
    simpa only [one_mul] using (iterate_scaled_nat (q := 1) (by decide) j n).symm
  have arrived : ((shortcut^[v]) x : Int) =
      (scaledShortcut 1)^[e + 2] (-7 + 2 ^ (e + 2) * (9 ^ k * (3 * (w : Int)))) := calc
    _ = ((shortcut^[e + 2 + 3 * k]) (shortcut x) : Int) := by
      rw [show v = (e + 2 + 3 * k) + 1 by dsimp [v]; omega, Function.iterate_succ_apply]
    _ = _ := by
      rw [transport, Function.iterate_add_apply, entry, scaledShortcut_three_cycle_at_seven]
      congr 1
      ring
  obtain ⟨destination, odd_count⟩ := signed_fifteen_phase phase
  have final := scaledShortcut_affine_translate 1 (e + 2) (-7) (9 ^ k * (3 * (w : Int)))
  rw [destination, odd_count] at final
  have coefficient : (3 : Int) ^ (e + 1) * (9 ^ k * (3 * (w : Int))) =
      3 ^ (2 * k + 2 + e) * w := by
    rw [show (9 : Int) ^ k = 3 ^ (2 * k) by rw [pow_mul]; rfl,
      show (3 : Int) ^ (2 * k + 2 + e) = 3 ^ (e + 1) * (3 ^ (2 * k) * 3) by
        rw [← pow_succ, ← pow_add]; congr 1; omega]
    ring
  rw [coefficient] at final
  have cast_sum : ((shortcut^[v]) x : Int) + (powerOneFifteenOffset e : Int) =
      (3 : Int) ^ (2 * k + 2 + e) * w := by rw [arrived, final]; omega
  have sum : (shortcut^[v]) x + powerOneFifteenOffset e = 3 ^ (2 * k + 2 + e) * w := by exact_mod_cast cast_sum
  change (shortcut^[v]) x = _
  omega

/-- The earlier `+5` factor sends the even-exponent candidate to the
three-cycle lift and the two earlier powers to the stated comparison values. -/
theorem power_three_plus_one_fifteen_paths {m k e w : Nat} (earlier : 2 ≤ m) (phase : e < 3)
    (w_pos : 0 < w) (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * k + 3 + e) * w) :
    (shortcut^[3 * k + 3 + e]) (3 ^ m + 1) = 3 ^ (2 * k + 2 + e) * w - powerOneFifteenOffset e ∧
    (shortcut^[3 * k + 3 + e]) (3 ^ (m - 1) + 1) = 3 ^ (3 * k + 1 + e) * w - 1 ∧
    (shortcut^[3 * k + 3 + e]) (3 ^ (m - 2) + 1) = w := by
  have power : (3 : Nat) ^ m = 3 * 3 ^ (m - 1) := calc
    _ = (3 : Nat) ^ (m - 1 + 1) := congrArg (fun n : Nat => (3 : Nat) ^ n) (by omega)
    _ = _ := pow_succ' 3 (m - 1)
  have shifted : (3 : Nat) ^ m + 15 = 2 ^ (3 * k + 3 + e) * (3 * w) := calc
    _ = 3 * (3 ^ (m - 1) + 5) := by rw [power]; ring
    _ = _ := by rw [factor]; ring
  refine ⟨power_three_plus_one_fifteen_native phase shifted, ?_⟩
  have time : 3 * k + 3 + e = (3 * k + e) + 3 := by omega
  have at_earlier := power_three_plus_one_valuation_paths (m := m - 1) (k := 3 * k + e)
    (by omega) w_pos (by rwa [← time])
  simpa only [← time, show 3 * k + e + 1 = 3 * k + 1 + e by omega,
    show m - 1 - 1 = m - 2 by omega] using at_earlier

/-- At the `+7` factor the original start follows minus one while the
preceding power follows zero. -/
theorem power_three_plus_one_seven_paths {m r w : Nat} (m_pos : 0 < m) (w_pos : 0 < w)
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (r + 4) * w) :
    (shortcut^[r + 4]) (3 ^ m + 1) = 3 ^ (r + 1) * w - 1 ∧
    (shortcut^[r + 4]) (3 ^ (m - 1) + 1) = w := by
  have native := power_three_plus_one_earlier_lift (j := 0) (t := 4) (s := 1) (c := -1)
    (Nat.zero_le m) (by omega) factor (by decide) (by decide)
  rw [Nat.sub_zero, show r + 4 - 4 = r by omega, pow_one] at native
  have left := shortcut_continues_minus_one_lift (Nat.mul_pos (by decide : 0 < 3) w_pos) native
  rw [← Nat.mul_assoc, ← pow_succ] at left
  have earlier := power_three_plus_one_earlier_lift (j := 1) (t := 3) (s := 0) (c := 0)
    m_pos (by omega) factor (by decide) (by decide)
  rw [show r + 4 - 3 = r + 1 by omega, pow_zero, one_mul, add_zero] at earlier
  have lower : (shortcut^[3]) (3 ^ (m - 1) + 1) = (2 : Nat) ^ (r + 1) * w := by exact_mod_cast earlier
  refine ⟨left, ?_⟩
  rw [show r + 4 = (r + 1) + 3 by omega, Function.iterate_add_apply, lower]
  exact shortcut_iterate_cancel_binary_factor (r + 1) w

private theorem factor_above_sixteen {n : Nat} (positive : 0 < n) (divides : 16 ∣ n) :
    ∃ r w, w % 2 = 1 ∧ n = 2 ^ (r + 4) * w := by
  obtain ⟨q, form⟩ := divides
  have q_pos : 0 < q := by
    by_contra! zero
    have zero : q = 0 := by omega
    rw [zero, Nat.mul_zero] at form
    omega
  obtain ⟨r, w, lifted, odd⟩ := power_two_odd_part q q_pos
  refine ⟨r, w, odd, ?_⟩
  rw [form, lifted, pow_add]
  ring

/-- Every positive even exponent has one of the two factorizations
that provides earlier convergent comparisons for a minimum failure. -/
theorem power_three_plus_one_even_factor {m : Nat} (m_pos : 0 < m) (even : m % 2 = 0) :
    (m % 4 = 0 ∧ ∃ r w, w % 2 = 1 ∧ (3 : Nat) ^ (m - 1) + 5 = 2 ^ (r + 4) * w) ∨
    (m % 4 = 2 ∧ ∃ r w, w % 2 = 1 ∧ (3 : Nat) ^ m + 7 = 2 ^ (r + 4) * w) := by
  by_cases zero : m % 4 = 0
  · left
    refine ⟨zero, factor_above_sixteen (n := (3 : Nat) ^ (m - 1) + 5) (Nat.succ_pos _) ?_⟩
    have exponent : 3 + 4 * ((m - 1) / 4) = m - 1 := by omega
    have period : ((3 : Nat) ^ 4) % 16 = 1 := by decide
    have residue : ((3 : Nat) ^ (m - 1)) % 16 = 11 := calc
      _ = (3 ^ 3 * ((3 : Nat) ^ 4) ^ ((m - 1) / 4)) % 16 := by rw [← pow_mul, ← pow_add, exponent]
      _ = _ := by rw [Nat.mul_mod, Nat.pow_mod ((3 : Nat) ^ 4) ((m - 1) / 4) 16, period, one_pow]; decide
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod, residue]
  · right
    have two : m % 4 = 2 := by omega
    exact ⟨two, factor_above_sixteen (n := (3 : Nat) ^ m + 7) (Nat.succ_pos _)
      (power_plus_seven_divisible_by_sixteen two)⟩

#print axioms power_three_plus_one_fifteen_paths
#print axioms power_three_plus_one_seven_paths
#print axioms power_three_plus_one_even_factor

end CollatzResearch
