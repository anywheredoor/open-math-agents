import RoundedPowerOneEven
import PowerThreeRationalClock

namespace CollatzResearch

/-- Center at the binary factor of the earlier convergent arm. The
candidate's reference is `1/3^s-c`; the comparison reference is zero. -/
theorem power_one_recenter_at_earlier_binary_factor_with_extra_odds {c s z L t u d : Nat} {b : Int}
    (room : c ≤ z) (factor : (3 : Nat) ^ s * z = 2 ^ L * u + 1) (clock : t ≤ L)
    (reference : (scaledShortcut ((3 : Int) ^ s))^[t] (1 - (c : Int) * 3 ^ s) = 3 ^ s * b)
    (odds : signedShortcutOddCount ((3 : Int) ^ s) t (1 - (c : Int) * 3 ^ s) = s + d) :
    ((shortcut^[t]) (z - c) : Int) = 3 ^ d * (2 ^ (L - t) * (u : Int)) + b ∧
    (shortcut^[t]) (3 ^ s * z - 1) = 2 ^ (L - t) * u := by
  let P := (3 : Int) ^ s
  have P_odd : P % 2 = 1 := by
    have mod_one (j : Nat) : (3 : Int) ^ j % 2 = 1 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ, Int.mul_emod, ih]; decide
    exact mod_one s
  have P_ne_zero : P ≠ 0 := pow_ne_zero _ (by decide)
  have binary : (2 : Int) ^ t * 2 ^ (L - t) = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le clock]
  have factor_int : P * (z : Int) = 2 ^ L * (u : Int) + 1 := by
    dsimp only [P]
    exact_mod_cast factor
  have form : P * ((z - c : Nat) : Int) = (1 - (c : Int) * P) + 2 ^ t * (2 ^ (L - t) * (u : Int)) := by
    rw [Nat.cast_sub room, mul_sub, factor_int, ← mul_assoc ((2 : Int) ^ t), binary]
    ring
  have walk := scaledShortcut_affine_translate P t (1 - (c : Int) * P) (2 ^ (L - t) * (u : Int))
  change (scaledShortcut P)^[t] (1 - (c : Int) * P) = P * b at reference
  change signedShortcutOddCount P t (1 - (c : Int) * P) = s + d at odds
  rw [← form, iterate_scaled_nat P_odd, reference, odds, pow_add] at walk
  have combined : P * b + ((3 : Int) ^ s * 3 ^ d) * (2 ^ (L - t) * (u : Int)) =
      P * (3 ^ d * (2 ^ (L - t) * (u : Int)) + b) := by
    dsimp only [P]
    ring
  rw [combined] at walk
  refine ⟨mul_left_cancel₀ P_ne_zero walk, ?_⟩
  have earlier : (3 : Nat) ^ s * z - 1 = 2 ^ t * (2 ^ (L - t) * u) := by
    rw [factor, Nat.add_sub_cancel, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le clock]
  rw [earlier, shortcut_iterate_cancel_binary_factor]

theorem power_one_recenter_at_earlier_binary_factor {c s z L t u : Nat} {b : Int}
    (room : c ≤ z) (factor : (3 : Nat) ^ s * z = 2 ^ L * u + 1) (clock : t ≤ L)
    (reference : (scaledShortcut ((3 : Int) ^ s))^[t] (1 - (c : Int) * 3 ^ s) = 3 ^ s * b)
    (odds : signedShortcutOddCount ((3 : Int) ^ s) t (1 - (c : Int) * 3 ^ s) = s) :
    ((shortcut^[t]) (z - c) : Int) = 2 ^ (L - t) * (u : Int) + b ∧
    (shortcut^[t]) (3 ^ s * z - 1) = 2 ^ (L - t) * u := by
  simpa only [pow_zero, one_mul] using
    power_one_recenter_at_earlier_binary_factor_with_extra_odds (d := 0) room factor clock reference
      (by simpa only [Nat.add_zero] using odds)

/-- At a sufficiently long binary factor of the earlier arm, its core
is `u`, and the candidate is an integer lift of that same core. -/
theorem power_one_earlier_binary_factor_signed_lift {c s z L u : Nat}
    (c_pos : 0 < c) (c_small : c ≤ 10) (room : c ≤ z)
    (factor : (3 : Nat) ^ s * z = 2 ^ L * u + 1) (enough : s * (2 * s + 5) ≤ L) :
    (shortcut^[L]) (3 ^ s * z - 1) = u ∧
    ∃ t ≤ s * (2 * s + 5), ∃ b : Int, -((c : Int) * 3 ^ s) ≤ b ∧ b ≤ (c : Int) * 3 ^ s ∧
      ((shortcut^[t]) (z - c) : Int) = 2 ^ (L - t) * (u : Int) + b := by
  let B := c * (3 : Nat) ^ s
  let n := 1 - (c : Int) * 3 ^ s
  have allowed (s_pos : 0 < s) : 0 < n ∨ n % 3 ≠ 0 := by
    right
    have divisible : (3 : Int) ^ s % 3 = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s_pos.ne'
      rw [pow_succ', Int.mul_emod]
      simp
    dsimp only [n]
    rw [Int.sub_emod, Int.mul_emod, divisible, mul_zero]
    decide
  have B_int : (B : Int) = (c : Int) * 3 ^ s := by dsimp only [B]; push_cast; rfl
  have B_pos : 0 < (B : Int) := by exact_mod_cast Nat.mul_pos c_pos (Nat.pow_pos (by decide) (n := s))
  have bounds : -(B : Int) ≤ n ∧ n ≤ B := by dsimp only [n]; rw [← B_int]; omega
  have q_small : (3 : Nat) ^ s ≤ B := Nat.le_mul_of_pos_left _ c_pos
  have binary : B ≤ 2 ^ (2 * s + 4) := calc
    _ ≤ 16 * (2 ^ 2) ^ s := Nat.mul_le_mul (c_small.trans (by decide))
      (Nat.pow_le_pow_left (by decide) s)
    _ = _ := by rw [pow_add, pow_mul, Nat.mul_comm 16]; rfl
  obtain ⟨t, clock, b, lower, upper, _, lift⟩ := three_rational_bounded_signed_exhaustion
    allowed bounds.1 bounds.2 q_small binary
  have reference : (scaledShortcut ((3 : Int) ^ s))^[t] n = (3 : Int) ^ s * b := by
    simpa only [mul_zero, add_zero] using lift 0
  have sample := lift 1
  rw [mul_one, mul_add, mul_one] at sample
  have comparison := scaledShortcut_affine_translate ((3 : Int) ^ s) t n 1
  rw [mul_one, mul_one, reference] at comparison
  have power_int : (3 : Int) ^ signedShortcutOddCount ((3 : Int) ^ s) t n = 3 ^ s := by
    have same := comparison.symm.trans sample
    omega
  have power_nat : (3 : Nat) ^ signedShortcutOddCount ((3 : Int) ^ s) t n = 3 ^ s := by exact_mod_cast power_int
  have odds : signedShortcutOddCount ((3 : Int) ^ s) t n = s := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · exact (ne_of_lt (Nat.pow_lt_pow_right (by decide) before)) power_nat
    · exact (ne_of_gt (Nat.pow_lt_pow_right (by decide) after)) power_nat
  have walk := (power_one_recenter_at_earlier_binary_factor room factor (clock.trans enough) reference odds).1
  refine ⟨?_, t, clock, b, by rwa [← B_int], by rwa [← B_int], walk⟩
  rw [factor, Nat.add_sub_cancel, shortcut_iterate_cancel_binary_factor]

def PowerOneZeroReference (e s t : Nat) : Prop :=
  let q := (3 : Int) ^ s
  let ref := 1 - (powerOneFifteenOffset e : Int) * q
  (scaledShortcut q)^[t] ref = 0 ∧ signedShortcutOddCount q t ref = s

/-- When the signed reference reaches zero, the candidate joins the
previous power at the same clock, including lifts of arbitrary size. -/
theorem power_one_zero_reference_joins_shifted {e s t z : Nat}
    (room : powerOneFifteenOffset e ≤ z) (divides : (2 : Nat) ^ t ∣ (3 : Nat) ^ s * z - 1)
    (checked : PowerOneZeroReference e s t) :
    (shortcut^[t]) (z - powerOneFifteenOffset e) = (shortcut^[t]) (3 ^ s * z - 1) := by
  obtain ⟨u, factor⟩ := divides
  have z_pos : 0 < z := by
    have offset_pos : 0 < powerOneFifteenOffset e := by cases e with
      | zero => decide
      | succ e => cases e <;> simp [powerOneFifteenOffset]
    exact offset_pos.trans_le room
  have product : 0 < (3 : Nat) ^ s * z := Nat.mul_pos (Nat.pow_pos (by decide)) z_pos
  have factor : (3 : Nat) ^ s * z = 2 ^ t * u + 1 := by omega
  have ref := checked.1
  change (scaledShortcut ((3 : Int) ^ s))^[t] (1 - (powerOneFifteenOffset e : Int) * 3 ^ s) =
    (3 : Int) ^ s * 0 at ref
  obtain ⟨left, right⟩ := power_one_recenter_at_earlier_binary_factor (s := s) (b := 0) room factor (le_refl t) ref checked.2
  have left : ((shortcut^[t]) (z - powerOneFifteenOffset e) : Int) = (u : Int) := by
    simpa only [Nat.sub_self, pow_zero, one_mul, add_zero] using left
  rw [right]
  simp only [Nat.sub_self, pow_zero, Nat.one_mul]
  exact_mod_cast left

theorem power_one_fifteen_comparison_arithmetic {k e w : Nat}
    (k_pos : 0 < k) (phase : e < 3) (w_pos : 0 < w) :
    let z := (3 : Nat) ^ (2 * k + 2 + e) * w
    powerOneFifteenOffset e ≤ z ∧ 3 ^ (k - 1) * z = 3 ^ (3 * k + 1 + e) * w := by
  let z := (3 : Nat) ^ (2 * k + 2 + e) * w
  have room : powerOneFifteenOffset e ≤ z := calc
    _ ≤ 10 := by
      have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> decide
    _ ≤ (3 : Nat) ^ 4 := by decide
    _ ≤ 3 ^ (2 * k + 2 + e) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ z := Nat.le_mul_of_pos_right _ w_pos
  have scale : (3 : Nat) ^ (k - 1) * z = (3 : Nat) ^ (3 * k + 1 + e) * w := by
    dsimp only [z]
    rw [← Nat.mul_assoc, ← pow_add, show k - 1 + (2 * k + 2 + e) = 3 * k + 1 + e by omega]
  exact ⟨room, scale⟩

/-- A zero reference certifies an orbit meeting for two consecutive
power starts after their first three-cycle comparison. -/
theorem power_three_plus_one_fifteen_meets_at_zero {m k e w t : Nat}
    (m_large : 2 ≤ m) (k_pos : 0 < k) (phase : e < 3) (w_pos : 0 < w)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * k + 3 + e) * w)
    (checked : PowerOneZeroReference e (k - 1) t)
    (divides : (2 : Nat) ^ t ∣ (3 : Nat) ^ (3 * k + 1 + e) * w - 1) :
    (shortcut^[t + (3 * k + 3 + e)]) (3 ^ m + 1) =
      (shortcut^[t + (3 * k + 3 + e)]) (3 ^ (m - 1) + 1) := by
  obtain ⟨room, scale⟩ := power_one_fifteen_comparison_arithmetic k_pos phase w_pos
  obtain ⟨left, right, _⟩ := power_three_plus_one_fifteen_paths m_large phase w_pos factor
  have meet := power_one_zero_reference_joins_shifted room (by rwa [scale]) checked
  rw [scale] at meet
  simp only [Function.iterate_add_apply shortcut t (3 * k + 3 + e), left, right]
  exact meet

#print axioms power_one_recenter_at_earlier_binary_factor
#print axioms power_one_recenter_at_earlier_binary_factor_with_extra_odds
#print axioms power_one_earlier_binary_factor_signed_lift
#print axioms power_three_plus_one_fifteen_meets_at_zero

end CollatzResearch
