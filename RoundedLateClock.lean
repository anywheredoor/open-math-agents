import RoundedShiftedGap

namespace CollatzResearch

private theorem rounded_shifted_gap_iterate_relation {a d p t : Nat}
    (above : (2 : Nat) ^ a < 3 ^ d * p) :
    roundedGapNumerator a d p t + (2 : Nat) ^ t * 3 ^ d + (3 : Nat) ^ oddSteps t p * 2 ^ a =
      (2 : Nat) ^ t * 3 ^ d * (((shortcut^[t]) p) + 1) := by
  calc
    _ = (roundedGapNumerator a d p t + (3 : Nat) ^ oddSteps t p * 2 ^ a) + (2 : Nat) ^ t * 3 ^ d := by ring
    _ = _ := by rw [rounded_gap_scaled_iterate_relation above, Nat.mul_add, Nat.mul_one]

/-- A late prefix with unspent ternary denominator must have at least
fourteen more odd shortcuts than even shortcuts if its value is at least 500. -/
theorem rounded_unexhausted_late_window_surplus {a d p t : Nat}
    (anchor : DyadicTernaryRounded a d p) (above : (2 : Nat) ^ a < 3 ^ d * p)
    (survives : ∀ i, 0 < i → i ≤ a → (2 : Nat) ^ i * 3 ^ d ≤ roundedGapNumerator a d p i)
    (clock : t ≤ a) (late : a - t ≤ 8) (majority : t ≤ 2 * oddSteps t p)
    (unspent : oddSteps t p < d) (large : 500 ≤ (shortcut^[t]) p) :
    t + 14 ≤ 2 * oddSteps t p := by
  by_contra! deficit
  let K := (3 : Nat) ^ oddSteps t p
  let D := (3 : Nat) ^ d
  let Q := (2 : Nat) ^ t * D
  let U := roundedGapNumerator a d p t + Q
  let n := (shortcut^[t]) p
  have small : U < 390 * Q := rounded_survival_shifted_gap_below anchor survives clock majority
    (by omega : 2 * oddSteps t p ≤ t + 13) (by decide)
  have ternary : 3 * K ≤ D := by
    dsimp [K, D]
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) unspent
  have binary : (2 : Nat) ^ a = 2 ^ t * 2 ^ (a - t) := by rw [← pow_add, Nat.add_sub_of_le clock]
  have last : (2 : Nat) ^ (a - t) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) late
  have anchor_part : 3 * (K * (2 : Nat) ^ a) ≤ 256 * Q := calc
    _ = 2 ^ t * ((3 * K) * 2 ^ (a - t)) := by rw [binary]; ring
    _ ≤ 2 ^ t * (D * 256) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ternary last)
    _ = _ := by dsimp only [Q]; ring
  have joined : U + K * (2 : Nat) ^ a = Q * (n + 1) := rounded_shifted_gap_iterate_relation above
  have bound : Q * (3 * (n + 1)) < Q * 1426 := calc
    _ = 3 * U + 3 * (K * 2 ^ a) := by rw [← Nat.mul_left_comm, ← joined]; ring
    _ < 3 * (390 * Q) + 3 * (K * 2 ^ a) :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left small (by decide)) _
    _ ≤ 3 * (390 * Q) + 256 * Q := Nat.add_le_add_left anchor_part _
    _ = _ := by ring
  have scalar := Nat.lt_of_mul_lt_mul_left bound
  change 500 ≤ n at large
  omega

theorem rounded_denominator_exhausted_by_terminal_clock {a d p : Nat}
    (anchor : DyadicTernaryRounded a d p) (above : (2 : Nat) ^ a < 3 ^ d * p)
    (survives : ∀ i, 0 < i → i ≤ a → (2 : Nat) ^ i * 3 ^ d ≤ roundedGapNumerator a d p i)
    (majority : a ≤ 2 * oddSteps a p) (large : 500 ≤ (shortcut^[a]) p)
    (numerator_long : 2 * d ≤ a + 15) : d ≤ oddSteps a p := by
  by_contra! unspent
  have surplus := rounded_unexhausted_late_window_surplus anchor above survives (le_refl a)
    (by omega : a - a ≤ 8) majority unspent large
  omega

/-- At the exhaustion clock, a modest surplus bounds the integer core
independently of the initial ternary denominator. -/
theorem rounded_exhaustion_core_below_of_surplus {a d p t B bound limit : Nat}
    (anchor : DyadicTernaryRounded a d p) (above : (2 : Nat) ^ a < 3 ^ d * p)
    (survives : ∀ i, 0 < i → i ≤ a → (2 : Nat) ^ i * 3 ^ d ≤ roundedGapNumerator a d p i)
    (clock : t ≤ a) (exhausted : oddSteps t p = d) (majority : t ≤ 2 * d) (surplus : 2 * d ≤ t + bound)
    (image : (shortcut^[t]) p = 2 ^ (a - t) + B) (ratio : 2 * (3 : Nat) ^ bound ≤ 2 ^ bound * limit) : B + 1 < limit := by
  let Q := (2 : Nat) ^ t * 3 ^ d
  let U := roundedGapNumerator a d p t + Q
  have small : U < limit * Q := rounded_survival_shifted_gap_below anchor survives clock
    (by rwa [exhausted]) (by rwa [exhausted]) ratio
  have binary : (2 : Nat) ^ a = 2 ^ t * 2 ^ (a - t) := by rw [← pow_add, Nat.add_sub_of_le clock]
  have joined := rounded_shifted_gap_iterate_relation (t := t) above
  rw [exhausted, image] at joined
  change U + (3 : Nat) ^ d * 2 ^ a = Q * (2 ^ (a - t) + B + 1) at joined
  have exact_core : U = Q * (B + 1) := by
    apply Nat.add_right_cancel (m := (3 : Nat) ^ d * 2 ^ a)
    calc
      _ = Q * (2 ^ (a - t) + B + 1) := joined
      _ = _ := by rw [binary]; dsimp only [Q]; ring
  rw [exact_core, Nat.mul_comm Q] at small
  exact Nat.lt_of_mul_lt_mul_right small

#print axioms rounded_unexhausted_late_window_surplus
#print axioms rounded_denominator_exhausted_by_terminal_clock
#print axioms rounded_exhaustion_core_below_of_surplus

end CollatzResearch
