import RoundedOddMajority
import EighthPrefixPeriodBounds

namespace CollatzResearch

def roundedGapNumerator (a d p t : Nat) : Nat :=
  (3 : Nat) ^ oddSteps t p * (3 ^ d * p - 2 ^ a) + 3 ^ d * shortcutAffineIntercept p t

private theorem rounded_gap_numerator_at_next {a d p t : Nat} :
    roundedGapNumerator a d p (t + 1) =
      if ((shortcut^[t]) p) % 2 = 0 then roundedGapNumerator a d p t
      else 3 * roundedGapNumerator a d p t + 2 ^ t * 3 ^ d := by
  by_cases even : ((shortcut^[t]) p) % 2 = 0
  · simp only [roundedGapNumerator, oddSteps, shortcutAffineIntercept, even, if_true, Nat.add_zero]
  · have odd : ((shortcut^[t]) p) % 2 = 1 := by omega
    rw [if_neg even]
    simp only [roundedGapNumerator, oddSteps, shortcutAffineIntercept, odd, pow_succ, Nat.reduceEqDiff, if_false]
    ring

theorem rounded_gap_scaled_iterate_relation {a d p t : Nat}
    (above : (2 : Nat) ^ a < 3 ^ d * p) :
    roundedGapNumerator a d p t + (3 : Nat) ^ oddSteps t p * 2 ^ a =
      (2 : Nat) ^ t * 3 ^ d * ((shortcut^[t]) p) := by
  let D := (3 : Nat) ^ d
  let K := (3 : Nat) ^ oddSteps t p
  have original : D * p - 2 ^ a + 2 ^ a = D * p := Nat.sub_add_cancel above.le
  change K * (D * p - 2 ^ a) + D * shortcutAffineIntercept p t + K * 2 ^ a = _
  calc
    _ = K * (D * p - 2 ^ a + 2 ^ a) + D * shortcutAffineIntercept p t := by ring
    _ = D * (K * p + shortcutAffineIntercept p t) := by rw [original]; ring
    _ = _ := by rw [← shortcut_affine_intercept_identity p t]; dsimp [D]; ring

private theorem rounded_survival_weighted_shifted_gap {a d p : Nat}
    (anchor : DyadicTernaryRounded a d p)
    (survives : ∀ t, 0 < t → t ≤ a → (2 : Nat) ^ t * 3 ^ d ≤ roundedGapNumerator a d p t) :
    ∀ t ≤ a, (3 : Nat) ^ (t - oddSteps t p) * (roundedGapNumerator a d p t + 2 ^ t * 3 ^ d) <
      2 * 3 ^ oddSteps t p * 4 ^ (t - oddSteps t p) * 3 ^ d := by
  let D := (3 : Nat) ^ d
  let U (t : Nat) := roundedGapNumerator a d p t + (2 : Nat) ^ t * D
  intro t clock
  induction t with
  | zero =>
    have cap : D * p < (2 : Nat) ^ a + D := anchor.1
    have D_pos : 0 < D := Nat.pow_pos (by decide)
    change (3 : Nat) ^ (0 - oddSteps 0 p) * (roundedGapNumerator a d p 0 + 2 ^ 0 * D) < _
    simp only [roundedGapNumerator, oddSteps, shortcutAffineIntercept, Nat.sub_zero, pow_zero,
      Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    change D * p - 2 ^ a + D < 2 * D
    omega
  | succ t ih =>
    let k := oddSteps t p
    let h := t - k
    have prev : (3 : Nat) ^ h * U t < 2 * 3 ^ k * 4 ^ h * D := ih (by omega)
    have odd_le : k ≤ t := odd_steps_le_shortcuts t p
    change (3 : Nat) ^ (t + 1 - oddSteps (t + 1) p) * U (t + 1) <
      2 * 3 ^ oddSteps (t + 1) p * 4 ^ (t + 1 - oddSteps (t + 1) p) * D
    by_cases even : ((shortcut^[t]) p) % 2 = 0
    · have count : oddSteps (t + 1) p = k := by simp only [oddSteps, even, Nat.add_zero]; rfl
      have half_count : t + 1 - k = h + 1 := by dsimp [h]; omega
      have live := survives (t + 1) (by omega) clock
      have same : roundedGapNumerator a d p (t + 1) = roundedGapNumerator a d p t := by
        rw [rounded_gap_numerator_at_next, if_pos even]
      rw [same, pow_succ] at live
      have binary : (2 : Nat) ^ (t + 1) * D = 2 * (2 ^ t * D) := by rw [pow_succ]; ring
      have drop : 3 * U (t + 1) ≤ 4 * U t := by
        dsimp only [U]
        rw [same, binary]
        change (2 : Nat) ^ t * 2 * D ≤ roundedGapNumerator a d p t at live
        rw [show (2 : Nat) ^ t * 2 * D = 2 * (2 ^ t * D) by ring] at live
        omega
      rw [count, half_count, pow_succ (3 : Nat) h, pow_succ (4 : Nat) h]
      calc
        _ = 3 ^ h * (3 * U (t + 1)) := by ring
        _ ≤ 3 ^ h * (4 * U t) := Nat.mul_le_mul_left _ drop
        _ = 4 * (3 ^ h * U t) := by ring
        _ < 4 * (2 * 3 ^ k * 4 ^ h * D) := Nat.mul_lt_mul_of_pos_left prev (by decide)
        _ = _ := by ring
    · have odd : ((shortcut^[t]) p) % 2 = 1 := by omega
      have count : oddSteps (t + 1) p = k + 1 := by simp only [oddSteps, odd]; rfl
      have half_count : t + 1 - (k + 1) = h := by dsimp [h]; omega
      have rise : U (t + 1) = 3 * U t := by
        dsimp only [U]
        rw [rounded_gap_numerator_at_next, if_neg even, pow_succ]
        ring
      rw [count, half_count, rise, pow_succ (3 : Nat) k]
      calc
        _ = 3 * (3 ^ h * U t) := by ring
        _ < 3 * (2 * 3 ^ k * 4 ^ h * D) := Nat.mul_lt_mul_of_pos_left prev (by decide)
        _ = _ := by ring

/-- An odd step multiplies the shifted gap by three halves. At each
surviving even step the same gap contracts by at least two thirds. -/
theorem rounded_survival_shifted_gap_bound {a d p t : Nat}
    (anchor : DyadicTernaryRounded a d p)
    (survives : ∀ i, 0 < i → i ≤ a → (2 : Nat) ^ i * 3 ^ d ≤ roundedGapNumerator a d p i)
    (clock : t ≤ a) (majority : t ≤ 2 * oddSteps t p) :
    let h := 2 * oddSteps t p - t
    (2 : Nat) ^ h * (roundedGapNumerator a d p t + 2 ^ t * 3 ^ d) < 2 * 3 ^ h * (2 ^ t * 3 ^ d) := by
  let k := oddSteps t p
  let j := t - k
  let h := 2 * k - t
  let D := (3 : Nat) ^ d
  let U := roundedGapNumerator a d p t + (2 : Nat) ^ t * D
  have at_most : k ≤ t := odd_steps_le_shortcuts t p
  have form : k = j + h := by dsimp [j, h]; omega
  have time : 2 * j + h = t := by dsimp [j, h]; omega
  have factor : (3 : Nat) ^ k = 3 ^ j * 3 ^ h := by rw [form, pow_add]
  have binary : (4 : Nat) ^ j * 2 ^ h = 2 ^ t := by
    calc
      _ = ((2 : Nat) ^ 2) ^ j * 2 ^ h := rfl
      _ = _ := by rw [← pow_mul, ← pow_add, time]
  have weighted : (3 : Nat) ^ j * U < 2 * 3 ^ k * 4 ^ j * D :=
    rounded_survival_weighted_shifted_gap anchor survives t clock
  change (2 : Nat) ^ h * U < 2 * 3 ^ h * (2 ^ t * D)
  apply Nat.lt_of_mul_lt_mul_left (a := (3 : Nat) ^ j)
  calc
    _ = 2 ^ h * (3 ^ j * U) := by ring
    _ < 2 ^ h * (2 * 3 ^ k * 4 ^ j * D) := Nat.mul_lt_mul_of_pos_left weighted (Nat.two_pow_pos _)
    _ = 3 ^ j * (2 * 3 ^ h * ((4 ^ j * 2 ^ h) * D)) := by rw [factor]; ring
    _ = _ := by rw [binary]

theorem rounded_survival_shifted_gap_below {a d p t bound limit : Nat}
    (anchor : DyadicTernaryRounded a d p)
    (survives : ∀ i, 0 < i → i ≤ a → (2 : Nat) ^ i * 3 ^ d ≤ roundedGapNumerator a d p i)
    (clock : t ≤ a) (majority : t ≤ 2 * oddSteps t p) (surplus : 2 * oddSteps t p ≤ t + bound)
    (ratio : 2 * (3 : Nat) ^ bound ≤ 2 ^ bound * limit) :
    roundedGapNumerator a d p t + (2 : Nat) ^ t * 3 ^ d < limit * (2 ^ t * 3 ^ d) := by
  let h := 2 * oddSteps t p - t
  let j := bound - h
  let Q := (2 : Nat) ^ t * 3 ^ d
  let U := roundedGapNumerator a d p t + Q
  have h_small : h ≤ bound := by dsimp [h]; omega
  have full : j + h = bound := by dsimp [j]; omega
  have initial : (2 : Nat) ^ h * U < 2 * 3 ^ h * Q :=
    rounded_survival_shifted_gap_bound anchor survives clock majority
  have smaller : (2 : Nat) ^ bound * U < (2 : Nat) ^ bound * (limit * Q) := calc
    _ = 2 ^ j * (2 ^ h * U) := by rw [← Nat.mul_assoc, ← pow_add, full]
    _ < 2 ^ j * (2 * 3 ^ h * Q) := Nat.mul_lt_mul_of_pos_left initial (Nat.two_pow_pos _)
    _ ≤ 3 ^ j * (2 * 3 ^ h * Q) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = (2 * 3 ^ bound) * Q := by rw [← full, pow_add]; ring
    _ ≤ (2 ^ bound * limit) * Q := Nat.mul_le_mul_right _ ratio
    _ = _ := by rw [Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left smaller

#print axioms rounded_survival_shifted_gap_bound
#print axioms rounded_survival_shifted_gap_below

end CollatzResearch
