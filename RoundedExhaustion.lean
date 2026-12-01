import RoundedOddMajority
import RoundedGapLifts
import EighthPrefixPeriodBounds

namespace CollatzResearch

/-- A shortcut odd count attains every value below its count at a given clock. -/
theorem shortcut_attains_odd_count {p d bound : Nat} (enough : d ≤ oddSteps bound p) :
    ∃ t ≤ bound, oddSteps t p = d := by
  induction bound with
  | zero =>
    have zero : d = 0 := by simpa [oddSteps] using enough
    exact ⟨0, Nat.le_refl _, zero.symm⟩
  | succ bound ih =>
    by_cases already : d ≤ oddSteps bound p
    · obtain ⟨t, before, count⟩ := ih already
      exact ⟨t, before.trans (Nat.le_succ _), count⟩
    · refine ⟨bound + 1, Nat.le_refl _, ?_⟩
      change d ≤ oddSteps bound p + (shortcut^[bound]) p % 2 at enough
      change oddSteps bound p + (shortcut^[bound]) p % 2 = d
      omega

/-- At the exact exhaustion clock, the original numerator contributes a
power of two and the positive integer core is bounded in terms of the denominator. -/
theorem rounded_exhaustion_core {a d p t : Nat} (anchor : DyadicTernaryRounded a d p)
    (above : (2 : Nat) ^ a < 3 ^ d * p) (clock : t ≤ a) (exhausted : oddSteps t p = d) :
    ∃ B, 0 < B ∧ (shortcut^[t]) p = 2 ^ (a - t) + B ∧ (2 : Nat) ^ d * (B + 1) < 2 * 3 ^ d := by
  let D := (3 : Nat) ^ d
  let g := D * p - (2 : Nat) ^ a
  let n := (shortcut^[t]) p
  let E := (2 : Nat) ^ t
  let A := (2 : Nat) ^ (a - t)
  let Q := (2 : Nat) ^ (t - d)
  have used : d ≤ t := exhausted ▸ odd_steps_le_shortcuts t p
  have above : (2 : Nat) ^ a < D * p := above
  have cap : D * p < 2 ^ a + D := anchor.1
  have g_pos : 0 < g := Nat.sub_pos_of_lt above
  have g_cap : g < D := by dsimp only [g]; omega
  have start : D * p = 2 ^ a + g := by dsimp only [g]; omega
  have binary : E * A = 2 ^ a := by dsimp [E, A]; rw [← pow_add, Nat.add_sub_of_le clock]
  have split : (2 : Nat) ^ d * Q = E := by dsimp [Q, E]; rw [← pow_add, Nat.add_sub_of_le used]
  have image : E * n = E * A + g + shortcutAffineIntercept p t := by
    have affine := shortcut_affine_intercept_identity p t
    rw [exhausted] at affine
    change E * n = D * p + shortcutAffineIntercept p t at affine
    rw [start, ← binary] at affine
    exact affine
  have ahead : A < n := Nat.lt_of_mul_lt_mul_left (a := E) (by omega)
  let B := n - A
  have offset : n = A + B := by dsimp only [B]; omega
  refine ⟨B, Nat.sub_pos_of_lt ahead, offset, ?_⟩
  have envelope := shortcut_shifted_envelope t p
  rw [exhausted] at envelope
  change E * (n + 1) ≤ D * (p + Q) at envelope
  rw [offset, Nat.add_assoc, Nat.mul_add, Nat.mul_add D, start, ← binary] at envelope
  have width : E * (B + 1) ≤ g + D * Q := by omega
  have small : g < D * Q :=
    g_cap.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have twice : E * (B + 1) < Q * (2 * D) := by
    calc
      _ ≤ g + D * Q := width
      _ < D * Q + D * Q := Nat.add_lt_add_right small _
      _ = _ := by ring
  rw [← split, Nat.mul_assoc (2 ^ d) Q, Nat.mul_left_comm (2 ^ d) Q] at twice
  exact Nat.lt_of_mul_lt_mul_left twice

theorem rounded_exhaustion_core_by_twice_denominator {a d p : Nat} (d_pos : 0 < d)
    (anchor : DyadicTernaryRounded a d p) (above : (2 : Nat) ^ a < 3 ^ d * p)
    (clock : 2 * d - 1 ≤ a)
    (majority : ∀ t, 0 < t → t ≤ a → t < 2 * oddSteps t p) :
    ∃ t B, t ≤ 2 * d - 1 ∧ oddSteps t p = d ∧ 0 < B ∧
      (shortcut^[t]) p = 2 ^ (a - t) + B ∧ (2 : Nat) ^ d * (B + 1) < 2 * 3 ^ d := by
  have count := majority (2 * d - 1) (by omega) clock
  have reaches : d ≤ oddSteps (2 * d - 1) p := by omega
  obtain ⟨t, cutoff, exhausted⟩ := shortcut_attains_odd_count reaches
  obtain ⟨B, positive, image, small⟩ := rounded_exhaustion_core anchor above (cutoff.trans clock) exhausted
  exact ⟨t, B, cutoff, exhausted, positive, image, small⟩

/-- A convergent integer core transfers its hitting clock to the lifted
orbit. The remaining binary exponent is carried by the one-two cycle. -/
theorem rounded_exhaustion_tail_reaches_power {a t p B u : Nat} (clock : t + u ≤ a)
    (image : (shortcut^[t]) p = 2 ^ (a - t) + B)
    (core : (shortcut^[u]) B = 1) :
    (∃ m, (shortcut^[a]) p = 3 ^ m + 1) ∨ (∃ m, (shortcut^[a]) p = 3 ^ m + 2) := by
  let s := oddSteps u B
  have binary : (2 : Nat) ^ (a - t) = 2 ^ u * 2 ^ (a - (t + u)) := by
    rw [← pow_add, show u + (a - (t + u)) = a - t by omega]
  have reaches : (shortcut^[t + u]) p = 3 ^ s * 2 ^ (a - (t + u)) + 1 := by
    calc
      _ = (shortcut^[u]) ((shortcut^[t]) p) := by
        rw [Nat.add_comm t u, Function.iterate_add_apply]
      _ = (shortcut^[u]) (B + 2 ^ u * 2 ^ (a - (t + u))) := by
        rw [image, binary, Nat.add_comm]
      _ = _ := by
        rw [(shortcut_translate_odd_count u B (2 ^ (a - (t + u)))).2, core, Nat.add_comm]
  have terminal := rounded_positive_lift_reaches_power clock reaches
  have parity : (a - (t + u)) % 2 = 0 ∨ (a - (t + u)) % 2 = 1 := by omega
  rcases parity with even | odd
  · exact Or.inl ⟨_, by simpa only [even, Nat.add_zero] using terminal⟩
  · exact Or.inr ⟨_, by simpa only [odd] using terminal⟩

theorem rounded_exhaustion_core_below_three_eighty_nine {d B : Nat} (budget : d ≤ 13)
    (bound : (2 : Nat) ^ d * (B + 1) < 2 * 3 ^ d) : B < 389 := by
  let j := 13 - d
  have form : d + j = 13 := Nat.add_sub_of_le budget
  have scales : (2 : Nat) ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) _
  have high : (2 : Nat) ^ 13 * (B + 1) < 2 * 3 ^ 13 := by
    calc
      _ = 2 ^ j * (2 ^ d * (B + 1)) := by rw [← Nat.mul_assoc, ← pow_add, Nat.add_comm j d, form]
      _ < 2 ^ j * (2 * 3 ^ d) := Nat.mul_lt_mul_of_pos_left bound (Nat.two_pow_pos _)
      _ ≤ 3 ^ j * (2 * 3 ^ d) := Nat.mul_le_mul_right _ scales
      _ = _ := by
        rw [Nat.mul_left_comm (3 ^ j) 2, ← pow_add, Nat.add_comm j d, form]
  have impossible : (2 : Nat) ^ 13 * 390 ≥ 2 * 3 ^ 13 := by decide
  by_contra! too_large
  exact (Nat.not_lt_of_ge (impossible.trans (Nat.mul_le_mul_left _ (by omega : 390 ≤ B + 1)))) high

#print axioms rounded_exhaustion_core_by_twice_denominator
#print axioms rounded_exhaustion_tail_reaches_power
#print axioms rounded_exhaustion_core_below_three_eighty_nine

end CollatzResearch
