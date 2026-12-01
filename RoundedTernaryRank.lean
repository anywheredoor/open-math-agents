import RoundedTernaryArithmetic
import NegativeShadowDescent
import TernaryFloorBeforeConsecutiveOdds

namespace CollatzResearch

private theorem exists_rounded_minimum (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) (failure : ∃ n, 0 < n ∧ label n = false) :
    ∃ a d p, 0 < p ∧ DyadicTernaryRounded a d p ∧ label p = false ∧
      (∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → label n = true) ∧
      (∀ b n, b < a → 0 < n → DyadicTernaryRounded b d n → label n = true) := by
  classical
  let bad (d a : Nat) := ∃ n, 0 < n ∧ DyadicTernaryRounded a d n ∧ label n = false
  have exists_rank : ∃ d, ∃ a, bad d a := by
    obtain ⟨a, c, positive, _, bad_floor, _⟩ := ternary_cone_minimum_reverse label halve odd_step base failure
    exact ⟨c + 1, a, dyadicTernaryFloor a (c + 1), positive, ternary_floor_is_rounded a _, bad_floor⟩
  let d := Nat.find exists_rank
  have exists_clock : ∃ a, bad d a := Nat.find_spec exists_rank
  let a := Nat.find exists_clock
  obtain ⟨p, positive, rounded, p_bad⟩ := Nat.find_spec exists_clock
  change DyadicTernaryRounded a d p at rounded
  have smaller {b e n : Nat} (before : e < d) (pos : 0 < n) (band : DyadicTernaryRounded b e n) :
      label n = true := by
    cases color : label n with
    | false => exact False.elim (Nat.find_min exists_rank before ⟨b, n, pos, band, color⟩)
    | true => rfl
  have earlier {b n : Nat} (before : b < a) (pos : 0 < n) (band : DyadicTernaryRounded b d n) :
      label n = true := by
    cases color : label n with
    | false => exact False.elim (Nat.find_min exists_clock before ⟨n, pos, band, color⟩)
    | true => rfl
  exact ⟨a, d, p, positive, rounded, p_bad, fun _ _ _ h pos band => smaller h pos band,
    fun _ _ h pos band => earlier h pos band⟩

/-- Minimizing over both roundings forces a failing ceiling start with
two successive odd values and a true predecessor of the second value. -/
theorem rounded_ternary_minimum_ceiling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) (failure : ∃ n, 0 < n ∧ label n = false) :
    ∃ a d p, 2 ≤ a ∧ 0 < d ∧ DyadicTernaryRounded a d p ∧ p % 4 = 3 ∧ label p = false ∧
      2 ^ a + (3 : Nat) ^ (d - 1) ≤ 3 ^ d * p ∧
      p = dyadicTernaryFloor a d + 1 ∧ label (p - 1) = true ∧
      DyadicTernaryRounded (a - 1) (d - 1) (shortcut p - 1) ∧ label (shortcut p - 1) = true ∧
      (∀ j, 0 < j → 0 < p / 2 ^ j → label (p / 2 ^ j) = true) ∧
      (∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → label n = true) ∧
      (∀ b n, b < a → 0 < n → DyadicTernaryRounded b d n → label n = true) := by
  obtain ⟨a, d, p, positive, rounded, p_bad, lower_rank, lower_numerator⟩ :=
    exists_rounded_minimum label halve odd_step base failure
  have smaller {b e n : Nat} (before : e < d) (pos : 0 < n) (band : DyadicTernaryRounded b e n) :
      label n = true := lower_rank b e n before pos band
  have earlier {b n : Nat} (before : b < a) (pos : 0 < n) (band : DyadicTernaryRounded b d n) :
      label n = true := lower_numerator b n before pos band
  have p_large : 3 < p := false_positive_is_above_three label halve odd_step base positive p_bad
  have a_large : 2 ≤ a := by
    by_contra! bound
    have numerator : (2 : Nat) ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    have Dpos : 0 < (3 : Nat) ^ d := Nat.pow_pos (by decide)
    have product : (3 : Nat) ^ d * 4 ≤ 3 ^ d * p := Nat.mul_le_mul_left _ (by omega)
    have cap : (3 : Nat) ^ d * p < 2 ^ a + 3 ^ d := rounded.1
    rw [Nat.mul_comm (3 ^ d) 4] at product
    omega
  have d_pos : 0 < d := by
    by_contra! bound
    have zero : d = 0 := by omega
    have low : (3 : Nat) ^ d * p < 2 ^ a + 3 ^ d := rounded.1
    have high : (2 : Nat) ^ a < 3 ^ d * (p + 1) := rounded.2
    rw [zero, pow_zero, Nat.one_mul] at low high
    have p_form : p = 2 ^ a := by omega
    have good_power (t : Nat) : label (2 ^ t) = true := by
      induction t with
      | zero => exact base
      | succ t ih => rw [pow_succ', halve, ih]
    rw [p_form, good_power] at p_bad
    contradiction
  have odd : p % 2 = 1 := by
    by_contra! not_odd
    obtain ⟨b, clock⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have even_form : p = 2 * (p / 2) := by omega
    have down : DyadicTernaryRounded b d (p / 2) := rounded_halving (by rwa [← clock, ← even_form])
    have good := earlier (by omega : b < a) (by omega : 0 < p / 2) down
    have same := (congrArg label even_form).trans (halve (p / 2))
    exact Bool.noConfusion (p_bad.symm.trans (same.trans good))
  let y := shortcut p
  have y_form : 2 * y = 3 * p + 1 := by dsimp [y]; simp only [shortcut, if_neg (by omega : p % 2 ≠ 0)]; omega
  have y_bad : label y = false := (shortcut_iterate_label label halve odd_step 1 p).trans p_bad
  obtain ⟨b, clock⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨e, denom⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have first := rounded_odd_one_step_and_lower_neighbor (a := b) (e := e) (by rwa [← clock, ← denom]) odd
  rw [← clock, ← denom] at first
  have gap : 2 ^ a + (3 : Nat) ^ e ≤ 3 ^ d * p := by
    by_contra! small
    rw [if_pos small] at first
    have y_good := smaller (by omega : e < d) (by omega : 0 < y) first
    exact Bool.noConfusion (y_bad.symm.trans y_good)
  have ceiling : (2 : Nat) ^ a < 3 ^ d * p :=
    (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide) : (0 : Nat) < 3 ^ e)).trans_le gap
  have residue : p % 4 = 3 := by
    by_contra! wrong
    have one : p % 4 = 1 := by omega
    obtain ⟨b₂, clock₂⟩ : ∃ b₂, a = b₂ + 2 := ⟨a - 2, by omega⟩
    have two := rounded_odd_two_steps_down (a := b₂) (e := e)
      (by rwa [← clock₂, ← denom]) (by rwa [← clock₂, ← denom]) one
    have good := smaller (by omega : e < d) (by
      by_contra! zero
      have endpoint : (shortcut^[2]) p = y / 2 := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        change shortcut y = y / 2
        simp only [shortcut, if_pos (show y % 2 = 0 by omega)]
      rw [endpoint] at zero
      omega : 0 < (shortcut^[2]) p) two
    exact Bool.noConfusion (((shortcut_iterate_label label halve odd_step 2 p).trans p_bad).symm.trans good)
  have prior_p : label (p - 1) = true := by
    let D := (3 : Nat) ^ d
    have band : DyadicTernaryRounded a d (p - 1) := by
      change D * (p - 1) < 2 ^ a + D ∧ 2 ^ a < D * (p - 1 + 1)
      rw [Nat.sub_add_cancel positive]
      exact ⟨(Nat.mul_le_mul_left D (Nat.sub_le ..)).trans_lt rounded.1, ceiling⟩
    have even_form : p - 1 = 2 * ((p - 1) / 2) := by omega
    have down : DyadicTernaryRounded b d ((p - 1) / 2) := rounded_halving (by rwa [← clock, ← even_form])
    rw [even_form, halve]
    exact earlier (by omega) (by omega) down
  rw [if_neg (Nat.not_lt.mpr gap)] at first
  have prior_y : label (y - 1) = true := smaller (by omega) (by omega) first
  have rank_gap : d - 1 = e := by omega
  have numerator_gap : a - 1 = b := by omega
  have shape : p = dyadicTernaryFloor a d + 1 := by
    let D := (3 : Nat) ^ d
    have cap : D * p < 2 ^ a + D := rounded.1
    have expanded : D * p = D * (p - 1) + D := by
      calc
        _ = D * (p - 1 + 1) := by rw [Nat.sub_add_cancel positive]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    have low : (p - 1) * D ≤ 2 ^ a := by rw [Nat.mul_comm]; omega
    have high : 2 ^ a < ((p - 1) + 1) * D := by rw [Nat.sub_add_cancel positive, Nat.mul_comm]; exact ceiling
    change p = 2 ^ a / D + 1
    rw [Nat.div_eq_of_lt_le low high, Nat.sub_add_cancel positive]
  have proper : ∀ j, 0 < j → 0 < p / 2 ^ j → label (p / 2 ^ j) = true := by
    intro j depth pos
    obtain ⟨budget, projected⟩ := odd_adjacent_floor_binary_prefix shape odd depth pos
    rw [projected] at pos ⊢
    exact earlier (by omega) pos (ternary_floor_is_rounded _ _)
  exact ⟨a, d, p, a_large, d_pos, rounded, residue, p_bad, by rwa [rank_gap], shape, prior_p,
    by rwa [rank_gap, numerator_gap], prior_y, proper, lower_rank, lower_numerator⟩

#print axioms rounded_ternary_minimum_ceiling

end CollatzResearch
