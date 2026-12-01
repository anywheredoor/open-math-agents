import TernaryFloorContractingSteps

namespace CollatzResearch

/-- Positive proper prefixes of an odd value one above a floor are
floors at the same ternary denominator with a smaller binary exponent. -/
theorem odd_adjacent_floor_binary_prefix {a d n j : Nat}
    (shape : n = dyadicTernaryFloor a d + 1) (odd : n % 2 = 1)
    (depth : 0 < j) (positive : 0 < n / 2 ^ j) :
    j ≤ a ∧ n / 2 ^ j = dyadicTernaryFloor (a - j) d := by
  have half : n / 2 = dyadicTernaryFloor a d / 2 := by omega
  have prefix_eq : n / 2 ^ j = dyadicTernaryFloor a d / 2 ^ j := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero depth.ne'
    simp only [pow_succ', ← Nat.div_div_eq_div_mul, half]
  have clock : j ≤ a := by
    by_contra! late
    have power : (2 : Nat) ^ a < 2 ^ j := Nat.pow_lt_pow_right (by decide) late
    have small : dyadicTernaryFloor a d < 2 ^ j := (Nat.div_le_self _ _).trans_lt power
    have zero := prefix_eq.trans (Nat.div_eq_of_lt small)
    omega
  exact ⟨clock, prefix_eq.trans (dyadic_ternary_floor_prefix clock)⟩

/-- Below a true floor family, a false value one above a floor can be
followed through every halving and every odd-then-even pair. These
operations must give way to two consecutive odd inputs before the
binary exponent is exhausted. -/
theorem adjacent_floor_reaches_consecutive_odds (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) {a d n : Nat} (denom : 0 < d)
    (shape : n = dyadicTernaryFloor a d + 1) (bad : label n = false) :
    ∃ t b e q, 0 < e ∧ e ≤ d ∧ t + b = a ∧ ((shortcut^[t]) n) = q ∧ q ≤ n ∧
      q % 4 = 3 ∧ q = dyadicTernaryFloor b e + 1 ∧ label q = false := by
  induction a using Nat.strong_induction_on generalizing d n with
  | h a ih =>
    have size : 3 < n := false_positive_is_above_three label halve odd_step base (by omega) bad
    have clock : 2 ≤ a := by
      by_contra! small
      have size_floor : dyadicTernaryFloor a d ≤ 2 ^ a := Nat.div_le_self _ _
      have cap : (2 : Nat) ^ a ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : a ≤ 1)
      omega
    by_cases even : n % 2 = 0
    · let m := n / 2
      have adjacent : m = dyadicTernaryFloor (a - 1) d + 1 :=
        even_adjacent_floor_halves (by omega) shape even
      have next : (shortcut^[1]) n = m := by simp [shortcut, even, m]
      have m_bad : label m = false := by
        rw [← next]
        exact (shortcut_iterate_label label halve odd_step 1 n).trans bad
      obtain ⟨t, b, e, q, pos, bound, exponents, orbit, small, residue, q_shape, q_bad⟩ :=
        ih (a - 1) (by omega) denom adjacent m_bad
      have m_small : m ≤ n := Nat.div_le_self _ _
      refine ⟨t + 1, b, e, q, pos, bound, by omega, ?_, small.trans m_small, residue, q_shape, q_bad⟩
      rw [Function.iterate_add_apply, next, orbit]
    by_cases one : n % 4 = 1
    · let m := (3 * n + 1) / 4
      obtain ⟨enough, adjacent⟩ := adjacent_floor_one_mod_four_step clock denom shape one
      have next : (shortcut^[2]) n = m := shortcut_twice_from_one_mod_four one
      have m_bad : label m = false := by
        rw [← next]
        exact (shortcut_iterate_label label halve odd_step 2 n).trans bad
      obtain ⟨t, b, e, q, pos, bound, exponents, orbit, small, residue, q_shape, q_bad⟩ :=
        ih (a - 2) (by omega) (by omega : 0 < d - 1) adjacent m_bad
      have m_small : m ≤ n := by dsimp only [m]; omega
      refine ⟨t + 2, b, e, q, pos, (bound.trans (Nat.sub_le _ _)), by omega, ?_,
        small.trans m_small, residue, q_shape, q_bad⟩
      rw [Function.iterate_add_apply, next, orbit]
    exact ⟨0, a, d, n, denom, le_rfl, Nat.zero_add a, Function.iterate_zero_apply _ _,
      le_rfl, by omega, shape, bad⟩

/-- A least-denominator false start congruent to one modulo four
reaches a strictly smaller false start with two odd inputs ahead. Its
predecessor is a positive floor at a smaller ternary denominator. -/
theorem lowest_third_one_mod_four_reaches_adjacent_rising_site (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) {a d : Nat} (denom : 0 < d)
    (positive : 0 < dyadicTernaryFloor a d) (residue : dyadicTernaryFloor a d % 4 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1)) (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    ∃ b e q t, 0 < e ∧ e < d ∧ 0 < t ∧ t + b = a ∧
      ((shortcut^[t]) (dyadicTernaryFloor a d)) = q ∧ q < dyadicTernaryFloor a d ∧
      (q % 8 = 7 ∨ q % 16 = 11) ∧
      q = dyadicTernaryFloor b e + 1 ∧ 0 < dyadicTernaryFloor b e ∧
      label (q / 2) = true ∧ label q = false := by
  let p := dyadicTernaryFloor a d
  let m := (3 * p + 1) / 4
  have size := false_positive_is_above_three label halve odd_step base positive bad
  have clock : 2 ≤ a := by
    by_contra! small
    have size_floor : p ≤ 2 ^ a := Nat.div_le_self _ _
    have cap : (2 : Nat) ^ a ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : a ≤ 1)
    omega
  have enough : 2 ≤ d := by
    by_contra! small
    have positive_r := two_pow_ternary_remainder_positive (a := a) denom
    rw [show d - 1 = 0 by omega, pow_zero] at phase
    omega
  have triple : dyadicTernaryFloor a (d - 1) = 3 * p := by
    have split := dyadic_ternary_floor_split a (d - 1) 1
    rwa [show d - 1 + 1 = d by omega, pow_one, Nat.div_eq_of_lt phase, Nat.add_zero] at split
  have adjacent : m = dyadicTernaryFloor (a - 2) (d - 1) + 1 := by
    rw [← dyadic_ternary_floor_prefix clock, triple]
    change (3 * p + 1) / 4 = (3 * p) / 4 + 1
    change p % 4 = 1 at residue
    omega
  have next : (shortcut^[2]) p = m := shortcut_twice_from_one_mod_four residue
  have m_bad : label m = false := by
    rw [← next]
    exact (shortcut_iterate_label label halve odd_step 2 p).trans bad
  obtain ⟨t, b, e, q, e_pos, bound, total, orbit, q_small, q_three, q_shape, q_bad⟩ :=
    adjacent_floor_reaches_consecutive_odds label halve odd_step base (by omega : 0 < d - 1) adjacent m_bad
  have before : e < d := by omega
  have preceding_pos : 0 < dyadicTernaryFloor b e := by omega
  have even_preceding : 2 * (q / 2) = dyadicTernaryFloor b e := by omega
  have same := halve (q / 2)
  rw [even_preceding, smaller e before b preceding_pos] at same
  have good_suffix := odd_false_with_true_half_suffix label halve odd_step (by omega) q_bad same.symm
  have rising : q % 8 = 7 ∨ q % 16 = 11 := by rcases good_suffix with one | seven | eleven <;> omega
  have m_small : m < p := by dsimp only [m]; omega
  refine ⟨b, e, q, t + 2, e_pos, before, by omega, by omega, ?_, q_small.trans_lt m_small,
    rising, q_shape, preceding_pos, same.symm, q_bad⟩
  change (shortcut^[t + 2]) p = q
  rw [Function.iterate_add_apply, next, orbit]

#print axioms adjacent_floor_reaches_consecutive_odds
#print axioms lowest_third_one_mod_four_reaches_adjacent_rising_site
#print axioms odd_adjacent_floor_binary_prefix

end CollatzResearch
