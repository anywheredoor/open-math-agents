import TernaryFloorEarlyClocks

namespace CollatzResearch

theorem false_positive_is_above_three (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) {n : Nat} (pos : 0 < n) (bad : label n = false) : 3 < n := by
  have two : label 2 = true := (halve 1).trans base
  have four : label 4 = true := (halve 2).trans two
  have eight : label 8 = true := (halve 4).trans four
  have three : label 3 = true := (odd_step 1).trans ((odd_step 2).trans eight)
  by_contra! small
  have cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with one | h_two | h_three
  · rw [one, base] at bad
    contradiction
  · rw [h_two, two] at bad
    contradiction
  · rw [h_three, three] at bad
    contradiction

theorem shortcut_twice_from_one_mod_four {n : Nat} (residue : n % 4 = 1) :
    (shortcut^[2]) n = (3 * n + 1) / 4 := by
  let u := n / 4
  have form : n = 4 * u + 1 := by dsimp only [u]; omega
  have first : shortcut (4 * u + 1) = 6 * u + 2 := by
    rw [shortcut, if_neg (by omega : (4 * u + 1) % 2 ≠ 0)]
    omega
  have second : shortcut (6 * u + 2) = 3 * u + 1 := by
    rw [shortcut, if_pos (by omega : (6 * u + 2) % 2 = 0)]
    omega
  rw [form]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first, second]
  omega

theorem even_adjacent_floor_halves {a d n : Nat} (clock : 1 ≤ a)
    (shape : n = dyadicTernaryFloor a d + 1) (even : n % 2 = 0) :
    n / 2 = dyadicTernaryFloor (a - 1) d + 1 := by
  have split := dyadic_ternary_floor_prefix (d := d) (j := 1) clock
  rw [pow_one] at split
  rw [← split]
  omega

theorem adjacent_floor_one_mod_four_step {a d n : Nat} (clock : 2 ≤ a) (denom : 0 < d)
    (shape : n = dyadicTernaryFloor a d + 1) (residue : n % 4 = 1) :
    2 ≤ d ∧ (3 * n + 1) / 4 = dyadicTernaryFloor (a - 2) (d - 1) + 1 := by
  let r := (2 : Nat) ^ a % 3 ^ d
  have positive : 0 < r := two_pow_ternary_remainder_positive denom
  have rem_lt : r < 3 ^ d := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have enough : 2 ≤ d := by
    by_contra! small
    have one : d = 1 := by omega
    have euclid : 3 ^ d * dyadicTernaryFloor a d + r = (2 : Nat) ^ a := by
      rw [Nat.add_comm]
      exact Nat.mod_add_div _ _
    have factor : 4 ∣ (2 : Nat) ^ a := Nat.pow_dvd_pow 2 clock
    obtain ⟨v, num⟩ := factor
    have floor_eq : dyadicTernaryFloor a d = n - 1 := by omega
    rw [num, floor_eq, one, pow_one] at euclid
    rw [one, pow_one] at rem_lt
    omega
  let digit := r / 3 ^ (d - 1)
  have cap : digit < 3 := by
    have split : (3 : Nat) ^ d = 3 * 3 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (split ▸ rem_lt)
  have raw : dyadicTernaryFloor a (d - 1) = 3 * dyadicTernaryFloor a d + digit := by
    have split := dyadic_ternary_floor_split a (d - 1) 1
    rwa [show d - 1 + 1 = d by omega, pow_one] at split
  refine ⟨enough, ?_⟩
  rw [← dyadic_ternary_floor_prefix clock, raw]
  generalize digit_eq : digit = z at cap ⊢
  omega

end CollatzResearch
