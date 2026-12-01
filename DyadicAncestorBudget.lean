import DyadicAncestorFailures
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CollatzResearch

open scoped BigOperators

private theorem quarter_geometric_sum_le (N : Nat) :
    (∑ k ∈ Finset.range N, (1 / 4 : ℚ) ^ k) ≤ 4 / 3 := by
  have exact_sum : (∑ k ∈ Finset.range N, (1 / 4 : ℚ) ^ k) + (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ N = 4 / 3 := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have nonnegative : 0 ≤ (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ N := by positivity
  linarith

private theorem cubic_peak_dyadic_prefix (B : Nat → ℚ) {x : Nat}
    (scale : ∀ (y : Nat) (c : ℚ), 0 ≤ c → (y : ℚ) ≤ c * x → B y ≤ c ^ 3 * B x) (j : Nat) :
    B (x / 2 ^ j) ≤ ((1 / 2 : ℚ) ^ j) ^ 3 * B x := by
  apply scale (x / 2 ^ j) ((1 / 2 : ℚ) ^ j) (by positivity)
  rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self x (2 ^ j)

private theorem deep_ancestor_cubic_factor (k : Nat) :
    (3 : ℚ) * 2 ^ k * ((1 / 2 : ℚ) ^ (k + 4)) ^ 3 = (1 / 4 : ℚ) ^ k * (3 / 4096) := by
  have commute : ((1 / 2 : ℚ) ^ k) ^ 3 = ((1 / 2 : ℚ) ^ 3) ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [pow_add _ k 4, mul_pow, commute]
  calc
    _ = ((2 : ℚ) ^ k * ((1 / 2 : ℚ) ^ 3) ^ k) * (3 * ((1 / 2 : ℚ) ^ 4) ^ 3) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- At a cubic maximum, the nearest false dyadic ancestor accounts
for at most three parts in 1024 of the false prefix. -/
theorem ancestor_exceptions_at_cubic_peak (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {x : Nat}
    (b_nonneg : (0 : ℚ) ≤ (falseStartPrefix label x).card)
    (scale : ∀ (y : Nat) (c : ℚ), 0 ≤ c → (y : ℚ) ≤ c * x →
      ((falseStartPrefix label y).card : ℚ) ≤ c ^ 3 * (falseStartPrefix label x).card) :
    (((primitiveFalsePrefix label x).filter (fun n => falseDyadicAncestorCovered label n = true)).card : ℚ) ≤
      (3 / 1024 : ℚ) * (falseStartPrefix label x).card := by
  let B (n : Nat) : ℚ := (falseStartPrefix label n).card
  let E : ℚ := ((primitiveFalsePrefix label x).filter (fun n => falseDyadicAncestorCovered label n = true)).card
  change E ≤ (3 / 1024 : ℚ) * B x
  have initial : E ≤ B (x / 8) + ∑ k ∈ Finset.range (x + 1), (3 : ℚ) * 2 ^ k * B (x / 2 ^ (k + 4)) := by
    have cast := (Nat.cast_le (α := ℚ)).mpr (primitive_false_with_ancestor_card label halve odd_step x)
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using cast
  have shallow : B (x / 8) ≤ (1 / 512 : ℚ) * B x := by
    have bound := cubic_peak_dyadic_prefix B scale 3
    norm_num at bound
    exact bound
  have deeper (k : Nat) : (3 : ℚ) * 2 ^ k * B (x / 2 ^ (k + 4)) ≤
      (1 / 4 : ℚ) ^ k * ((3 / 4096 : ℚ) * B x) := by
    calc
      _ ≤ (3 : ℚ) * 2 ^ k * (((1 / 2 : ℚ) ^ (k + 4)) ^ 3 * B x) :=
        mul_le_mul_of_nonneg_left (cubic_peak_dyadic_prefix B scale (k + 4)) (by positivity)
      _ = _ := by rw [← mul_assoc, deep_ancestor_cubic_factor, mul_assoc]
  have sum_le : (∑ k ∈ Finset.range (x + 1), (1 / 4 : ℚ) ^ k * ((3 / 4096 : ℚ) * B x)) ≤
      (1 / 1024 : ℚ) * B x := by
    rw [← Finset.sum_mul]
    have bound := mul_le_mul_of_nonneg_right (quarter_geometric_sum_le (x + 1))
      (show 0 ≤ (3 / 4096 : ℚ) * B x from mul_nonneg (by norm_num) b_nonneg)
    linarith
  have sums := Finset.sum_le_sum (s := Finset.range (x + 1)) (fun k _ => deeper k)
  linarith

#print axioms ancestor_exceptions_at_cubic_peak

end CollatzResearch
