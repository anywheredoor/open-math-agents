import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CollatzResearch

private def ternaryDepth (i : Nat) : Nat := (3 ^ i).log2
private def ternaryScale (i : Nat) : Nat := 2 ^ ternaryDepth i
private def normalizedThree (i : Nat) : ℚ := ((3 : Nat) ^ i : ℚ) / ternaryScale i
private def normalizedBucket (M i : Nat) : Nat := M * (3 ^ i - ternaryScale i) / ternaryScale i

private theorem normalized_scale_bounds (i : Nat) : ternaryScale i ≤ 3 ^ i ∧ 3 ^ i < 2 * ternaryScale i := by
  have pos : 0 < (3 : Nat) ^ i := Nat.pow_pos (by decide)
  exact ⟨Nat.log2_self_le pos.ne', by
    simpa [ternaryScale, ternaryDepth, Nat.pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := 3 ^ i))⟩

private theorem normalized_bucket_bounds (M i : Nat) (positive : 0 < M) :
    normalizedBucket M i < M ∧
      (normalizedBucket M i : ℚ) ≤ (M : ℚ) * (normalizedThree i - 1) ∧
      (M : ℚ) * (normalizedThree i - 1) < (normalizedBucket M i : ℚ) + 1 := by
  let scale := ternaryScale i
  let excess := 3 ^ i - scale
  let bucket := normalizedBucket M i
  have scale_pos : 0 < scale := Nat.two_pow_pos _
  have bounds := normalized_scale_bounds i
  change scale ≤ 3 ^ i ∧ 3 ^ i < 2 * scale at bounds
  have excess_lt : excess < scale := by dsimp [excess]; omega
  have low : bucket * scale ≤ M * excess := Nat.div_mul_le_self _ _
  have high : M * excess < (bucket + 1) * scale := by
    apply (Nat.div_lt_iff_lt_mul scale_pos).mp
    change bucket < bucket + 1
    omega
  have bucket_lt : bucket < M := (Nat.div_lt_iff_lt_mul scale_pos).mpr
    (Nat.mul_lt_mul_of_pos_left excess_lt positive)
  have excess_cast : (excess : ℚ) = ((3 : Nat) ^ i : ℚ) - (scale : ℚ) := by
    dsimp [excess]
    rw [Nat.cast_sub bounds.1]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have normalized : (M : ℚ) * (normalizedThree i - 1) = (M : ℚ) * excess / scale := by
    change (M : ℚ) * (((3 : Nat) ^ i : ℚ) / scale - 1) = _
    rw [excess_cast]
    field_simp [show (scale : ℚ) ≠ 0 by exact_mod_cast scale_pos.ne']
  have scale_cast : (0 : ℚ) < scale := by exact_mod_cast scale_pos
  rw [normalized]
  exact ⟨bucket_lt, (le_div_iff₀ scale_cast).mpr (by exact_mod_cast low),
    (div_lt_iff₀ scale_cast).mpr (by exact_mod_cast high)⟩

private theorem unequal_ternary_ratio (a b : Nat) (b_pos : 0 < b) : (2 : ℚ) ^ a / 3 ^ b ≠ 1 := by
  intro equal
  have scaled := (div_eq_iff (show (3 : ℚ) ^ b ≠ 0 by positivity)).mp equal
  have cast : (2 : Nat) ^ a = 3 ^ b := by
    rw [one_mul] at scaled
    exact_mod_cast scaled
  have odd : Odd ((3 : Nat) ^ b) := (show Odd (3 : Nat) by decide).pow
  by_cases zero : a = 0
  · have grows : 1 < (3 : Nat) ^ b := one_lt_pow₀ (by decide) b_pos.ne'
    simp [zero] at cast
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have even : Even ((2 : Nat) ^ a) := by
      rw [hk, Nat.pow_succ]
      exact ⟨2 ^ k, by omega⟩
    rw [cast] at even
    exact (Nat.not_even_iff_odd.mpr odd) even

private theorem near_one_ternary_ratio (M : Nat) (positive : 0 < M) :
    ∃ a b : Nat, 0 < b ∧ (2 : ℚ) ^ a / 3 ^ b ≠ 1 ∧
      1 - 1 / M < (2 : ℚ) ^ a / 3 ^ b ∧ (2 : ℚ) ^ a / 3 ^ b < 1 + 1 / M := by
  let f (i : Fin (M + 1)) : Fin M := ⟨normalizedBucket M i, (normalized_bucket_bounds M i positive).1⟩
  have collision : ¬Function.Injective f := Fintype.not_injective_of_card_lt f (by simp)
  obtain ⟨i, j, same, diff⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra no
    apply collision
    intro i j same
    by_contra diff
    exact no ⟨i, j, same, diff⟩
  have ordered : ∃ i j : Nat, i < j ∧ normalizedBucket M i = normalizedBucket M j := by
    have same_val : normalizedBucket M i = normalizedBucket M j := congrArg Fin.val same
    have diff_val : (i : Nat) ≠ (j : Nat) := fun eq => diff (Fin.ext eq)
    rcases lt_or_gt_of_ne diff_val with left | right
    · exact ⟨i, j, left, same_val⟩
    · exact ⟨j, i, right, same_val.symm⟩
  obtain ⟨i, j, order, same_bucket⟩ := ordered
  let a := ternaryDepth j - ternaryDepth i
  let b := j - i
  have b_pos : 0 < b := by dsimp [b]; omega
  have depth : ternaryDepth i ≤ ternaryDepth j := by
    apply (Nat.le_log2 (Nat.pow_pos (by decide : 0 < 3)).ne').mpr
    exact (normalized_scale_bounds i).1.trans (Nat.pow_le_pow_right (by decide) order.le)
  have matching : normalizedThree i / normalizedThree j = (2 : ℚ) ^ a / 3 ^ b := by
    simp only [normalizedThree, ternaryScale, Nat.cast_pow, Nat.cast_ofNat]
    have two : (2 : ℚ) ^ ternaryDepth j = 2 ^ ternaryDepth i * 2 ^ a := by
      rw [← pow_add]
      congr 1
      dsimp [a]
      omega
    have three : (3 : ℚ) ^ j = 3 ^ i * 3 ^ b := by
      rw [← pow_add]
      congr 1
      dsimp [b]
      omega
    rw [two, three]
    field_simp
  have M_pos : (0 : ℚ) < M := by exact_mod_cast positive
  have at_i := (normalized_bucket_bounds M i positive).2
  have at_j := (normalized_bucket_bounds M j positive).2
  rw [same_bucket] at at_i
  have one_le : (1 : ℚ) ≤ normalizedThree j := by
    unfold normalizedThree
    apply (le_div_iff₀ (by exact_mod_cast Nat.two_pow_pos (ternaryDepth j))).mpr
    rw [one_mul]
    exact_mod_cast (normalized_scale_bounds j).1
  have close_left : normalizedThree j - 1 / M < normalizedThree i := by
    have bound := (lt_div_iff₀ M_pos).mpr (show (normalizedThree j - normalizedThree i) * (M : ℚ) < 1 by
      nlinarith [at_i.1, at_j.2])
    linarith
  have close_right : normalizedThree i < normalizedThree j + 1 / M := by
    have bound := (lt_div_iff₀ M_pos).mpr (show (normalizedThree i - normalizedThree j) * (M : ℚ) < 1 by
      nlinarith [at_j.1, at_i.2])
    linarith
  have offset : (1 : ℚ) / M ≤ normalizedThree j / M := div_le_div_of_nonneg_right one_le M_pos.le
  have value_pos : 0 < normalizedThree j := zero_lt_one.trans_le one_le
  refine ⟨a, b, b_pos, unequal_ternary_ratio a b b_pos, ?_, ?_⟩
  · rw [← matching, lt_div_iff₀ value_pos, sub_mul, one_mul, one_div_mul_eq_div]
    linarith
  · rw [← matching, div_lt_iff₀ value_pos, add_mul, one_mul, one_div_mul_eq_div]
    linarith

/-- An elementary pigeonhole proof produces a ratio of dyadic and
ternary powers strictly inside each positive unit interval. -/
theorem dyadic_ternary_ratio_between (n : Nat) (positive : 0 < n) :
    ∃ a k : Nat, 0 < k ∧ (n : ℚ) < (2 : ℚ) ^ a / (3 : ℚ) ^ k ∧
      (2 : ℚ) ^ a / (3 : ℚ) ^ k < (n + 1 : Nat) := by
  classical
  let M := n + 1
  obtain ⟨a, b, b_pos, unequal, lower, upper⟩ := near_one_ternary_ratio M (by dsimp [M]; omega)
  let u : ℚ := 2 ^ a / 3 ^ b
  change u ≠ 1 at unequal
  change 1 - 1 / (M : ℚ) < u at lower
  change u < 1 + 1 / (M : ℚ) at upper
  have u_pos : 0 < u := by dsimp [u]; positivity
  have M_pos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have cast_M : (M : ℚ) = (n : ℚ) + 1 := by simp [M]
  have bound_upper : u * n < M := by
    have positive_cast : (0 : ℚ) < n := by exact_mod_cast positive
    have n_lt : (n : ℚ) < M := by exact_mod_cast (show n < M by dsimp [M]; omega)
    have frac : (n : ℚ) / M < 1 := (div_lt_one M_pos).mpr n_lt
    calc
      _ < (1 + 1 / (M : ℚ)) * n := mul_lt_mul_of_pos_right upper positive_cast
      _ = n + (n : ℚ) / M := by rw [add_mul, one_mul, one_div_mul_eq_div]
      _ < M := by linarith [cast_M, frac]
  have bound_lower : (n : ℚ) < u * M := by
    have scaled := mul_lt_mul_of_pos_right lower M_pos
    rw [sub_mul, one_mul, one_div_mul_cancel M_pos.ne'] at scaled
    linarith [cast_M]
  rcases lt_or_gt_of_ne unequal with small | large
  · obtain ⟨H, init⟩ := pow_unbounded_of_one_lt (M : ℚ) (show (1 : ℚ) < 2 by norm_num)
    have exists_cross : ∃ l : Nat, (2 : ℚ) ^ H * u ^ l < M := by
      obtain ⟨l, cross⟩ := exists_pow_lt_of_lt_one (div_pos M_pos (by positivity : 0 < (2 : ℚ) ^ H)) small
      exact ⟨l, by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp cross⟩
    let l := Nat.find exists_cross
    have crossed : (2 : ℚ) ^ H * u ^ l < M := Nat.find_spec exists_cross
    have l_pos : 0 < l := by
      by_contra! zero
      have l_zero : l = 0 := by omega
      rw [l_zero, pow_zero, mul_one] at crossed
      exact (not_lt_of_ge init.le) crossed
    obtain ⟨j, level⟩ := Nat.exists_eq_succ_of_ne_zero l_pos.ne'
    have before : (M : ℚ) ≤ 2 ^ H * u ^ j := by
      exact le_of_not_gt (Nat.find_min exists_cross (by omega : j < l))
    have start : (n : ℚ) < 2 ^ H * u ^ l := by
      rw [level, pow_succ, ← mul_assoc]
      exact bound_lower.trans_le (by rw [mul_comm u]; exact mul_le_mul_of_nonneg_right before u_pos.le)
    refine ⟨H + a * l, b * l, Nat.mul_pos b_pos l_pos, ?_, ?_⟩
    · simpa [u, div_pow, ← pow_mul, pow_add, mul_div_assoc] using start
    · simpa [u, M, div_pow, ← pow_mul, pow_add, mul_div_assoc] using crossed
  · obtain ⟨L, big⟩ := pow_unbounded_of_one_lt (n : ℚ) large
    have exists_cross : ∃ l : Nat, (n : ℚ) < u ^ l := ⟨L, big⟩
    let l := Nat.find exists_cross
    have crossed : (n : ℚ) < u ^ l := Nat.find_spec exists_cross
    have l_pos : 0 < l := by
      by_contra! zero
      have l_zero : l = 0 := by omega
      rw [l_zero, pow_zero] at crossed
      exact (not_lt_of_ge (by exact_mod_cast (show 1 ≤ n by omega))) crossed
    obtain ⟨j, level⟩ := Nat.exists_eq_succ_of_ne_zero l_pos.ne'
    have before : u ^ j ≤ (n : ℚ) := le_of_not_gt (Nat.find_min exists_cross (by omega : j < l))
    have stop : u ^ l < M := by
      rw [level, pow_succ]
      calc
        _ ≤ n * u := mul_le_mul_of_nonneg_right before u_pos.le
        _ < M := by rwa [mul_comm]
    refine ⟨a * l, b * l, Nat.mul_pos b_pos l_pos, ?_, ?_⟩
    · simpa [u, div_pow, ← pow_mul] using crossed
    · simpa [u, M, div_pow, ← pow_mul] using stop

#print axioms dyadic_ternary_ratio_between

end CollatzResearch
