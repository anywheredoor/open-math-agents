import FiniteDirectedFailureCount
import PrimitiveFailureCount
import DyadicAncestorBudget
import RelativeResidueDiscrepancy

namespace CollatzResearch

private def cubicScore (B : Nat → ℚ) (n : Nat) : ℚ := B n / (n : ℚ) ^ 3

private theorem cubic_score_tail (B : Nat → ℚ) (count : ∀ n, B n ≤ n) {n : Nat} (positive : 0 < n) :
    cubicScore B n ≤ 1 / (n : ℚ) ^ 2 := by
  unfold cubicScore
  calc
    _ ≤ (n : ℚ) / (n : ℚ) ^ 3 := div_le_div_of_nonneg_right (count n) (by positivity)
    _ = _ := by
      have nonzero : (n : ℚ) ≠ 0 := by positivity
      field_simp [nonzero]

private theorem cubic_score_scale (B : Nat → ℚ) (nonneg : ∀ n, 0 ≤ B n) (zero : B 0 = 0)
    {n x : Nat} (pos : 0 < x) (peak : cubicScore B n ≤ cubicScore B x) {c : ℚ}
    (c_nonneg : 0 ≤ c) (size : (n : ℚ) ≤ c * x) : B n ≤ c ^ 3 * B x := by
  by_cases n_zero : n = 0
  · rw [n_zero, zero]
    exact mul_nonneg (pow_nonneg c_nonneg _) (nonneg x)
  have ratio : (n : ℚ) / x ≤ c := (div_le_iff₀ (by exact_mod_cast pos)).2 size
  have cross : B n * (x : ℚ) ^ 3 ≤ B x * (n : ℚ) ^ 3 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).1 peak
  calc
    _ ≤ B x * (n : ℚ) ^ 3 / (x : ℚ) ^ 3 := (le_div_iff₀ (by positivity)).2 cross
    _ = ((n : ℚ) / x) ^ 3 * B x := by
      rw [div_pow, div_mul_eq_mul_div, mul_comm (B x) ((n : ℚ) ^ 3)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio 3) (nonneg x)

private theorem cubic_peak_with_scale_bounds (B : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    {n₀ : Nat} (n₀_pos : 0 < n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ 0 < B x ∧
      ∀ (y : Nat) (c : ℚ), 0 ≤ c → (y : ℚ) ≤ c * x → B y ≤ c ^ 3 * B x := by
  classical
  let cutoffs := (Finset.range (n₀ ^ 2 + 1)).filter (n₀ ≤ ·)
  have self : n₀ ∈ cutoffs := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_self_pow (by decide) _)), le_rfl⟩
  obtain ⟨x, place, largest⟩ := Finset.exists_max_image cutoffs (cubicScore B) ⟨n₀, self⟩
  obtain ⟨_, lower⟩ := Finset.mem_filter.mp place
  have initial : 1 / (n₀ : ℚ) ^ 3 ≤ cubicScore B n₀ :=
    div_le_div_of_nonneg_right first (by positivity)
  have highest := initial.trans (largest n₀ self)
  have x_pos : 0 < x := by omega
  have b_pos : 0 < B x := by
    have p : 0 < cubicScore B x := lt_of_lt_of_le (by positivity) highest
    exact (div_pos_iff_of_pos_right (by positivity)).mp p
  have squared : x ^ 2 ≤ n₀ ^ 3 := by
    have reciprocal := highest.trans (cubic_score_tail B (fun n => (count n).2) x_pos)
    have cross := (div_le_div_iff₀ (by positivity) (by positivity)).1 reciprocal
    have cast : (x : ℚ) ^ 2 ≤ (n₀ : ℚ) ^ 3 := by simpa only [one_mul] using cross
    exact_mod_cast cast
  have peak : ∀ y, cubicScore B y ≤ cubicScore B x := by
    intro y
    by_cases below : y < n₀
    · simp only [cubicScore, skip y below, zero_div]
      exact div_nonneg (count x).1 (by positivity)
    by_cases above : n₀ ^ 2 < y
    · have nlarge : (1 : ℚ) ≤ n₀ := by exact_mod_cast (show 1 ≤ n₀ by omega)
      have largeY : (n₀ : ℚ) ^ 2 ≤ y := by exact_mod_cast (Nat.le_of_lt above)
      have expo : (n₀ : ℚ) ^ 3 ≤ (y : ℚ) ^ 2 := by
        calc
          _ = (n₀ : ℚ) ^ 3 * 1 := by simp
          _ ≤ (n₀ : ℚ) ^ 3 * n₀ := mul_le_mul_of_nonneg_left nlarge (by positivity)
          _ = ((n₀ : ℚ) ^ 2) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) largeY 2
      exact (cubic_score_tail B (fun n => (count n).2) (by omega : 0 < y)).trans
        ((one_div_le_one_div_of_le (by positivity) expo).trans highest)
    · exact largest y (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
  have zero : B 0 = 0 := skip 0 (by omega)
  exact ⟨x, lower, squared, b_pos, fun y c =>
    cubic_score_scale B (fun n => (count n).1) zero x_pos (peak y)⟩

/-- A finite cubic peak turns the contracting count recurrence into a
lower bound on the number of genuine directed failures. -/
theorem relative_tripling_failures_at_cubic_peak (B F : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    (transfer : ∀ x, B x ≤ 2 * B (x / 2) + B (x / 3) + B (2 * x / 3) +
      B ((2 * x + 1) / 3) + 2 * F ((2 * x + 1) / 3))
    {n₀ : Nat} (large : 500 ≤ n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ B x / 18 < F ((2 * x + 1) / 3) := by
  obtain ⟨x, lower, squared, b_pos, bound⟩ := cubic_peak_with_scale_bounds B count (by omega) first skip
  have scale {y : Nat} {c : ℚ} (nonneg : 0 ≤ c) (small : (y : ℚ) ≤ c * x) : B y ≤ c ^ 3 * B x :=
    bound y c nonneg small
  have half : B (x / 2) ≤ (1 / 2 : ℚ) ^ 3 * B x := by
    apply scale (by norm_num)
    have budget : 2 * ((x / 2 : Nat) : ℚ) ≤ x := by exact_mod_cast (show 2 * (x / 2) ≤ x by omega)
    linarith
  have third : B (x / 3) ≤ (1 / 3 : ℚ) ^ 3 * B x := by
    apply scale (by norm_num)
    have budget : 3 * ((x / 3 : Nat) : ℚ) ≤ x := by exact_mod_cast (show 3 * (x / 3) ≤ x by omega)
    linarith
  have two_thirds : B (2 * x / 3) ≤ (2 / 3 : ℚ) ^ 3 * B x := by
    apply scale (by norm_num)
    have budget : 3 * ((2 * x / 3 : Nat) : ℚ) ≤ 2 * x := by
      exact_mod_cast (show 3 * (2 * x / 3) ≤ 2 * x by omega)
    linarith
  let q := (2 * x + 1) / 3
  have shifted : B q ≤ (668 / 1000 : ℚ) ^ 3 * B x := by
    apply scale (by norm_num)
    have budget : 3 * (q : ℚ) ≤ 2 * x + 1 := by exact_mod_cast (show 3 * q ≤ 2 * x + 1 by dsimp [q]; omega)
    have size : (500 : ℚ) ≤ x := by exact_mod_cast (large.trans lower)
    linarith
  refine ⟨x, lower, squared, ?_⟩
  change B x / 18 < F q
  by_contra! small
  have step := transfer x
  change B x ≤ 2 * B (x / 2) + B (x / 3) + B (2 * x / 3) + B q + 2 * F q at step
  linarith

private theorem cubic_peak_parent_budget (B : Nat → ℚ) {x : Nat} (large : 500 ≤ x)
    (b_pos : 0 < B x)
    (scale : ∀ (y : Nat) (c : ℚ), 0 ≤ c → (y : ℚ) ≤ c * x → B y ≤ c ^ 3 * B x) :
    B (x / 2) + B ((x - 1) / 2) + B ((2 * x + 1) / 3) < (11 / 20 : ℚ) * B x := by
  have half : B (x / 2) ≤ (1 / 2 : ℚ) ^ 3 * B x := by
    apply scale (x / 2) (1 / 2) (by norm_num)
    have budget : 2 * ((x / 2 : Nat) : ℚ) ≤ x := by exact_mod_cast (show 2 * (x / 2) ≤ x by omega)
    linarith
  have half_odd : B ((x - 1) / 2) ≤ (1 / 2 : ℚ) ^ 3 * B x := by
    apply scale ((x - 1) / 2) (1 / 2) (by norm_num)
    have budget : 2 * (((x - 1) / 2 : Nat) : ℚ) ≤ x := by
      exact_mod_cast (show 2 * ((x - 1) / 2) ≤ x by omega)
    linarith
  let q := (2 * x + 1) / 3
  have shifted : B q ≤ (668 / 1000 : ℚ) ^ 3 * B x := by
    apply scale q (668 / 1000) (by norm_num)
    have budget : 3 * (q : ℚ) ≤ 2 * x + 1 := by exact_mod_cast (show 3 * q ≤ 2 * x + 1 by dsimp [q]; omega)
    have size : (500 : ℚ) ≤ x := by exact_mod_cast large
    linarith
  change B (x / 2) + B ((x - 1) / 2) + B q < (11 / 20 : ℚ) * B x
  linarith

private theorem relative_tripling_failures_from_primitive_source_count (B residual : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    (transfer : ∀ x, B x ≤ B (x / 2) + B ((x - 1) / 2) +
      B ((2 * x + 1) / 3) + residual x)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ (9 / 20 : ℚ) * B x < residual x := by
  obtain ⟨x, lower, squared, b_pos, scale⟩ := cubic_peak_with_scale_bounds B count (by omega) first skip
  have budget := cubic_peak_parent_budget B (large.trans lower) b_pos scale
  exact ⟨x, lower, squared, by linarith [transfer x]⟩

/-- The primitive-source injection increases the relative lower bound
at the same cubic maximizing cutoff. -/
theorem relative_tripling_failures_from_primitive_count (B F : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    (transfer : ∀ x, B x ≤ B (x / 2) + B ((x - 1) / 2) +
      B ((2 * x + 1) / 3) + F ((2 * x + 1) / 3))
    {n₀ : Nat} (large : 500 ≤ n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ (9 / 20 : ℚ) * B x < F ((2 * x + 1) / 3) :=
  relative_tripling_failures_from_primitive_source_count B (fun x => F ((2 * x + 1) / 3))
    count transfer large first skip

/-- Removing sources with an injective quarter-size representative
still leaves a positive relative failure count at the cubic peak. -/
theorem relative_tripling_failures_from_quarter_filtered_count (B residual : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    (transfer : ∀ x, B x ≤ B (x / 2) + B ((x - 1) / 2) +
      B ((2 * x + 1) / 3) + B (x / 4) + residual x)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ (43 / 100 : ℚ) * B x < residual x := by
  obtain ⟨x, lower, squared, b_pos, scale⟩ := cubic_peak_with_scale_bounds B count (by omega) first skip
  have budget := cubic_peak_parent_budget B (large.trans lower) b_pos scale
  have quarter : B (x / 4) ≤ (1 / 4 : ℚ) ^ 3 * B x := by
    apply scale (x / 4) (1 / 4) (by norm_num)
    have size : 4 * ((x / 4 : Nat) : ℚ) ≤ x := by
      exact_mod_cast (show 4 * (x / 4) ≤ x by omega)
    linarith
  refine ⟨x, lower, squared, ?_⟩
  linarith [transfer x]

private theorem false_prefix_card_bound (label : Nat → Bool) (n : Nat) : (falseStartPrefix label n).card ≤ n := by
  have subset : falseStartPrefix label n ⊆ (Finset.range (n + 1)).erase 0 := by
    intro r hr
    obtain ⟨range, positive, _⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨by omega, range⟩
  have bound := Finset.card_le_card subset
  simpa using bound

private theorem false_prefix_rational_counts (label : Nat → Bool) {n₀ : Nat}
    (positive : 0 < n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    let B := fun n => ((falseStartPrefix label n).card : ℚ)
    (∀ n, 0 ≤ B n ∧ B n ≤ n) ∧ 1 ≤ B n₀ ∧ ∀ n < n₀, B n = 0 := by
  let B (n : Nat) : ℚ := (falseStartPrefix label n).card
  have counts (n : Nat) : 0 ≤ B n ∧ B n ≤ n := ⟨by dsimp [B]; positivity, by
    dsimp [B]
    exact_mod_cast false_prefix_card_bound label n⟩
  have init : 1 ≤ B n₀ := by
    dsimp [B]
    apply (Nat.cast_le (α := ℚ)).mpr
    exact Finset.card_pos.mpr ⟨n₀, mem_falseStartPrefix.mpr ⟨le_rfl, positive, first⟩⟩
  have before (n : Nat) (lt : n < n₀) : B n = 0 := by
    have empty : falseStartPrefix label n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨range, good, bad⟩ := Finset.mem_filter.mp hr
      have previous : label r = true := skip r good (by have := Finset.mem_range.mp range; omega)
      rw [previous] at bad
      contradiction
    simp [B, empty]
  exact ⟨counts, init, before⟩

theorem least_false_forces_tripling_failures_above_nine_twentieths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      9 * (falseStartPrefix label x).card < 20 * (oddTriplingFailurePrefix label ((2 * x + 1) / 3)).card := by
  let B (n : Nat) : ℚ := (falseStartPrefix label n).card
  let F (n : Nat) : ℚ := (oddTriplingFailurePrefix label n).card
  obtain ⟨counts, init, before⟩ := false_prefix_rational_counts label (by omega) first skip
  have transfer (x : Nat) : B x ≤ B (x / 2) + B ((x - 1) / 2) +
      B ((2 * x + 1) / 3) + F ((2 * x + 1) / 3) := by
    dsimp only [B, F]
    exact_mod_cast false_prefix_le_dyadic_parents_and_tripling label halve odd_step base x
  obtain ⟨x, lower, top, many⟩ := relative_tripling_failures_from_primitive_count B F counts transfer large init before
  refine ⟨x, lower, top, ?_⟩
  have clear : 9 * B x < 20 * F ((2 * x + 1) / 3) := by linarith
  dsimp only [B, F] at clear
  exact_mod_cast clear

theorem least_false_forces_quarter_filtered_tripling_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (covered : Nat → Bool)
    (sound : ∀ n, covered n = true →
      0 < n / 4 ∧ n % 4 = 3 ∧ label (n / 4) = label n)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      43 * (falseStartPrefix label x).card < 100 * (uncoveredPrimitiveFailures label covered x).card := by
  let B (n : Nat) : ℚ := (falseStartPrefix label n).card
  let residual (n : Nat) : ℚ := (uncoveredPrimitiveFailures label covered n).card
  obtain ⟨counts, init, before⟩ := false_prefix_rational_counts label (by omega) first skip
  have transfer (x : Nat) : B x ≤ B (x / 2) + B ((x - 1) / 2) +
      B ((2 * x + 1) / 3) + B (x / 4) + residual x := by
    dsimp only [B, residual]
    exact_mod_cast false_prefix_le_quarter_filtered_tripling label halve odd_step base x covered sound
  obtain ⟨x, lower, top, many⟩ := relative_tripling_failures_from_quarter_filtered_count B residual counts transfer large init before
  refine ⟨x, lower, top, ?_⟩
  have clear : 43 * B x < 100 * residual x := by linarith
  dsimp only [B, residual] at clear
  exact_mod_cast clear

theorem least_false_forces_filtered_primitive_tripling_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (covered : Nat → Bool) (misses : ∀ X n, n ∈ primitiveFalsePrefix label X → ¬covered n = true)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      9 * (falseStartPrefix label x).card < 20 * (uncoveredPrimitiveFailures label covered x).card := by
  let B (n : Nat) : ℚ := (falseStartPrefix label n).card
  let residual (n : Nat) : ℚ := (uncoveredPrimitiveFailures label covered n).card
  obtain ⟨counts, init, before⟩ := false_prefix_rational_counts label (by omega) first skip
  have transfer (x : Nat) : B x ≤ B (x / 2) + B ((x - 1) / 2) + B ((2 * x + 1) / 3) + residual x := by
    dsimp only [B, residual]
    exact_mod_cast false_prefix_le_filtered_primitive_tripling label halve odd_step base x covered (misses x)
  obtain ⟨x, lower, top, many⟩ := relative_tripling_failures_from_primitive_source_count B residual counts transfer large init before
  refine ⟨x, lower, top, ?_⟩
  have clear : 9 * B x < 20 * residual x := by linarith
  dsimp only [B, residual] at clear
  exact_mod_cast clear

theorem least_false_forces_tripling_failures_with_all_ancestors_true (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ 447 * (falseStartPrefix label x).card <
      1000 * (uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) x).card := by
  let B (n : Nat) : ℚ := (falseStartPrefix label n).card
  let residual (n : Nat) : ℚ := (uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) n).card
  obtain ⟨counts, init, before⟩ := false_prefix_rational_counts label (by omega) first skip
  obtain ⟨x, lower, squared, b_pos, scale⟩ := cubic_peak_with_scale_bounds B counts (by omega) init before
  have budget := cubic_peak_parent_budget B (large.trans lower) b_pos scale
  have exception := ancestor_exceptions_at_cubic_peak label halve odd_step b_pos.le scale
  have transfer : B x ≤ B (x / 2) + B ((x - 1) / 2) + B ((2 * x + 1) / 3) +
      (((primitiveFalsePrefix label x).filter (fun n => falseDyadicAncestorCovered label n = true)).card : ℚ) + residual x := by
    dsimp only [B, residual]
    exact_mod_cast false_prefix_le_partitioned_primitive_tripling label halve odd_step base x
      (falseDyadicAncestorCovered label)
  have clear : 447 * B x < 1000 * residual x := by
    change _ ≤ (3 / 1024 : ℚ) * B x at exception
    linarith
  refine ⟨x, lower, squared, ?_⟩
  dsimp only [B, residual] at clear
  exact_mod_cast clear

theorem least_false_forces_many_directed_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n₀ : Nat} (large : 500 ≤ n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      (falseStartPrefix label x).card < 18 * (oddTriplingFailurePrefix label ((2 * x + 1) / 3)).card := by
  obtain ⟨x, lower, top, many⟩ := least_false_forces_tripling_failures_above_nine_twentieths
    label halve odd_step base large first skip
  exact ⟨x, lower, top, by omega⟩

end CollatzResearch

#print axioms CollatzResearch.least_false_forces_many_directed_failures
#print axioms CollatzResearch.least_false_forces_tripling_failures_above_nine_twentieths
#print axioms CollatzResearch.least_false_forces_quarter_filtered_tripling_failures
#print axioms CollatzResearch.least_false_forces_filtered_primitive_tripling_failures
#print axioms CollatzResearch.least_false_forces_tripling_failures_with_all_ancestors_true
