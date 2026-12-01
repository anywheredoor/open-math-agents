import NaturalDensityTransport
import GrowingResidueTransport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CollatzResearch

open scoped BigOperators

def squaredDensity (B : Nat → ℚ) (n : Nat) : ℚ := (B n) ^ 2 / (n : ℚ) ^ 3

theorem prefix_scale_bound (B : Nat → ℚ) (nonneg : ∀ n, 0 ≤ B n) (zero : B 0 = 0)
    {n x : Nat} (pos : 0 < x) (peak : squaredDensity B n ≤ squaredDensity B x)
    {c a : ℚ} (a_nonneg : 0 ≤ a) (size : (n : ℚ) ≤ c * x) (cubed : c ^ 3 ≤ a ^ 2) :
    B n ≤ a * B x := by
  by_cases n_zero : n = 0
  · rw [n_zero, zero]
    exact mul_nonneg a_nonneg (nonneg x)
  have nx : (n : ℚ) / x ≤ c := (div_le_iff₀ (by exact_mod_cast pos)).2 size
  have cross : (B n) ^ 2 * (x : ℚ) ^ 3 ≤ (B x) ^ 2 * (n : ℚ) ^ 3 := by
    exact (div_le_div_iff₀ (by positivity) (by positivity)).1 peak
  have square : (B n) ^ 2 ≤ (a * B x) ^ 2 := by
    calc
      _ ≤ (B x) ^ 2 * (n : ℚ) ^ 3 / (x : ℚ) ^ 3 := (le_div_iff₀ (by positivity)).2 cross
      _ = (B x) ^ 2 * ((n : ℚ) / x) ^ 3 := by rw [div_pow, mul_div_assoc]
      _ ≤ (B x) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) nx 3).trans cubed) (by positivity)
      _ = _ := by ring
  exact (sq_le_sq₀ (nonneg n) (mul_nonneg a_nonneg (nonneg x))).1 square

private theorem prefix_score_tail (B : Nat → ℚ) (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    {n : Nat} (positive : 0 < n) : squaredDensity B n ≤ 1 / (n : ℚ) := by
  unfold squaredDensity
  calc
    _ ≤ (n : ℚ) ^ 2 / (n : ℚ) ^ 3 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (count n).1 (count n).2 2) (by positivity)
    _ = _ := by
      have nonzero : (n : ℚ) ≠ 0 := by positivity
      field_simp [nonzero]

/-- A nonzero invariant count with least support `n₀` forces a relative
excess in residue two at a cutoff controlled by `n₀`. -/
private theorem relative_residue_discrepancy_at_peak (B B₂ : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    (transport : ∀ x, B x = B (x / 2) + B₂ ((3 * x + 1) / 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ≤ n₀ ^ 3 ∧ 0 < B x ∧ (∀ y, squaredDensity B y ≤ squaredDensity B x) ∧
      (351 : ℚ) / 1000 * B ((3 * x + 1) / 2) < B₂ ((3 * x + 1) / 2) := by
  classical
  let cutoffs := (Finset.range (n₀ ^ 3 + 1)).filter (n₀ ≤ ·)
  have self : n₀ ∈ cutoffs := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_self_pow (by decide) _)), le_rfl⟩
  obtain ⟨x, member, largest⟩ := Finset.exists_max_image cutoffs (squaredDensity B) ⟨n₀, self⟩
  obtain ⟨bounded, lower⟩ := Finset.mem_filter.mp member
  have upper : x ≤ n₀ ^ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp bounded)
  have init : 1 / (n₀ : ℚ) ^ 3 ≤ squaredDensity B n₀ := by
    unfold squaredDensity
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have peak : ∀ y, squaredDensity B y ≤ squaredDensity B x := by
    intro y
    by_cases small : y < n₀
    · simp only [squaredDensity, skip y small, zero_pow (by decide : 2 ≠ 0), zero_div]
      exact div_nonneg (by positivity) (by positivity)
    by_cases large : n₀ ^ 3 < y
    · have yl : (n₀ : ℚ) ^ 3 ≤ y := by exact_mod_cast (Nat.le_of_lt large)
      exact (prefix_score_tail B count (by omega : 0 < y)).trans
        ((one_div_le_one_div_of_le (by positivity) yl).trans (init.trans (largest n₀ self)))
    · exact largest y (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
  have x_pos : 0 < x := by omega
  have count_pos : 0 < B x := by
    have score_pos : 0 < squaredDensity B x := lt_of_lt_of_le (by positivity)
      (init.trans (largest n₀ self))
    by_contra! zero_count
    have becomes_zero : B x = 0 := le_antisymm zero_count (count x).1
    simp [squaredDensity, becomes_zero] at score_pos
  let y := (3 * x + 1) / 2
  have even_size : ((x / 2 : Nat) : ℚ) ≤ (1 / 2 : ℚ) * x := by
    have half : 2 * (x / 2) ≤ x := by omega
    have cast : 2 * ((x / 2 : Nat) : ℚ) ≤ (x : ℚ) := by exact_mod_cast half
    linarith
  have odd_size : (y : ℚ) ≤ (1501 / 1000 : ℚ) * x := by
    have twice : 2 * y ≤ 3 * x + 1 := by dsimp [y]; omega
    have cast : 2 * (y : ℚ) ≤ 3 * (x : ℚ) + 1 := by exact_mod_cast twice
    have big : (500 : ℚ) ≤ x := by exact_mod_cast (size.trans lower)
    linarith
  have zero : B 0 = 0 := skip 0 (by omega)
  have even_part := prefix_scale_bound B (fun n => (count n).1) zero x_pos
    (peak (x / 2)) (show 0 ≤ (354 / 1000 : ℚ) by norm_num) even_size (by norm_num)
  have odd_part := prefix_scale_bound B (fun n => (count n).1) zero x_pos
    (peak y) (show 0 ≤ (184 / 100 : ℚ) by norm_num) odd_size (by norm_num)
  refine ⟨x, lower, upper, count_pos, peak, ?_⟩
  change (351 : ℚ) / 1000 * B y < B₂ y
  by_contra! small
  have step : B x = B (x / 2) + B₂ y := transport x
  linarith

theorem relative_residue_discrepancy (B B₂ : Nat → ℚ)
    (count : ∀ n, 0 ≤ B n ∧ B n ≤ n)
    (transport : ∀ x, B x = B (x / 2) + B₂ ((3 * x + 1) / 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : 1 ≤ B n₀) (skip : ∀ n < n₀, B n = 0) :
    ∃ x, n₀ ≤ x ∧ x ≤ n₀ ^ 3 ∧ (351 : ℚ) / 1000 * B ((3 * x + 1) / 2) < B₂ ((3 * x + 1) / 2) := by
  obtain ⟨x, lower, upper, _, _, excess⟩ :=
    relative_residue_discrepancy_at_peak B B₂ count transport size first skip
  exact ⟨x, lower, upper, excess⟩

def labelPrefixCount (label : Nat → ℚ) (N : Nat) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), label n

def labelResidueTwoCount (label : Nat → ℚ) (N : Nat) : ℚ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % 3 = 2), label n

def labelResiduePrefixCount (label : Nat → ℚ) (modulus residue X : Nat) : ℚ :=
  ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % modulus = residue), label n

private theorem label_residue_prefix_mono (label : Nat → ℚ) (nonnegative : ∀ n, 0 ≤ label n)
    (modulus residue : Nat) {X Y : Nat} (le : X ≤ Y) :
    labelResiduePrefixCount label modulus residue X ≤ labelResiduePrefixCount label modulus residue Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n member
    obtain ⟨range, congruent⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp range; omega), congruent⟩
  · intro n _ _
    exact nonnegative n

/-- The four two-step shortcut branches separate into a plain prefix,
two unit residues modulo three, and residue eight modulo nine. -/
theorem invariant_label_two_step_prefix_le (label : Nat → ℚ) (nonnegative : ∀ n, 0 ≤ label n)
    (stable : ∀ n, label (shortcut n) = label n) {X : Nat} (large : 3 ≤ X) :
    labelPrefixCount label X ≤ labelPrefixCount label (X / 4) +
      labelResiduePrefixCount label 3 1 ((3 * X + 2) / 4) +
      labelResiduePrefixCount label 3 2 ((3 * X + 2) / 4) +
      labelResiduePrefixCount label 9 8 ((9 * X + 5) / 4) := by
  let band (r : Nat) := labelResiduePrefixCount label 4 r X
  have maps (n : Nat) (_ : n ∈ Finset.range (X + 1)) : n % 4 ∈ Finset.range 4 :=
    Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have split : labelPrefixCount label X = band 0 + band 1 + band 2 + band 3 := by
    have fibers : labelPrefixCount label X = ∑ r ∈ Finset.range 4, band r :=
      (Finset.sum_fiberwise_of_maps_to maps label).symm
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] using fibers
  have a₀ : band 0 ≤ labelPrefixCount label (X / 4) := by
    have bound := shortcut_residue_prefix_count_le label nonnegative stable 2 0 X
    change band 0 ≤ labelResiduePrefixCount label 1 0 (0 + 1 * ((X - 0) / 4)) at bound
    simpa [labelResiduePrefixCount, labelPrefixCount, Nat.mod_one] using bound
  have a₁ : band 1 ≤ labelResiduePrefixCount label 3 1 ((3 * X + 2) / 4) := by
    have bound := shortcut_residue_prefix_count_le label nonnegative stable 2 1 X
    change band 1 ≤ labelResiduePrefixCount label 3 1 (1 + 3 * ((X - 1) / 4)) at bound
    exact bound.trans (label_residue_prefix_mono label nonnegative 3 1 (by omega))
  have a₂ : band 2 ≤ labelResiduePrefixCount label 3 2 ((3 * X + 2) / 4) := by
    have bound := shortcut_residue_prefix_count_le label nonnegative stable 2 2 X
    change band 2 ≤ labelResiduePrefixCount label 3 2 (2 + 3 * ((X - 2) / 4)) at bound
    exact bound.trans (label_residue_prefix_mono label nonnegative 3 2 (by omega))
  have a₃ : band 3 ≤ labelResiduePrefixCount label 9 8 ((9 * X + 5) / 4) := by
    have bound := shortcut_residue_prefix_count_le label nonnegative stable 2 3 X
    change band 3 ≤ labelResiduePrefixCount label 9 8 (8 + 9 * ((X - 3) / 4)) at bound
    exact bound.trans (label_residue_prefix_mono label nonnegative 9 8 (by omega))
  rw [split]
  exact add_le_add (add_le_add (add_le_add a₀ a₁) a₂) a₃

/-- A unit share above 72 percent forces some unit residue modulo nine
to contain more than 12 percent of the same labelled prefix. -/
theorem unit_residue_nine_excess (label : Nat → ℚ) (X : Nat)
    (excess : (18 : ℚ) / 25 * labelPrefixCount label X <
      labelResiduePrefixCount label 3 1 X + labelResiduePrefixCount label 3 2 X) :
    ∃ r, r < 9 ∧ r % 3 ≠ 0 ∧ (3 : ℚ) / 25 * labelPrefixCount label X <
      labelResiduePrefixCount label 9 r X := by
  let sites := (Finset.range (X + 1)).filter (fun n => n % 3 ≠ 0)
  let residues := (Finset.range 9).filter (fun r => r % 3 ≠ 0)
  let first := (Finset.range (X + 1)).filter (fun n => n % 3 = 1)
  let second := (Finset.range (X + 1)).filter (fun n => n % 3 = 2)
  have union : first ∪ second = sites := by
    ext n
    simp only [first, second, sites, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨range, one⟩ | ⟨range, two⟩) <;> exact ⟨range, by omega⟩
    · rintro ⟨range, unit⟩
      by_cases one : n % 3 = 1
      · exact Or.inl ⟨range, one⟩
      · exact Or.inr ⟨range, by omega⟩
  have disjoint : Disjoint first second := Finset.disjoint_left.mpr (by
    intro n a b
    have left := (Finset.mem_filter.mp a).2
    have right := (Finset.mem_filter.mp b).2
    omega)
  have maps (n : Nat) (member : n ∈ sites) : n % 9 ∈ residues := by
    have unit := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      by rwa [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)]⟩
  have partition : labelResiduePrefixCount label 3 1 X + labelResiduePrefixCount label 3 2 X =
      ∑ r ∈ residues, labelResiduePrefixCount label 9 r X := by
    calc
      _ = ∑ n ∈ sites, label n := by
        change (∑ n ∈ first, label n) + (∑ n ∈ second, label n) = ∑ n ∈ sites, label n
        rw [← union, Finset.sum_union disjoint]
      _ = ∑ r ∈ residues, ∑ n ∈ sites.filter (fun n => n % 9 = r), label n :=
        (Finset.sum_fiberwise_of_maps_to maps label).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        unfold labelResiduePrefixCount
        have same : sites.filter (fun n => n % 9 = r) =
            (Finset.range (X + 1)).filter (fun n => n % 9 = r) := by
          ext n
          simp only [sites, Finset.mem_filter]
          constructor
          · rintro ⟨⟨range, _⟩, eq⟩
            exact ⟨range, eq⟩
          · rintro ⟨range, eq⟩
            have unit := (Finset.mem_filter.mp hr).2
            have moduli := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)
            rw [eq] at moduli
            exact ⟨⟨range, by rwa [← moduli]⟩, eq⟩
        rw [same]
  by_contra! all
  have upper := Finset.sum_le_sum (s := residues) (fun r hr =>
    all r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2)
  have count : residues.card = 6 := by decide
  rw [Finset.sum_const, count, nsmul_eq_mul] at upper
  rw [partition] at excess
  linarith

private theorem label_prefix_count_le_index (label : Nat → ℚ) (values : ∀ n, label n ≤ 1)
    (zero : label 0 = 0) (n : Nat) : labelPrefixCount label n ≤ n := by
  induction n with
  | zero => simp [labelPrefixCount, zero]
  | succ n ih =>
    unfold labelPrefixCount at ih ⊢
    rw [Finset.sum_range_succ]
    push_cast
    linarith [values (n + 1)]

private theorem invariant_label_relative_residue_discrepancy_at_peak (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0) :
    ∃ x, n₀ ≤ x ∧ x ≤ n₀ ^ 3 ∧ 0 < labelPrefixCount label x ∧
      (∀ y, squaredDensity (labelPrefixCount label) y ≤ squaredDensity (labelPrefixCount label) x) ∧
      (351 : ℚ) / 1000 * labelPrefixCount label ((3 * x + 1) / 2) <
        labelResidueTwoCount label ((3 * x + 1) / 2) := by
  have upper := label_prefix_count_le_index label (fun n => (values n).2) (skip 0 (by omega))
  refine relative_residue_discrepancy_at_peak (labelPrefixCount label) (labelResidueTwoCount label)
    (fun n => ⟨Finset.sum_nonneg (fun k _ => (values k).1), upper n⟩)
    (invariant_label_prefix_transport_inclusive label halve odd) size ?_ ?_
  · rw [← first]
    exact Finset.single_le_sum (fun k _ => (values k).1) (Finset.mem_range.mpr (Nat.lt_succ_self n₀))
  · intro n hn
    exact Finset.sum_eq_zero (fun k member => skip k (by have := Finset.mem_range.mp member; omega))

theorem invariant_label_relative_residue_discrepancy (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0) :
    ∃ x, n₀ ≤ x ∧ x ≤ n₀ ^ 3 ∧
      (351 : ℚ) / 1000 * labelPrefixCount label ((3 * x + 1) / 2) <
        labelResidueTwoCount label ((3 * x + 1) / 2) := by
  obtain ⟨x, lower, upper, _, _, excess⟩ :=
    invariant_label_relative_residue_discrepancy_at_peak label values halve odd size first skip
  exact ⟨x, lower, upper, excess⟩

/-- First-band growth pushes the residue discrepancy witness beyond the
first band, because that growth is incompatible with the maximizing score. -/
theorem invariant_label_relative_residue_discrepancy_after_first_band (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0)
    (growth : ∀ x, 2 * x + 1 < 3 * n₀ →
      6 * labelPrefixCount label x ≤ labelPrefixCount label (3 * x + 2) +
        labelPrefixCount label ((3 * x + 1) / 4)) :
    ∃ x, 3 * n₀ ≤ 2 * x + 1 ∧ x ≤ n₀ ^ 3 ∧
      (351 : ℚ) / 1000 * labelPrefixCount label ((3 * x + 1) / 2) <
        labelResidueTwoCount label ((3 * x + 1) / 2) := by
  obtain ⟨x, lower, upper, positive, peak, excess⟩ :=
    invariant_label_relative_residue_discrepancy_at_peak label values halve odd size first skip
  refine ⟨x, ?_, upper, excess⟩
  by_contra! band
  let B := labelPrefixCount label
  have nonnegative (n : Nat) : 0 ≤ B n := Finset.sum_nonneg (fun j _ => (values j).1)
  have zero : B 0 = 0 := by simp [B, labelPrefixCount, skip 0 (by omega)]
  have positive_x : 0 < x := by omega
  have big : (500 : ℚ) ≤ x := by exact_mod_cast (size.trans lower)
  have large_side : ((3 * x + 2 : Nat) : ℚ) ≤ (301 / 100 : ℚ) * x := by
    push_cast
    linarith
  have small_side : (((3 * x + 1) / 4 : Nat) : ℚ) ≤ (751 / 1000 : ℚ) * x := by
    have rounded : 4 * ((3 * x + 1) / 4) ≤ 3 * x + 1 := by omega
    have cast : 4 * (((3 * x + 1) / 4 : Nat) : ℚ) ≤ 3 * (x : ℚ) + 1 := by exact_mod_cast rounded
    linarith
  have large_count := prefix_scale_bound B nonnegative zero positive_x (peak (3 * x + 2))
    (show 0 ≤ (525 / 100 : ℚ) by norm_num) large_side (by norm_num)
  have small_count := prefix_scale_bound B nonnegative zero positive_x (peak ((3 * x + 1) / 4))
    (show 0 ≤ (66 / 100 : ℚ) by norm_num) small_side (by norm_num)
  have incompatible : 6 * B x ≤ B (3 * x + 2) + B ((3 * x + 1) / 4) := growth x band
  change 0 < B x at positive
  linarith

/-- Dyadic growth excludes a maximizing cutoff below twice the first
support, and six initial false values bound the cutoff from above. -/
theorem invariant_label_controlled_peak (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0)
    (growth : ∀ x < 2 * n₀, 3 * labelPrefixCount label x ≤ labelPrefixCount label (2 * x + 1))
    (six : 6 ≤ labelPrefixCount label (3 * n₀ + 2)) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧ 0 < labelPrefixCount label x ∧
      (∀ y, squaredDensity (labelPrefixCount label) y ≤ squaredDensity (labelPrefixCount label) x) ∧
      (351 : ℚ) / 1000 * labelPrefixCount label ((3 * x + 1) / 2) <
        labelResidueTwoCount label ((3 * x + 1) / 2) := by
  obtain ⟨x, lower, _, positive, peak, excess⟩ :=
    invariant_label_relative_residue_discrepancy_at_peak label values halve odd size first skip
  let B := labelPrefixCount label
  have nonnegative (n : Nat) : 0 ≤ B n := Finset.sum_nonneg (fun j _ => (values j).1)
  have zero : B 0 = 0 := by simp [B, labelPrefixCount, skip 0 (by omega)]
  have positive_x : 0 < x := by omega
  have big : (500 : ℚ) ≤ x := by exact_mod_cast (size.trans lower)
  have double : 2 * n₀ ≤ x := by
    by_contra! small
    have scale : ((2 * x + 1 : Nat) : ℚ) ≤ (201 / 100 : ℚ) * x := by
      push_cast
      linarith
    have limit := prefix_scale_bound B nonnegative zero positive_x (peak (2 * x + 1))
      (show 0 ≤ (29 / 10 : ℚ) by norm_num) scale (by norm_num)
    have tripled : 3 * B x ≤ B (2 * x + 1) := growth x small
    change 0 < B x at positive
    linarith
  let z := 3 * n₀ + 2
  have capped := label_prefix_count_le_index label (fun n => (values n).2) (skip 0 (by omega))
  have tail := prefix_score_tail B (fun n => ⟨nonnegative n, capped n⟩) positive_x
  have square : (36 : ℚ) ≤ (B z) ^ 2 := calc
    _ = (6 : ℚ) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) six 2
  have at_seed : (36 : ℚ) / (z : ℚ) ^ 3 ≤ squaredDensity B z :=
    div_le_div_of_nonneg_right square (by positivity)
  have reciprocal := at_seed.trans ((peak z).trans tail)
  have cross : (36 : ℚ) * x ≤ (z : ℚ) ^ 3 := by
    have scaled := (div_le_div_iff₀ (by positivity : 0 < (z : ℚ) ^ 3)
      (by positivity : 0 < (x : ℚ))).mp reciprocal
    simpa using scaled
  exact ⟨x, double, by exact_mod_cast cross, positive, peak, excess⟩

theorem invariant_label_relative_residue_discrepancy_after_double (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0)
    (growth : ∀ x < 2 * n₀, 3 * labelPrefixCount label x ≤ labelPrefixCount label (2 * x + 1))
    (six : 6 ≤ labelPrefixCount label (3 * n₀ + 2)) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      (351 : ℚ) / 1000 * labelPrefixCount label ((3 * x + 1) / 2) <
        labelResidueTwoCount label ((3 * x + 1) / 2) := by
  obtain ⟨x, lower, upper, _, _, excess⟩ :=
    invariant_label_controlled_peak label values halve odd size first skip growth six
  exact ⟨x, lower, upper, excess⟩

/-- At the same controlled cutoff, two shortcut steps force an excess of
ternary units at the lower image cutoff or of residue eight modulo nine
at the upper image cutoff. -/
theorem invariant_label_two_step_discrepancy_after_double (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (stable : ∀ n, label (shortcut n) = label n)
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0)
    (growth : ∀ x < 2 * n₀, 3 * labelPrefixCount label x ≤ labelPrefixCount label (2 * x + 1))
    (six : 6 ≤ labelPrefixCount label (3 * n₀ + 2)) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      ((351 : ℚ) / 1000 * labelPrefixCount label ((3 * x + 1) / 2) <
        labelResidueTwoCount label ((3 * x + 1) / 2)) ∧
      ((18 : ℚ) / 25 * labelPrefixCount label ((3 * x + 2) / 4) <
          labelResiduePrefixCount label 3 1 ((3 * x + 2) / 4) +
            labelResiduePrefixCount label 3 2 ((3 * x + 2) / 4) ∨
        (3 : ℚ) / 25 * labelPrefixCount label ((9 * x + 5) / 4) <
          labelResiduePrefixCount label 9 8 ((9 * x + 5) / 4)) := by
  obtain ⟨x, lower, upper, positive, peak, excess⟩ :=
    invariant_label_controlled_peak label values halve odd size first skip growth six
  refine ⟨x, lower, upper, excess, ?_⟩
  by_contra! both
  let B := labelPrefixCount label
  have nonnegative (n : Nat) : 0 ≤ B n := Finset.sum_nonneg (fun j _ => (values j).1)
  have zero : B 0 = 0 := by simp [B, labelPrefixCount, skip 0 (by omega)]
  have x_pos : 0 < x := by omega
  have large : (1000 : ℚ) ≤ x := by exact_mod_cast (show 1000 ≤ x by omega)
  have fourth : ((x / 4 : Nat) : ℚ) ≤ (1 / 4 : ℚ) * x := by
    have cast : 4 * ((x / 4 : Nat) : ℚ) ≤ (x : ℚ) := by
      exact_mod_cast (show 4 * (x / 4) ≤ x by omega)
    linarith
  have low : (((3 * x + 2) / 4 : Nat) : ℚ) ≤ (751 / 1000 : ℚ) * x := by
    have cast : 4 * (((3 * x + 2) / 4 : Nat) : ℚ) ≤ 3 * (x : ℚ) + 2 := by
      exact_mod_cast (show 4 * ((3 * x + 2) / 4) ≤ 3 * x + 2 by omega)
    linarith
  have high : (((9 * x + 5) / 4 : Nat) : ℚ) ≤ (22513 / 10000 : ℚ) * x := by
    have cast : 4 * (((9 * x + 5) / 4 : Nat) : ℚ) ≤ 9 * (x : ℚ) + 5 := by
      exact_mod_cast (show 4 * ((9 * x + 5) / 4) ≤ 9 * x + 5 by omega)
    linarith
  have fourth_count := prefix_scale_bound B nonnegative zero x_pos (peak (x / 4))
    (show 0 ≤ (1 / 8 : ℚ) by norm_num) fourth (by norm_num)
  have low_count := prefix_scale_bound B nonnegative zero x_pos (peak ((3 * x + 2) / 4))
    (show 0 ≤ (651 / 1000 : ℚ) by norm_num) low (by norm_num)
  have high_count := prefix_scale_bound B nonnegative zero x_pos (peak ((9 * x + 5) / 4))
    (show 0 ≤ (3379 / 1000 : ℚ) by norm_num) high (by norm_num)
  have total := invariant_label_two_step_prefix_le label (fun n => (values n).1) stable (X := x) (by omega)
  change 0 < B x at positive
  change B x ≤ B (x / 4) + _ + _ + _ at total
  linarith [both.1, both.2]


end CollatzResearch

#print axioms CollatzResearch.relative_residue_discrepancy
#print axioms CollatzResearch.invariant_label_relative_residue_discrepancy
#print axioms CollatzResearch.invariant_label_relative_residue_discrepancy_after_first_band
#print axioms CollatzResearch.invariant_label_relative_residue_discrepancy_after_double
#print axioms CollatzResearch.invariant_label_two_step_prefix_le
#print axioms CollatzResearch.invariant_label_two_step_discrepancy_after_double
#print axioms CollatzResearch.unit_residue_nine_excess
