import RelativeResidueDiscrepancy

namespace CollatzResearch

open scoped BigOperators

def shortcutOddResidues (k o : Nat) : Finset Nat :=
  (Finset.range (2 ^ k)).filter (fun r => oddSteps k r = o)

def shortcutImageFibre (k o targetResidue : Nat) : Finset Nat :=
  (shortcutOddResidues k o).filter (fun r => targetResidue = ((shortcut^[k]) r) % 3 ^ o)

/-- A uniform bound on the number of binary branches above each ternary
image class bounds the labelled mass at a prescribed odd count. -/
theorem invariant_label_odd_count_fibre_le (label : Nat → ℚ)
    (nonnegative : ∀ n, 0 ≤ label n) (stable : ∀ n, label (shortcut n) = label n)
    {k o X Y M : Nat} (cutoff : ∀ r ∈ shortcutOddResidues k o, shortcutBranchCutoff k r X ≤ Y)
    (fibres : ∀ j < 3 ^ o, (shortcutImageFibre k o j).card ≤ M) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => oddSteps k n = o), label n) ≤
      (M : ℚ) * labelPrefixCount label Y := by
  let starts := (Finset.range (X + 1)).filter (fun n => oddSteps k n = o)
  let branches := shortcutOddResidues k o
  let period := (3 : Nat) ^ o
  have same_count (n : Nat) : oddSteps k n = oddSteps k (n % 2 ^ k) := by
    have translated := (shortcut_translate_odd_count k (n % 2 ^ k) (n / 2 ^ k)).1
    rw [Nat.mod_add_div] at translated
    exact translated
  have maps (n : Nat) (member : n ∈ starts) : n % 2 ^ k ∈ branches := by
    obtain ⟨_, count⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), (same_count n).symm.trans count⟩
  have branch (r : Nat) (hr : r ∈ branches) :
      (∑ n ∈ starts.filter (fun n => n % 2 ^ k = r), label n) ≤
        labelResiduePrefixCount label period (((shortcut^[k]) r) % period) Y := by
    have count := (Finset.mem_filter.mp hr).2
    have input : starts.filter (fun n => n % 2 ^ k = r) =
        (Finset.range (X + 1)).filter (fun n => n % 2 ^ k = r) := by
      ext n
      simp only [starts, Finset.mem_filter]
      constructor
      · rintro ⟨⟨in_range, _⟩, fit⟩
        exact ⟨in_range, fit⟩
      · rintro ⟨in_range, fit⟩
        exact ⟨⟨in_range, (same_count n).trans (fit.symm ▸ count)⟩, fit⟩
    have image := shortcut_residue_prefix_count_le label nonnegative stable k r X
    change (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % 2 ^ k = r), label n) ≤
      labelResiduePrefixCount label (3 ^ oddSteps k r) (((shortcut^[k]) r) % 3 ^ oddSteps k r)
        (shortcutBranchCutoff k r X) at image
    rw [count] at image
    rw [input]
    apply image.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n member
      obtain ⟨range, congruent⟩ := Finset.mem_filter.mp member
      have limit := cutoff r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp range; omega), congruent⟩
    · intro n _ _
      exact nonnegative n
  calc
    _ = ∑ r ∈ branches, ∑ n ∈ starts.filter (fun n => n % 2 ^ k = r), label n :=
      (Finset.sum_fiberwise_of_maps_to maps label).symm
    _ ≤ ∑ r ∈ branches, labelResiduePrefixCount label period (((shortcut^[k]) r) % period) Y :=
      Finset.sum_le_sum branch
    _ = ∑ n ∈ Finset.range (Y + 1), ((shortcutImageFibre k o (n % period)).card : ℚ) * label n := by
      simp only [labelResiduePrefixCount, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter]
      change (∑ _r ∈ shortcutImageFibre k o (n % period), label n) = _
      simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range (Y + 1), (M : ℚ) * label n := by
      apply Finset.sum_le_sum
      intro n _
      have small : n % period < 3 ^ o := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have bound := fibres (n % period) small
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (nonnegative n)
    _ = _ := (Finset.mul_sum ..).symm

private theorem six_step_fibre_bounds (j : Fin 9) :
    (shortcutImageFibre 6 0 j).card ≤ 1 ∧ (shortcutImageFibre 6 1 j).card ≤ 3 ∧
      (shortcutImageFibre 6 2 j).card ≤ 4 := by
  revert j
  decide

/-- Collapsing fibres with zero, one, or two odd steps leaves most of the
labelled mass on branches with at least three odd steps. -/
theorem six_step_odd_majority_at_peak (label : Nat → ℚ) (nonnegative : ∀ n, 0 ≤ label n)
    (stable : ∀ n, label (shortcut n) = label n) (zero : labelPrefixCount label 0 = 0)
    {X : Nat} (large : 1000 ≤ X) (positive : 0 < labelPrefixCount label X)
    (peak : ∀ Y, squaredDensity (labelPrefixCount label) Y ≤ squaredDensity (labelPrefixCount label) X) :
    (3 / 4 : ℚ) * labelPrefixCount label X <
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => 3 ≤ oddSteps 6 n), label n := by
  let B := labelPrefixCount label
  let mass (o : Nat) := ∑ n ∈ (Finset.range (X + 1)).filter (fun n => oddSteps 6 n = o), label n
  have count_nonnegative (Y : Nat) : 0 ≤ B Y := Finset.sum_nonneg (fun n _ => nonnegative n)
  have caps (r o : Nat) (member : r ∈ shortcutOddResidues 6 o) :
      64 * (shortcutBranchCutoff 6 r X + 1) ≤ 3 ^ o * (X + 2 ^ (6 - o)) := by
    obtain ⟨below, count⟩ := Finset.mem_filter.mp member
    have bound := Finset.mem_range.mp below
    have fit : r ≤ X := by norm_num at bound; omega
    have envelope := shortcut_branch_shifted_cutoff_bound 6 fit
    simpa [count] using envelope
  have a₀ : mass 0 ≤ B (X / 64) := by
    have bound := invariant_label_odd_count_fibre_le label nonnegative stable (X := X) (Y := X / 64) (M := 1)
      (k := 6) (o := 0) (fun r member => by have cap := caps r 0 member; norm_num at cap; omega)
      (fun j below => (six_step_fibre_bounds ⟨j, by norm_num at below; omega⟩).1)
    simpa [mass, B] using bound
  have a₁ : mass 1 ≤ 3 * B ((3 * X + 32) / 64) := by
    simpa [mass, B] using invariant_label_odd_count_fibre_le label nonnegative stable (X := X)
      (Y := (3 * X + 32) / 64) (M := 3) (k := 6) (o := 1)
      (fun r member => by have cap := caps r 1 member; norm_num at cap; omega)
      (fun j below => (six_step_fibre_bounds ⟨j, by norm_num at below; omega⟩).2.1)
  have a₂ : mass 2 ≤ 4 * B ((9 * X + 80) / 64) := by
    simpa [mass, B] using invariant_label_odd_count_fibre_le label nonnegative stable (X := X)
      (Y := (9 * X + 80) / 64) (M := 4) (k := 6) (o := 2)
      (fun r member => by have cap := caps r 2 member; norm_num at cap; omega)
      (fun j below => (six_step_fibre_bounds ⟨j, below⟩).2.2)
  have large_cast : (1000 : ℚ) ≤ X := by exact_mod_cast large
  have base_scale : ((X / 64 : Nat) : ℚ) ≤ (1 / 64 : ℚ) * X := by
    have cast : 64 * ((X / 64 : Nat) : ℚ) ≤ (X : ℚ) := by exact_mod_cast (show 64 * (X / 64) ≤ X by omega)
    linarith
  have one_scale : (((3 * X + 32) / 64 : Nat) : ℚ) ≤ (379 / 8000 : ℚ) * X := by
    have cast : 64 * (((3 * X + 32) / 64 : Nat) : ℚ) ≤ 3 * (X : ℚ) + 32 := by
      exact_mod_cast (show 64 * ((3 * X + 32) / 64) ≤ 3 * X + 32 by omega)
    linarith
  have two_scale : (((9 * X + 80) / 64 : Nat) : ℚ) ≤ (227 / 1600 : ℚ) * X := by
    have cast : 64 * (((9 * X + 80) / 64 : Nat) : ℚ) ≤ 9 * (X : ℚ) + 80 := by
      exact_mod_cast (show 64 * ((9 * X + 80) / 64) ≤ 9 * X + 80 by omega)
    linarith
  have b₀ := prefix_scale_bound B count_nonnegative zero (by omega : 0 < X) (peak (X / 64))
    (show 0 ≤ (1 / 512 : ℚ) by norm_num) base_scale (by norm_num)
  have b₁ := prefix_scale_bound B count_nonnegative zero (by omega : 0 < X) (peak ((3 * X + 32) / 64))
    (show 0 ≤ (1032 / 100000 : ℚ) by norm_num) one_scale (by norm_num)
  have b₂ := prefix_scale_bound B count_nonnegative zero (by omega : 0 < X) (peak ((9 * X + 80) / 64))
    (show 0 ≤ (5345 / 100000 : ℚ) by norm_num) two_scale (by norm_num)
  let light := (Finset.range (X + 1)).filter (fun n => oddSteps 6 n < 3)
  have maps (n : Nat) (member : n ∈ light) : oddSteps 6 n ∈ Finset.range 3 :=
    Finset.mem_range.mpr (Finset.mem_filter.mp member).2
  have light_eq : (∑ n ∈ light, label n) = mass 0 + mass 1 + mass 2 := by
    have fibres := (Finset.sum_fiberwise_of_maps_to maps label).symm
    have same (o : Nat) (ho : o ∈ Finset.range 3) :
        light.filter (fun n => oddSteps 6 n = o) = (Finset.range (X + 1)).filter (fun n => oddSteps 6 n = o) := by
      ext n
      simp only [light, Finset.mem_filter]
      have limit := Finset.mem_range.mp ho
      constructor
      · rintro ⟨⟨range, _⟩, count⟩; exact ⟨range, count⟩
      · rintro ⟨range, count⟩; exact ⟨⟨range, count ▸ limit⟩, count⟩
    rw [fibres]
    calc
      _ = ∑ o ∈ Finset.range 3, mass o := Finset.sum_congr rfl (fun o ho => by simp [same o ho, mass])
      _ = _ := by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have split : (∑ n ∈ light, label n) + (∑ n ∈ (Finset.range (X + 1)).filter (fun n => 3 ≤ oddSteps 6 n), label n) = B X := by
    simpa only [light, B, labelPrefixCount, not_lt] using Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1))
      (fun n => oddSteps 6 n < 3) label
  change 0 < B X at positive
  rw [light_eq] at split
  change (3 / 4 : ℚ) * B X < _
  linarith

end CollatzResearch

#print axioms CollatzResearch.invariant_label_odd_count_fibre_le
#print axioms CollatzResearch.six_step_odd_majority_at_peak
