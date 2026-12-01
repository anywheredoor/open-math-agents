import RelativeResidueDiscrepancy
import Mathlib.Data.Finset.Prod

namespace CollatzResearch

open scoped BigOperators

/-- Prefix weight of starts whose aligned block anchor has zero weight. -/
def labelDyadicMismatch (label : Nat → ℚ) (block X : Nat) : ℚ :=
  ∑ n ∈ (Finset.range (X + 1)).filter (fun n => label (n / block) = 0), label n

theorem label_prefix_le_dyadic_mismatch (label : Nat → ℚ)
    (binary : ∀ n, label n = 0 ∨ label n = 1) (block X : Nat) (positive : 0 < block) :
    labelPrefixCount label X ≤
      (block : ℚ) * labelPrefixCount label (X / block) + labelDyadicMismatch label block X := by
  let starts := (Finset.range (X + 1)).filter (fun n => label (n / block) ≠ 0)
  let anchors := (Finset.range (X / block + 1)).filter (fun q => label q ≠ 0)
  have cards : starts.card ≤ (anchors ×ˢ Finset.range block).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n / block, n % block))
    · intro n member
      obtain ⟨inside, labeled⟩ := Finset.mem_filter.mp member
      have le : n ≤ X := Nat.le_of_lt_succ (Finset.mem_range.mp inside)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right le)), labeled⟩, Finset.mem_range.mpr (Nat.mod_lt n positive)⟩
    · intro n _ m _ eq
      have quot := congrArg Prod.fst eq
      have rem := congrArg Prod.snd eq
      change n / block = m / block at quot
      change n % block = m % block at rem
      calc
        n = n % block + block * (n / block) := (Nat.mod_add_div n block).symm
        _ = m % block + block * (m / block) := by rw [quot, rem]
        _ = m := Nat.mod_add_div m block
  have anchor_mass : (anchors.card : ℚ) = labelPrefixCount label (X / block) := by
    calc
      _ = ∑ q ∈ anchors, (1 : ℚ) := by simp
      _ = _ := by
        simp only [anchors, labelPrefixCount, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q _
        rcases binary q with value | value <;> simp [value]
  have start_mass : (∑ n ∈ starts, label n) ≤ (starts.card : ℚ) := by
    rw [← show (∑ n ∈ starts, (1 : ℚ)) = (starts.card : ℚ) by simp]
    apply Finset.sum_le_sum
    intro n _
    rcases binary n with zero | one <;> linarith
  have card_cast : (starts.card : ℚ) ≤ (anchors.card : ℚ) * block := by
    rw [Finset.card_product, Finset.card_range] at cards
    exact_mod_cast cards
  have split_mass : labelDyadicMismatch label block X + (∑ n ∈ starts, label n) =
      labelPrefixCount label X := by
    exact Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1))
      (fun n => label (n / block) = 0) label
  rw [anchor_mass, mul_comm] at card_cast
  linarith

theorem label_dyadic_mismatch_of_scale (label : Nat → ℚ)
    (binary : ∀ n, label n = 0 ∨ label n = 1) (zero : label 0 = 0)
    {X : Nat} (positive_X : 0 < X)
    (peak : ∀ Y, squaredDensity (labelPrefixCount label) Y ≤
      squaredDensity (labelPrefixCount label) X)
    {block : Nat} (positive_block : 0 < block)
    {a : ℚ} (nonnegative : 0 ≤ a) (cube : (1 / (block : ℚ)) ^ 3 ≤ a ^ 2) :
    (1 - block * a) * labelPrefixCount label X ≤ labelDyadicMismatch label block X := by
  have weight_nonnegative (n : Nat) : 0 ≤ labelPrefixCount label n :=
    Finset.sum_nonneg fun i _ => by rcases binary i with h | h <;> simp [h]
  have zero_mass : labelPrefixCount label 0 = 0 := by simp [labelPrefixCount, zero]
  have size : ((X / block : Nat) : ℚ) ≤ (1 / (block : ℚ)) * X := by
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ (by exact_mod_cast positive_block)).2
    exact_mod_cast Nat.div_mul_le_self X block
  have shrink := prefix_scale_bound (labelPrefixCount label) weight_nonnegative zero_mass
    positive_X (peak (X / block)) nonnegative size cube
  have partition := label_prefix_le_dyadic_mismatch label binary block X positive_block
  have absorbed := mul_le_mul_of_nonneg_left shrink (show 0 ≤ (block : ℚ) by positivity)
  linarith

/-- At a prefix maximum, at most a fraction `2⁻ʲ` of positive weight
can sit in the blocks of size `4^j` whose anchors have positive weight. -/
theorem label_dyadic_mismatch_at_peak (label : Nat → ℚ)
    (binary : ∀ n, label n = 0 ∨ label n = 1) (zero : label 0 = 0)
    {X : Nat} (positive : 0 < X)
    (peak : ∀ Y, squaredDensity (labelPrefixCount label) Y ≤
      squaredDensity (labelPrefixCount label) X) (j : Nat) :
    (1 - (1 / 2 : ℚ) ^ j) * labelPrefixCount label X ≤ labelDyadicMismatch label (4 ^ j) X := by
  have cube : (1 / (((4 ^ j : Nat) : ℚ))) ^ 3 ≤ ((1 / 8 : ℚ) ^ j) ^ 2 := by
    push_cast
    rw [← one_div_pow]
    calc
      _ = ((1 / 4 : ℚ) ^ 3) ^ j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 3]
      _ = ((1 / 8 : ℚ) ^ 2) ^ j := by norm_num
      _ ≤ ((1 / 8 : ℚ) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
  have shrink := label_dyadic_mismatch_of_scale label binary zero positive peak
    (block := 4 ^ j) (by positivity) (show 0 ≤ (1 / 8 : ℚ) ^ j by positivity) cube
  have coeff : ((4 ^ j : Nat) : ℚ) * (1 / 8 : ℚ) ^ j = (1 / 2 : ℚ) ^ j := by
    push_cast
    rw [← mul_pow]
    norm_num
  rwa [coeff] at shrink

theorem label_adjacent_mismatch_at_peak (label : Nat → ℚ)
    (binary : ∀ n, label n = 0 ∨ label n = 1) (zero : label 0 = 0)
    {X : Nat} (positive : 0 < X)
    (peak : ∀ Y, squaredDensity (labelPrefixCount label) Y ≤
      squaredDensity (labelPrefixCount label) X) :
    (3661 / 12500 : ℚ) * labelPrefixCount label X ≤ labelDyadicMismatch label 2 X := by
  have bound := label_dyadic_mismatch_of_scale label binary zero positive peak
    (block := 2) (by decide) (show 0 ≤ (8839 / 25000 : ℚ) by norm_num) (by norm_num)
  norm_num at bound ⊢
  exact bound

/-- Prefix weights obey the union bound for the complements of two predicates. -/
theorem label_prefix_intersection_le_loss (label : Nat → ℚ) (nonnegative : ∀ n, 0 ≤ label n)
    (X : Nat) (p q : Nat → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ n ∈ (Finset.range (X + 1)).filter p, label n) +
        (∑ n ∈ (Finset.range (X + 1)).filter q, label n) ≤
      labelPrefixCount label X +
        ∑ n ∈ (Finset.range (X + 1)).filter (fun n => p n ∧ q n), label n := by
  simp only [labelPrefixCount, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  by_cases hp : p n <;> by_cases hq : q n <;> simp [hp, hq, nonnegative n]

#print axioms label_dyadic_mismatch_at_peak
#print axioms label_adjacent_mismatch_at_peak

end CollatzResearch
