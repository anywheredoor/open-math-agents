import RelativeResidueDiscrepancy

namespace CollatzResearch

open scoped BigOperators

/-- At any fixed shortcut clock, the entire prefix transports into the
sum of the ternary image progressions of its binary classes. -/
theorem invariant_label_multistep_prefix_le (label : Nat → ℚ) (nonnegative : ∀ n, 0 ≤ label n)
    (stable : ∀ n, label (shortcut n) = label n) (k X : Nat) :
    labelPrefixCount label X ≤
      ∑ r ∈ Finset.range (2 ^ k), labelResiduePrefixCount label (3 ^ oddSteps k r)
        (((shortcut^[k]) r) % 3 ^ oddSteps k r) (shortcutBranchCutoff k r X) := by
  have maps (n : Nat) (_ : n ∈ Finset.range (X + 1)) : n % 2 ^ k ∈ Finset.range (2 ^ k) :=
    Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have split : labelPrefixCount label X =
      ∑ r ∈ Finset.range (2 ^ k), labelResiduePrefixCount label (2 ^ k) r X :=
    (Finset.sum_fiberwise_of_maps_to maps label).symm
  rw [split]
  exact Finset.sum_le_sum (fun r _ => shortcut_residue_prefix_count_le label nonnegative stable k r X)

private theorem branch_peak_mass_le (B : Nat → ℚ) (nonnegative : ∀ n, 0 ≤ B n) (zero : B 0 = 0)
    {x : Nat} (x_pos : 0 < x) (peak : ∀ y, squaredDensity B y ≤ squaredDensity B x)
    {k r : Nat} (depth : 8 * 2 ^ k ≤ x) (residue : r < 2 ^ k) :
    B (shortcutBranchCutoff k r x) ≤
      (11 / 10 : ℚ) * (26 / 5 : ℚ) ^ oddSteps k r * (17 / 48 : ℚ) ^ k * B x := by
  let y := shortcutBranchCutoff k r x
  let o := oddSteps k r
  have source_bound : r ≤ x := by omega
  have cutoff_bound := shortcut_branch_cutoff_bound k source_bound
  have cast_bound : 3 * (2 ^ k * (y : ℚ)) ≤ 3 ^ o * (3 * (x : ℚ) + 2 ^ k) := by
    exact_mod_cast cutoff_bound
  have room : 8 * (2 : ℚ) ^ k ≤ x := by exact_mod_cast depth
  have scale : (y : ℚ) ≤ ((25 / 24 : ℚ) * 3 ^ o * (1 / 2 : ℚ) ^ k) * x := by
    calc
      _ ≤ 3 ^ o * (3 * (x : ℚ) + 2 ^ k) / (3 * 2 ^ k) := by
        apply (le_div_iff₀ (by positivity)).2
        calc
          _ = 3 * (2 ^ k * (y : ℚ)) := by ring
          _ ≤ _ := cast_bound
      _ ≤ 3 ^ o * ((25 / 8 : ℚ) * x) / (3 * 2 ^ k) := by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        linarith
      _ = _ := by
        rw [one_div_pow]
        have power_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [power_ne]
        ring
  have threes : ((3 : ℚ) ^ o) ^ 3 ≤ ((26 / 5 : ℚ) ^ o) ^ 2 := by
    calc
      _ = ((3 : ℚ) ^ 3) ^ o := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((26 / 5 : ℚ) ^ 2) ^ o := pow_le_pow_left₀ (by norm_num) (by norm_num) o
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have halves : ((1 / 2 : ℚ) ^ k) ^ 3 ≤ ((17 / 48 : ℚ) ^ k) ^ 2 := by
    calc
      _ = ((1 / 2 : ℚ) ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((17 / 48 : ℚ) ^ 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have cubed : ((25 / 24 : ℚ) * 3 ^ o * (1 / 2 : ℚ) ^ k) ^ 3 ≤
      ((11 / 10 : ℚ) * (26 / 5 : ℚ) ^ o * (17 / 48 : ℚ) ^ k) ^ 2 := by
    calc
      _ = (25 / 24 : ℚ) ^ 3 * ((3 : ℚ) ^ o) ^ 3 * ((1 / 2 : ℚ) ^ k) ^ 3 := by ring
      _ ≤ (11 / 10 : ℚ) ^ 2 * ((26 / 5 : ℚ) ^ o) ^ 2 * ((17 / 48 : ℚ) ^ k) ^ 2 :=
        mul_le_mul (mul_le_mul (by norm_num) threes (by positivity) (by positivity)) halves
          (by positivity) (by positivity)
      _ = _ := by ring
  exact prefix_scale_bound B nonnegative zero x_pos (peak y) (by positivity) scale cubed

/-- A controlled cutoff forces growing relative concentration at some
ternary image class for every shortcut depth with enough source width. -/
theorem invariant_label_multistep_discrepancy_after_double (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (stable : ∀ n, label (shortcut n) = label n)
    {n₀ : Nat} (size : 500 ≤ n₀) (first : label n₀ = 1) (skip : ∀ n < n₀, label n = 0)
    (growth : ∀ x < 2 * n₀, 3 * labelPrefixCount label x ≤ labelPrefixCount label (2 * x + 1))
    (six : 6 ≤ labelPrefixCount label (3 * n₀ + 2)) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      ∀ k, 3 ≤ k → 8 * 2 ^ k ≤ x →
      ∀ penalty rate : ℚ, 0 ≤ penalty → 1 ≤ rate →
        rate * (17 / 48 : ℚ) * (1 + (26 / 15 : ℚ) * penalty) = 1 →
      ∃ r < 2 ^ k, 0 < oddSteps k r ∧
        let o := oddSteps k r
        let m := (3 : Nat) ^ o
        let y := shortcutBranchCutoff k r x
        7 * m ≤ y ∧
        ((9 / 10 : ℚ) * rate ^ k * penalty ^ o * labelPrefixCount label y <
          (m : ℚ) * labelResiduePrefixCount label m (((shortcut^[k]) r) % m) y) := by
  obtain ⟨x, lower, upper, positive, peak, _⟩ :=
    invariant_label_controlled_peak label values halve odd size first skip growth six
  refine ⟨x, lower, upper, ?_⟩
  intro k clock depth penalty rate penalty_nonnegative rate_lower normalized
  by_contra missing
  let B := labelPrefixCount label
  let threshold := (9 / 10 : ℚ) * rate ^ k
  let momentWeight := (26 / 15 : ℚ) * penalty
  let coefficient := threshold * (11 / 10 : ℚ) * (17 / 48 : ℚ) ^ k * B x
  let extra := (1 / 200 : ℚ) * B x
  have nonnegative (n : Nat) : 0 ≤ B n := Finset.sum_nonneg (fun j _ => (values j).1)
  have zero : B 0 = 0 := by simp [B, labelPrefixCount, skip 0 (by omega)]
  have x_pos : 0 < x := by omega
  have positive_load (r : Nat) (residue : r < 2 ^ k) (odds_positive : 0 < oddSteps k r) :
      labelResiduePrefixCount label (3 ^ oddSteps k r) (((shortcut^[k]) r) % 3 ^ oddSteps k r)
        (shortcutBranchCutoff k r x) ≤ coefficient * momentWeight ^ oddSteps k r := by
    let o := oddSteps k r
    let m := (3 : Nat) ^ o
    let y := shortcutBranchCutoff k r x
    let mass := labelResiduePrefixCount label m (((shortcut^[k]) r) % m) y
    have cap : (m : ℚ) * mass ≤ threshold * penalty ^ o * B y := by
      apply le_of_not_gt
      intro over
      exact missing ⟨r, residue, odds_positive, shortcut_branch_cutoff_has_width k r x residue depth, over⟩
    have branch := branch_peak_mass_le B nonnegative zero x_pos peak depth residue
    have m_pos : 0 < (m : ℚ) := by dsimp [m]; positivity
    have modulus_cast : (m : ℚ) = (3 : ℚ) ^ o := by simp [m]
    have odds : (penalty ^ o * (26 / 5 : ℚ) ^ o) / (3 : ℚ) ^ o = momentWeight ^ o := by
      rw [← mul_pow, ← div_pow]
      congr 1
      change penalty * (26 / 5 : ℚ) / 3 = (26 / 15 : ℚ) * penalty
      ring
    change mass ≤ coefficient * momentWeight ^ o
    calc
      _ ≤ (threshold * penalty ^ o * B y) / m := (le_div_iff₀ m_pos).2 (by simpa [mul_comm] using cap)
      _ ≤ (threshold * penalty ^ o *
          ((11 / 10 : ℚ) * (26 / 5 : ℚ) ^ o * (17 / 48 : ℚ) ^ k * B x)) / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left branch (by
          have rate_nonnegative : 0 ≤ rate := le_trans (by norm_num) rate_lower
          dsimp [threshold]
          positivity)) m_pos.le
      _ = coefficient * ((penalty ^ o * (26 / 5 : ℚ) ^ o) / (3 : ℚ) ^ o) := by
        rw [modulus_cast]
        dsimp [coefficient]
        ring
      _ = _ := by rw [odds]
  have zero_load (r : Nat) (residue : r < 2 ^ k) (no_odd : oddSteps k r = 0) :
      labelResiduePrefixCount label (3 ^ oddSteps k r) (((shortcut^[k]) r) % 3 ^ oddSteps k r)
        (shortcutBranchCutoff k r x) ≤ coefficient + extra := by
    have mass_le : labelResiduePrefixCount label (3 ^ oddSteps k r) (((shortcut^[k]) r) % 3 ^ oddSteps k r)
        (shortcutBranchCutoff k r x) ≤ B (shortcutBranchCutoff k r x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => (values n).1)
    have branch := branch_peak_mass_le B nonnegative zero x_pos peak depth residue
    rw [no_odd, pow_zero, mul_one] at branch
    have theta_floor : (9 / 10 : ℚ) ≤ threshold := by
      have power : rate ^ 0 ≤ rate ^ k := pow_le_pow_right₀ rate_lower (Nat.zero_le k)
      simpa [threshold] using mul_le_mul_of_nonneg_left power (by norm_num : (0 : ℚ) ≤ 9 / 10)
    have rest : (11 / 100 : ℚ) * (17 / 48 : ℚ) ^ k ≤ 1 / 200 := by
      have power := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 17 / 48) (by norm_num : (17 / 48 : ℚ) ≤ 1) clock
      exact (mul_le_mul_of_nonneg_left power (by norm_num)).trans (by norm_num)
    have lower_load := mul_le_mul_of_nonneg_right theta_floor
      (show 0 ≤ (11 / 10 : ℚ) * (17 / 48 : ℚ) ^ k * B x by positivity)
    have permitted := mul_le_mul_of_nonneg_right rest (nonnegative x)
    dsimp only [coefficient, extra]
    linarith
  have loads (r : Nat) (hr : r ∈ Finset.range (2 ^ k)) :
      labelResiduePrefixCount label (3 ^ oddSteps k r) (((shortcut^[k]) r) % 3 ^ oddSteps k r)
        (shortcutBranchCutoff k r x) ≤ coefficient * momentWeight ^ oddSteps k r +
          (if r = 0 then extra else 0) := by
    have residue := Finset.mem_range.mp hr
    by_cases has_odd : 0 < oddSteps k r
    · have correction : 0 ≤ if r = 0 then extra else 0 := by
        split
        · exact mul_nonneg (by norm_num) (nonnegative x)
        · exact le_rfl
      exact (positive_load r residue has_odd).trans (le_add_of_nonneg_right correction)
    · have none : oddSteps k r = 0 := by omega
      have index := shortcut_zero_odd_residue k r residue none
      simpa only [none, pow_zero, mul_one, if_pos index] using zero_load r residue none
  have budget : (∑ r ∈ Finset.range (2 ^ k), coefficient * momentWeight ^ oddSteps k r) =
      (99 / 100 : ℚ) * B x := by
    rw [← Finset.mul_sum, shortcut_odd_count_moment]
    calc
      _ = (9 / 10 : ℚ) * (11 / 10 : ℚ) * B x *
          ((rate * (17 / 48 : ℚ) * (1 + momentWeight)) ^ k) := by
        dsimp [coefficient, threshold]
        simp only [mul_pow]
        ring
      _ = _ := by
        have normalization : rate * (17 / 48 : ℚ) * (1 + momentWeight) = 1 := normalized
        rw [normalization, one_pow, mul_one]
        ring
  have transported := invariant_label_multistep_prefix_le label (fun n => (values n).1) stable k x
  have correction : (∑ r ∈ Finset.range (2 ^ k), if r = 0 then extra else 0) = extra := by
    have has_zero : 0 ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (Nat.two_pow_pos k)
    simp [Finset.sum_ite_eq', has_zero]
  have tight := transported.trans (Finset.sum_le_sum loads)
  rw [Finset.sum_add_distrib, budget, correction] at tight
  change B x ≤ 99 / 100 * B x + 1 / 200 * B x at tight
  change 0 < B x at positive
  linarith

end CollatzResearch

#print axioms CollatzResearch.invariant_label_multistep_prefix_le
#print axioms CollatzResearch.invariant_label_multistep_discrepancy_after_double
