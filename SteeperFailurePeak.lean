import OddCountFibreBounds

namespace CollatzResearch

open scoped BigOperators

def failurePowerDensity (B : Nat → ℚ) (n : Nat) : ℚ :=
  (B n) ^ 7 / (n : ℚ) ^ 11

private theorem failure_power_scale (B : Nat → ℚ) (nonneg : ∀ n, 0 ≤ B n)
    (zero : B 0 = 0) {n x : Nat} (pos : 0 < x)
    (peak : failurePowerDensity B n ≤ failurePowerDensity B x)
    {c a : ℚ} (a_nonneg : 0 ≤ a) (size : (n : ℚ) ≤ c * x) (power : c ^ 11 ≤ a ^ 7) :
    B n ≤ a * B x := by
  by_cases n_zero : n = 0
  · rw [n_zero, zero]
    exact mul_nonneg a_nonneg (nonneg x)
  have x_pos : (0 : ℚ) < x := by exact_mod_cast pos
  have n_pos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero n_zero
  have nx : (n : ℚ) / x ≤ c := (div_le_iff₀ x_pos).2 size
  have cross : (B n) ^ 7 * (x : ℚ) ^ 11 ≤ (B x) ^ 7 * (n : ℚ) ^ 11 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).1 peak
  apply (pow_le_pow_iff_left₀ (nonneg n) (mul_nonneg a_nonneg (nonneg x)) (by decide : 7 ≠ 0)).1
  calc
    _ ≤ (B x) ^ 7 * (n : ℚ) ^ 11 / (x : ℚ) ^ 11 := (le_div_iff₀ (by positivity)).2 cross
    _ = (B x) ^ 7 * ((n : ℚ) / x) ^ 11 := by rw [div_pow, mul_div_assoc]
    _ ≤ (B x) ^ 7 * a ^ 7 := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) nx 11).trans power) (pow_nonneg (nonneg x) _)
    _ = (a * B x) ^ 7 := by rw [mul_comm a, mul_pow]

private theorem power_density_tail (B : Nat → ℚ) (nonneg : ∀ n, 0 ≤ B n) (height : ∀ n, B n ≤ n)
    {n : Nat} (positive : 0 < n) : failurePowerDensity B n ≤ 1 / (n : ℚ) ^ 4 := by
  unfold failurePowerDensity
  have np : (0 : ℚ) < n := by exact_mod_cast positive
  have hn : (n : ℚ) ≠ 0 := ne_of_gt np
  calc
    _ ≤ (n : ℚ) ^ 7 / (n : ℚ) ^ 11 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (nonneg n) (height n) 7) (by positivity)
    _ = _ := by field_simp [hn]

/-- A peak with the steeper power keeps the lower cutoff from first-band
tripling and retains a finite upper cutoff from the six known starts. -/
theorem invariant_label_steeper_peak (label : Nat → ℚ)
    (values : ∀ n, 0 ≤ label n ∧ label n ≤ 1)
    {n₀ : Nat} (large : 500 ≤ n₀) (skip : ∀ n < n₀, label n = 0)
    (growth : ∀ x < 2 * n₀, 3 * labelPrefixCount label x ≤ labelPrefixCount label (2 * x + 1))
    (six : 6 ≤ labelPrefixCount label (3 * n₀ + 2)) :
    ∃ x, 2 * n₀ ≤ x ∧ 6 ^ 7 * x ^ 4 ≤ (3 * n₀ + 2) ^ 11 ∧
      0 < labelPrefixCount label x ∧
      (∀ y, failurePowerDensity (labelPrefixCount label) y ≤
        failurePowerDensity (labelPrefixCount label) x) := by
  classical
  let B := labelPrefixCount label
  let z := 3 * n₀ + 2
  have nonneg (n : Nat) : 0 ≤ B n := Finset.sum_nonneg (fun i _ => (values i).1)
  have hzero : label 0 = 0 := skip 0 (by omega)
  have height (n : Nat) : B n ≤ n := by
    induction n with
    | zero => simp [B, labelPrefixCount, hzero]
    | succ n ih =>
      unfold B labelPrefixCount at ih ⊢
      rw [Finset.sum_range_succ]
      push_cast
      linarith [(values (n + 1)).2]
  have zero (n : Nat) (small : n < n₀) : B n = 0 := by
    exact Finset.sum_eq_zero fun i member => skip i
      (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp member)) small)
  let cutoffs := (Finset.range (z ^ 11 + 1)).filter (n₀ ≤ ·)
  have z_member : z ∈ cutoffs := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_self_pow (by decide) z)), by omega⟩
  obtain ⟨x, x_mem, maximum⟩ := Finset.exists_max_image cutoffs (failurePowerDensity B) ⟨z, z_member⟩
  have lower : n₀ ≤ x := (Finset.mem_filter.mp x_mem).2
  have x_pos : 0 < x := by omega
  have seed : (6 : ℚ) ^ 7 / (z : ℚ) ^ 11 ≤ failurePowerDensity B z := by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) six 7) (by positivity)
  have peak (y : Nat) : failurePowerDensity B y ≤ failurePowerDensity B x := by
    by_cases small : y < n₀
    · rw [failurePowerDensity, zero y small]
      simp only [zero_pow (by decide : 7 ≠ 0), zero_div]
      exact div_nonneg (pow_nonneg (nonneg x) _) (by positivity)
    by_cases beyond : z ^ 11 < y
    · have y_pos : 0 < y := by omega
      have bound : (z : ℚ) ^ 11 ≤ y := by exact_mod_cast (le_of_lt beyond)
      have one : (1 : ℚ) ≤ y := by exact_mod_cast y_pos
      have y_pow : (y : ℚ) ≤ (y : ℚ) ^ 4 := le_self_pow₀ one (by decide)
      calc
        _ ≤ 1 / (y : ℚ) ^ 4 := power_density_tail B nonneg height y_pos
        _ ≤ 1 / (z : ℚ) ^ 11 := one_div_le_one_div_of_le (by positivity) (bound.trans y_pow)
        _ ≤ (6 : ℚ) ^ 7 / (z : ℚ) ^ 11 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ _ := seed.trans (maximum z z_member)
    · exact maximum y (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
  have mass : 0 < B x := by
    have score_pos : 0 < failurePowerDensity B x := lt_of_lt_of_le (by positivity) (seed.trans (peak z))
    by_contra! h
    simp [failurePowerDensity, le_antisymm h (nonneg x)] at score_pos
  have doubled : 2 * n₀ ≤ x := by
    by_contra! early
    have big : (500 : ℚ) ≤ x := by exact_mod_cast large.trans lower
    have scale : ((2 * x + 1 : Nat) : ℚ) ≤ (1001 / 500 : ℚ) * x := by push_cast; linarith
    have upper := failure_power_scale B nonneg (zero 0 (by omega)) x_pos (peak (2 * x + 1))
      (show 0 ≤ (299 / 100 : ℚ) by norm_num) scale (by norm_num)
    have tripled : 3 * B x ≤ B (2 * x + 1) := growth x early
    linarith
  have compare := (seed.trans (peak z)).trans (power_density_tail B nonneg height x_pos)
  have cross : (6 : ℚ) ^ 7 * (x : ℚ) ^ 4 ≤ (z : ℚ) ^ 11 := by
    simpa using (div_le_div_iff₀ (by positivity) (by positivity)).1 compare
  exact ⟨x, doubled, by exact_mod_cast cross, mass, peak⟩

private theorem six_step_small_fibres (j : Fin 9) :
    (shortcutImageFibre 6 0 j).card ≤ 1 ∧ (shortcutImageFibre 6 1 j).card ≤ 3 ∧
      (shortcutImageFibre 6 2 j).card ≤ 4 := by
  revert j
  decide

private theorem six_step_three_fibres_low (j : Fin 9) :
    (shortcutImageFibre 6 3 j).card ≤ 3 := by
  revert j
  decide

private theorem six_step_three_fibres_middle (j : Fin 9) :
    (shortcutImageFibre 6 3 (j + 9)).card ≤ 3 := by
  revert j
  decide

private theorem six_step_three_fibres_high (j : Fin 9) :
    (shortcutImageFibre 6 3 (j + 18)).card ≤ 3 := by
  revert j
  decide

private theorem six_step_three_fibres (j : Nat) (below : j < 3 ^ 3) :
    (shortcutImageFibre 6 3 j).card ≤ 3 := by
  norm_num at below
  by_cases low : j < 9
  · exact six_step_three_fibres_low ⟨j, low⟩
  by_cases middle : j < 18
  · have bound := six_step_three_fibres_middle ⟨j - 9, by omega⟩
    rwa [Fin.val_mk, show j - 9 + 9 = j by omega] at bound
  have bound := six_step_three_fibres_high ⟨j - 18, by omega⟩
  rwa [Fin.val_mk, show j - 18 + 18 = j by omega] at bound

/-- The steeper peak forces positive relative mass on the expanding
branches of the six-shortcut map. -/
theorem six_step_expanding_mass_at_steeper_peak (label : Nat → ℚ)
    (nonneg : ∀ n, 0 ≤ label n) (stable : ∀ n, label (shortcut n) = label n)
    (zero : labelPrefixCount label 0 = 0)
    {X : Nat} (large : 1000 ≤ X) (positive : 0 < labelPrefixCount label X)
    (peak : ∀ Y, failurePowerDensity (labelPrefixCount label) Y ≤
      failurePowerDensity (labelPrefixCount label) X) :
    (7 / 1000 : ℚ) * labelPrefixCount label X <
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => 4 ≤ oddSteps 6 n), label n := by
  let B := labelPrefixCount label
  let mass (o : Nat) := ∑ n ∈ (Finset.range (X + 1)).filter (fun n => oddSteps 6 n = o), label n
  have x_pos : 0 < X := by omega
  have count_nonneg (Y : Nat) : 0 ≤ B Y := Finset.sum_nonneg (fun n _ => nonneg n)
  have cap (r o : Nat) (member : r ∈ shortcutOddResidues 6 o) :
      64 * (shortcutBranchCutoff 6 r X + 1) ≤ 3 ^ o * (X + 2 ^ (6 - o)) := by
    obtain ⟨below, count⟩ := Finset.mem_filter.mp member
    have bound := Finset.mem_range.mp below
    have fit : r ≤ X := by norm_num at bound; omega
    simpa [count] using shortcut_branch_shifted_cutoff_bound 6 fit
  have m₀ : mass 0 ≤ B (X / 64) := by
    have bound := invariant_label_odd_count_fibre_le label nonneg stable (X := X)
      (Y := X / 64) (M := 1) (k := 6) (o := 0)
      (fun r member => by have h := cap r 0 member; norm_num at h; omega)
      (fun j below => (six_step_small_fibres ⟨j, by norm_num at below; omega⟩).1)
    simpa [mass, B] using bound
  have m₁ : mass 1 ≤ 3 * B ((3 * X + 32) / 64) := by
    simpa [mass, B] using invariant_label_odd_count_fibre_le label nonneg stable (X := X)
      (Y := (3 * X + 32) / 64) (M := 3) (k := 6) (o := 1)
      (fun r member => by have h := cap r 1 member; norm_num at h; omega)
      (fun j below => (six_step_small_fibres ⟨j, by norm_num at below; omega⟩).2.1)
  have m₂ : mass 2 ≤ 4 * B ((9 * X + 80) / 64) := by
    simpa [mass, B] using invariant_label_odd_count_fibre_le label nonneg stable (X := X)
      (Y := (9 * X + 80) / 64) (M := 4) (k := 6) (o := 2)
      (fun r member => by have h := cap r 2 member; norm_num at h; omega)
      (fun j below => (six_step_small_fibres ⟨j, by norm_num at below; omega⟩).2.2)
  have m₃ : mass 3 ≤ 3 * B ((27 * X + 152) / 64) := by
    simpa [mass, B] using invariant_label_odd_count_fibre_le label nonneg stable (X := X)
      (Y := (27 * X + 152) / 64) (M := 3) (k := 6) (o := 3)
      (fun r member => by have h := cap r 3 member; norm_num at h; omega)
      six_step_three_fibres
  have large_cast : (1000 : ℚ) ≤ X := by exact_mod_cast large
  have scale (a b : Nat) : ((((a * X + b) / 64 : Nat)) : ℚ) ≤ ((a : ℚ) + b / 1000) / 64 * X := by
    have natural := Nat.div_mul_le_self (a * X + b) 64
    have rational : 64 * (((a * X + b) / 64 : Nat) : ℚ) ≤ (a : ℚ) * X + b := by
      exact_mod_cast (by simpa [Nat.mul_comm] using natural : 64 * ((a * X + b) / 64) ≤ a * X + b)
    have b_bound := mul_le_mul_of_nonneg_right large_cast (show 0 ≤ (b : ℚ) by positivity)
    nlinarith
  have b₀ := failure_power_scale B count_nonneg zero x_pos (peak (X / 64))
    (show 0 ≤ (15 / 10000 : ℚ) by norm_num)
    (by simpa using scale 1 0) (by norm_num : (1 / 64 : ℚ) ^ 11 ≤ (15 / 10000) ^ 7)
  have b₁ := failure_power_scale B count_nonneg zero x_pos (peak ((3 * X + 32) / 64))
    (show 0 ≤ (83 / 10000 : ℚ) by norm_num) (scale 3 32) (by norm_num)
  have b₂ := failure_power_scale B count_nonneg zero x_pos (peak ((9 * X + 80) / 64))
    (show 0 ≤ (465 / 10000 : ℚ) by norm_num) (scale 9 80) (by norm_num)
  have b₃ := failure_power_scale B count_nonneg zero x_pos (peak ((27 * X + 152) / 64))
    (show 0 ≤ (26 / 100 : ℚ) by norm_num) (scale 27 152) (by norm_num)
  let light := (Finset.range (X + 1)).filter (fun n => oddSteps 6 n < 4)
  have maps (n : Nat) (member : n ∈ light) : oddSteps 6 n ∈ Finset.range 4 :=
    Finset.mem_range.mpr (Finset.mem_filter.mp member).2
  have light_eq : (∑ n ∈ light, label n) = mass 0 + mass 1 + mass 2 + mass 3 := by
    have fibres := (Finset.sum_fiberwise_of_maps_to maps label).symm
    have same (o : Nat) (ho : o ∈ Finset.range 4) :
        light.filter (fun n => oddSteps 6 n = o) = (Finset.range (X + 1)).filter (fun n => oddSteps 6 n = o) := by
      ext n
      simp only [light, Finset.mem_filter]
      constructor
      · rintro ⟨⟨range, _⟩, count⟩; exact ⟨range, count⟩
      · rintro ⟨range, count⟩; exact ⟨⟨range, count ▸ Finset.mem_range.mp ho⟩, count⟩
    rw [fibres]
    calc
      _ = ∑ o ∈ Finset.range 4, mass o := Finset.sum_congr rfl (fun o ho => by simp [same o ho, mass])
      _ = _ := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have split : (∑ n ∈ light, label n) +
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => 4 ≤ oddSteps 6 n), label n) = B X := by
    simpa only [light, B, labelPrefixCount, not_lt] using Finset.sum_filter_add_sum_filter_not
      (Finset.range (X + 1)) (fun n => oddSteps 6 n < 4) label
  change 0 < B X at positive
  rw [light_eq] at split
  change (7 / 1000 : ℚ) * B X < _
  linarith

#print axioms invariant_label_steeper_peak
#print axioms six_step_expanding_mass_at_steeper_peak

end CollatzResearch
