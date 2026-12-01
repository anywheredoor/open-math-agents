import Mathlib

/-! An exact Euler-factor comparison for the missing second central derivative
of 234446.a1. Here 2 is nonsplit multiplicative and the inverse local factor is
1 + 2⁻ˢ. Multiply it by its reflection to preserve even parity. -/

namespace BSD.MellinEulerComparison

open Complex

private noncomputable def centeredExp (c z : ℂ) : ℂ := exp (c * (z - 1))

private theorem centeredExp_jet (c : ℂ) (n : ℕ) :
    iteratedDeriv n (centeredExp c) 1 = c ^ n := by
  change iteratedDeriv n (fun z => exp (c * (z - 1))) 1 = _
  rw [iteratedDeriv_comp_sub_const (f := fun s => exp (c * s)) (s := 1),
    iteratedDeriv_cexp_const_mul]
  simp

private theorem centeredExp_contDiffAt (c : ℂ) (n : ℕ) : ContDiffAt ℂ n (centeredExp c) 1 := by
  unfold centeredExp
  fun_prop

noncomputable def eulerTwo (z : ℂ) : ℂ :=
  5 / 4 + (centeredExp (Real.log 2) z + centeredExp (-(Real.log 2 : ℂ)) z) / 2

theorem eulerTwo_eq_reflected_product (z : ℂ) :
    eulerTwo z =
      (1 + centeredExp (Real.log 2) z / 2) * (1 + centeredExp (-(Real.log 2 : ℂ)) z / 2) := by
  have hh : centeredExp (Real.log 2) z * centeredExp (-(Real.log 2 : ℂ)) z = 1 := by
    rw [centeredExp, centeredExp, ← Complex.exp_add]
    simp
  unfold eulerTwo
  linear_combination -hh / 4

theorem eulerTwo_center : eulerTwo 1 = 9 / 4 := by
  norm_num [eulerTwo, centeredExp]

theorem eulerTwo_eq_local_factors (z : ℂ) :
    eulerTwo z = (1 + (2 : ℂ) ^ (z - 2)) * (1 + (2 : ℂ) ^ (-z)) := by
  let c : ℂ := Real.log 2
  have hlog : Complex.log (2 : ℂ) = c := by
    simpa only [c, ofReal_ofNat] using (Complex.ofReal_log (x := 2) (by norm_num)).symm
  have hexp : exp c = 2 := by
    dsimp [c]
    rw [← ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hpos : centeredExp c z / 2 = (2 : ℂ) ^ (z - 2) := by
    rw [cpow_def_of_ne_zero (by norm_num), hlog]
    apply (div_eq_iff (by norm_num)).2
    calc
      _ = exp (c * (z - 2)) * exp c := by
        rw [centeredExp, ← exp_add]
        congr 1
        ring
      _ = _ := by rw [hexp]
  have hneg : centeredExp (-c) z / 2 = (2 : ℂ) ^ (-z) := by
    rw [cpow_def_of_ne_zero (by norm_num), hlog]
    apply (div_eq_iff (by norm_num)).2
    calc
      _ = exp (c * (-z)) * exp c := by
        rw [centeredExp, ← exp_add]
        congr 1
        ring
      _ = _ := by rw [hexp]
  rw [eulerTwo_eq_reflected_product, hpos, hneg]

private theorem eulerTwo_jet_pos (n : ℕ) (hn : n ≠ 0) :
    iteratedDeriv n eulerTwo 1 =
      ((Real.log 2 : ℂ) ^ n + (-(Real.log 2 : ℂ)) ^ n) / 2 := by
  let f := centeredExp (Real.log 2)
  let g := centeredExp (-(Real.log 2 : ℂ))
  have hf : ContDiffAt ℂ n f 1 := centeredExp_contDiffAt _ _
  have hg : ContDiffAt ℂ n g 1 := centeredExp_contDiffAt _ _
  have hcon : ContDiffAt ℂ n (fun _ : ℂ => (5 / 4 : ℂ)) 1 := contDiffAt_const
  have hsum : ContDiffAt ℂ n (fun z => (f z + g z) * (2 : ℂ)⁻¹) 1 :=
    (hf.add hg).mul contDiffAt_const
  have he : eulerTwo = fun z => (5 / 4 : ℂ) + (f z + g z) * (2 : ℂ)⁻¹ := by
    funext z
    simp only [eulerTwo, f, g, div_eq_mul_inv]
  rw [he, iteratedDeriv_fun_add hcon hsum, iteratedDeriv_const, if_neg hn, zero_add]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_add hf hg]
  simp only [f, g, centeredExp_jet, div_eq_mul_inv]

private theorem eulerTwo_contDiffAt (n : ℕ) : ContDiffAt ℂ n eulerTwo 1 := by
  unfold eulerTwo centeredExp
  fun_prop

private theorem fourth_product {Λ M : ℂ → ℂ} (hΛ : AnalyticAt ℂ Λ 1)
    (hM : ContDiffAt ℂ 4 M 1) (h0 : Λ 1 = 0)
    (h1 : iteratedDeriv 1 Λ 1 = 0) (hm : iteratedDeriv 1 M 1 = 0) :
    iteratedDeriv 4 (M * Λ) 1 - M 1 * iteratedDeriv 4 Λ 1 =
      6 * iteratedDeriv 2 M 1 * iteratedDeriv 2 Λ 1 := by
  rw [iteratedDeriv_mul hM hΛ.contDiffAt]
  have hc : Nat.choose 4 2 = 6 := by decide
  norm_num [Finset.sum_range_succ, h0, h1, hm, hc]

/-- Once the zeroth and first derivatives vanish, the normalized fourth
derivative is unchanged by deleting the symmetrized Euler factor precisely
when the second derivative vanishes. -/
theorem eulerTwo_fourth_coefficient_iff {Λ : ℂ → ℂ} (hΛ : AnalyticAt ℂ Λ 1)
    (h0 : Λ 1 = 0) (h1 : iteratedDeriv 1 Λ 1 = 0) :
    iteratedDeriv 4 (eulerTwo * Λ) 1 = (9 / 4) * iteratedDeriv 4 Λ 1 ↔
      iteratedDeriv 2 Λ 1 = 0 := by
  have he1 : iteratedDeriv 1 eulerTwo 1 = 0 := by
    rw [eulerTwo_jet_pos 1 (by decide)]
    simp
  have he2 : iteratedDeriv 2 eulerTwo 1 = (Real.log 2 : ℂ) ^ 2 := by
    rw [eulerTwo_jet_pos 2 (by decide)]
    ring
  have h := fourth_product hΛ (eulerTwo_contDiffAt 4) h0 h1 he1
  rw [eulerTwo_center, he2] at h
  have hne : 6 * (Real.log 2 : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'))
  constructor
  · intro h4
    rw [h4, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  · intro h2
    rw [h2, mul_zero] at h
    exact sub_eq_zero.mp h

end BSD.MellinEulerComparison

#print axioms BSD.MellinEulerComparison.eulerTwo_fourth_coefficient_iff
#print axioms BSD.MellinEulerComparison.eulerTwo_eq_local_factors
