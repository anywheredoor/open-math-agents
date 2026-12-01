import Mathlib

/-! The sign-change argument for the central moments of the rational elliptic
curve 234446.a1. The interval computation supplies the sign hypotheses. -/

namespace BSD.MellinSignChanges

open Filter MeasureTheory Set

private theorem positive_integral_of_signed_kernel {g : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ Ioi (1 : ℝ)) (hpos : 0 < g u)
    (hcont : ContinuousOn g (Ioi 1)) (hInt : IntegrableOn g (Ioi 1))
    (hnonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t) :
    0 < ∫ t in Ioi (1 : ℝ), g t := by
  let positiveSet := Ioi (1 : ℝ) ∩ g ⁻¹' Ioi (0 : ℝ)
  have hopen : IsOpen positiveSet := hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hmeasure : 0 < volume positiveSet := hopen.measure_pos volume ⟨u, hu, hpos⟩
  have hsubset : positiveSet ⊆ Function.support g ∩ Ioi (1 : ℝ) := by
    rintro t ⟨ht, hgt⟩
    exact ⟨ne_of_gt hgt, ht⟩
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
    exact hnonneg t ht
  exact (setIntegral_pos_iff_support_of_nonneg_ae hae hInt).mpr (hmeasure.trans_le (measure_mono hsubset))

/-- A polynomial of degree at most d that has the same sign as the kernel
certifies that at least one moment through degree d is nonzero. -/
theorem polynomial_moment_sum_positive {f w : ℝ → ℝ} {u : ℝ}
    {P : Polynomial ℝ} {d : ℕ} (hP : P.natDegree ≤ d) (hu : u ∈ Ioi (1 : ℝ))
    (hpos : 0 < P.eval (w u) * f u)
    (hf : ContinuousOn f (Ioi 1)) (hw : ContinuousOn w (Ioi 1))
    (hsign : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ P.eval (w t) * f t)
    (hint : ∀ k ≤ d, IntegrableOn (fun t => w t ^ k * f t) (Ioi 1)) :
    0 < ∑ k ∈ Finset.range (d + 1), P.coeff k * (∫ t in Ioi (1 : ℝ), w t ^ k * f t) := by
  let g (t : ℝ) := P.eval (w t) * f t
  have hexpand : g = fun t => ∑ k ∈ Finset.range (d + 1), P.coeff k * (w t ^ k * f t) := by
    funext t
    change P.eval (w t) * f t = _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
    simp only [mul_assoc]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      IntegrableOn (fun t => P.coeff k * (w t ^ k * f t)) (Ioi 1) :=
    fun k hk => (hint k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul _
  have hg : IntegrableOn g (Ioi 1) := hexpand ▸ integrable_finsetSum _ hterm
  have hcont : ContinuousOn g (Ioi 1) := (P.continuous.comp_continuousOn hw).mul hf
  have hp := positive_integral_of_signed_kernel hu hpos hcont hg hsign
  rw [hexpand, integral_finsetSum _ hterm] at hp
  simpa only [integral_const_mul] using hp

/-- Bound the analytic order by a signed polynomial certificate of the
folded Mellin kernel. In weight two, take offset zero for root number +1
and offset one for root number -1, absorbing one log in the odd kernel. -/
theorem order_le_of_polynomial_moments {Λ : ℂ → ℂ} {f w : ℝ → ℝ} {u : ℝ}
    {P : Polynomial ℝ} {d offset : ℕ} (hP : P.natDegree ≤ d)
    (hΛ : AnalyticAt ℂ Λ 1)
    (hfold : ∀ k ≤ d, iteratedDeriv (2 * k + offset) Λ 1 =
      2 * Complex.ofReal (∫ t in Ioi (1 : ℝ), w t ^ k * f t))
    (hu : u ∈ Ioi (1 : ℝ)) (hpos : 0 < P.eval (w u) * f u)
    (hf : ContinuousOn f (Ioi 1)) (hw : ContinuousOn w (Ioi 1))
    (hsign : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ P.eval (w t) * f t)
    (hint : ∀ k ≤ d, IntegrableOn (fun t => w t ^ k * f t) (Ioi 1)) :
    analyticOrderAt Λ 1 ≤ ((2 * d + offset : ℕ) : ℕ∞) := by
  apply le_of_not_gt
  intro h
  let n := 2 * d + offset
  have h' : (↑(n + 1) : ℕ∞) ≤ analyticOrderAt Λ 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp : (n : ℕ∞) ≠ ⊤)).mpr h
  have hvanish := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp h'
  have hmoment (k : ℕ) (hk : k ≤ d) :
      (∫ t in Ioi (1 : ℝ), w t ^ k * f t) = 0 := by
    have hv := hvanish (2 * k + offset) (by dsimp [n]; omega)
    rw [hfold k hk] at hv
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (by norm_num))
  have hp := polynomial_moment_sum_positive hP hu hpos hf hw hsign hint
  have hz : (∑ k ∈ Finset.range (d + 1), P.coeff k *
      (∫ t in Ioi (1 : ℝ), w t ^ k * f t)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hmoment k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), mul_zero]
  exact hp.ne' hz

/-- If a continuous real kernel is positive, negative, then positive across two
cuts, its quadratic moment after subtracting the two cuts is strictly positive. -/
theorem quadratic_moment_positive {f w : ℝ → ℝ} {x y u : ℝ}
    (hx : 1 < x) (hxy : x < y) (hyu : y < u)
    (hf : ContinuousOn f (Ioi 1)) (hw : ContinuousOn w (Ioi 1))
    (hmono : StrictMonoOn w (Ioi 1))
    (hleft : ∀ t ∈ Ioi (1 : ℝ), t ≤ x → 0 ≤ f t)
    (hmiddle : ∀ t : ℝ, x ≤ t → t ≤ y → f t ≤ 0)
    (hright : ∀ t : ℝ, y ≤ t → 0 ≤ f t) (hu : 0 < f u)
    (h0 : IntegrableOn f (Ioi 1))
    (h1 : IntegrableOn (fun t => w t * f t) (Ioi 1))
    (h2 : IntegrableOn (fun t => w t ^ 2 * f t) (Ioi 1)) :
    0 < (∫ t in Ioi (1 : ℝ), w t ^ 2 * f t) -
      (w x + w y) * (∫ t in Ioi (1 : ℝ), w t * f t) +
      (w x * w y) * (∫ t in Ioi (1 : ℝ), f t) := by
  let g (t : ℝ) := (w t - w x) * (w t - w y) * f t
  have hy : y ∈ Ioi (1 : ℝ) := hx.trans hxy
  have hu' : u ∈ Ioi (1 : ℝ) := (show 1 < y from hy).trans hyu
  have hcont : ContinuousOn g (Ioi 1) :=
    (((hw.sub continuousOn_const).mul (hw.sub continuousOn_const)).mul hf)
  have hnonneg (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ g t := by
    by_cases htx : t ≤ x
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hmono.monotoneOn ht hx htx))
        (sub_nonpos.mpr (hmono.monotoneOn ht hy (htx.trans hxy.le)))) (hleft t ht htx)
    · by_cases hty : t ≤ y
      · have hxt := (lt_of_not_ge htx).le
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hmono.monotoneOn hx ht hxt))
          (sub_nonpos.mpr (hmono.monotoneOn ht hy hty))) (hmiddle t hxt hty)
      · have hyt := (lt_of_not_ge hty).le
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hmono.monotoneOn hx ht (hxy.le.trans hyt)))
          (sub_nonneg.mpr (hmono.monotoneOn hy ht hyt))) (hright t hyt)
  have hgpos : 0 < g u := mul_pos (mul_pos (sub_pos.mpr (hmono hx hu' (hxy.trans hyu)))
    (sub_pos.mpr (hmono hy hu' hyu))) hu
  have hexpand : g = fun t => w t ^ 2 * f t - (w x + w y) * (w t * f t) + (w x * w y) * f t := by
    funext t
    dsimp [g]
    ring
  have hmid := h1.const_mul (w x + w y)
  have hlast := h0.const_mul (w x * w y)
  have hdiff := h2.sub hmid
  have hg : IntegrableOn g (Ioi 1) := hexpand ▸ hdiff.add hlast
  have hpositive := positive_integral_of_signed_kernel hu' hgpos hcont hg hnonneg
  have hsum := integral_add hdiff hlast
  have hsub := integral_sub h2 hmid
  calc
    0 < ∫ t in Ioi (1 : ℝ), g t := hpositive
    _ = (∫ t in Ioi (1 : ℝ), w t ^ 2 * f t - (w x + w y) * (w t * f t)) +
        (∫ t in Ioi (1 : ℝ), (w x * w y) * f t) := hexpand ▸ hsum
    _ = _ := by
      rw [show (∫ t in Ioi (1 : ℝ), w t ^ 2 * f t - (w x + w y) * (w t * f t)) =
          (∫ t in Ioi (1 : ℝ), w t ^ 2 * f t) -
            (∫ t in Ioi (1 : ℝ), (w x + w y) * (w t * f t)) from hsub,
        integral_const_mul, integral_const_mul]

/-- With this sign pattern, vanishing zeroth and second Mellin moments forces
the fourth moment to be positive. -/
theorem fourth_moment_positive {f : ℝ → ℝ} {x y u : ℝ}
    (hx : 1 < x) (hxy : x < y) (hyu : y < u)
    (hf : ContinuousOn f (Ioi 1))
    (hleft : ∀ t ∈ Ioi (1 : ℝ), t ≤ x → 0 ≤ f t)
    (hmiddle : ∀ t : ℝ, x ≤ t → t ≤ y → f t ≤ 0)
    (hright : ∀ t : ℝ, y ≤ t → 0 ≤ f t) (hu : 0 < f u)
    (h0 : IntegrableOn f (Ioi 1))
    (h2 : IntegrableOn (fun t => Real.log t ^ 2 * f t) (Ioi 1))
    (h4 : IntegrableOn (fun t => Real.log t ^ 4 * f t) (Ioi 1))
    (hzero : (∫ t in Ioi (1 : ℝ), f t) = 0)
    (hsecond : (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * f t) = 0) :
    0 < ∫ t in Ioi (1 : ℝ), Real.log t ^ 4 * f t := by
  have hl : ContinuousOn Real.log (Ioi (1 : ℝ)) :=
    Real.continuousOn_log.mono fun _ ht => mem_compl_singleton_iff.mpr ((zero_lt_one.trans ht).ne')
  have hm : StrictMonoOn (fun t => Real.log t ^ 2) (Ioi (1 : ℝ)) := by
    intro a ha b _ hab
    exact pow_lt_pow_left₀ (Real.log_lt_log (zero_lt_one.trans ha) hab)
      (Real.log_nonneg (le_of_lt ha)) (by decide)
  have hpow : ∀ t : ℝ, (Real.log t ^ 2) ^ 2 = Real.log t ^ 4 := by
    intro t
    rw [← pow_mul]
  have h4' : IntegrableOn (fun t => (Real.log t ^ 2) ^ 2 * f t) (Ioi 1) := by
    simpa only [hpow] using h4
  have h := quadratic_moment_positive (w := fun t => Real.log t ^ 2)
    hx hxy hyu hf (hl.pow 2) hm hleft hmiddle hright hu h0 h2 h4'
  simpa only [hpow, hzero, hsecond, mul_zero, sub_zero, add_zero] using h

/-- Two sign changes give a lower bound for each successive moment.
The polynomial `(w - w y) * (w ^ k - (w x) ^ k)` has the kernel's sign. -/
theorem shifted_power_moment_positive {f w : ℝ → ℝ} {x y u : ℝ} {k : ℕ}
    (hx : 1 < x) (hxy : x < y) (hyu : y < u) (hk : k ≠ 0)
    (hf : ContinuousOn f (Ioi 1)) (hw : ContinuousOn w (Ioi 1))
    (hmono : StrictMonoOn w (Ioi 1)) (hw0 : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ w t)
    (hleft : ∀ t ∈ Ioi (1 : ℝ), t ≤ x → 0 ≤ f t)
    (hmiddle : ∀ t : ℝ, x ≤ t → t ≤ y → f t ≤ 0)
    (hright : ∀ t : ℝ, y ≤ t → 0 ≤ f t) (hu : 0 < f u)
    (hint : ∀ n : ℕ, IntegrableOn (fun t => w t ^ n * f t) (Ioi 1)) :
    let M (n : ℕ) := ∫ t in Ioi (1 : ℝ), w t ^ n * f t
    0 < M (k + 1) - w y * M k - (w x) ^ k * M 1 + (w y * (w x) ^ k) * M 0 := by
  let g (t : ℝ) := (w t - w y) * (w t ^ k - (w x) ^ k) * f t
  have hy : y ∈ Ioi (1 : ℝ) := hx.trans hxy
  have hu' : u ∈ Ioi (1 : ℝ) := (show 1 < y from hy).trans hyu
  have hmonoPow : StrictMonoOn (fun t => w t ^ k) (Ioi 1) := by
    intro a ha b hb hab
    exact pow_lt_pow_left₀ (hmono ha hb hab) (hw0 a ha) hk
  have hcont : ContinuousOn g (Ioi 1) :=
    (((hw.sub continuousOn_const).mul ((hw.pow k).sub continuousOn_const)).mul hf)
  have hnonneg (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ g t := by
    by_cases htx : t ≤ x
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hmono.monotoneOn ht hy (htx.trans hxy.le)))
        (sub_nonpos.mpr (hmonoPow.monotoneOn ht hx htx))) (hleft t ht htx)
    · by_cases hty : t ≤ y
      · have hxt := (lt_of_not_ge htx).le
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hmono.monotoneOn ht hy hty))
          (sub_nonneg.mpr (hmonoPow.monotoneOn hx ht hxt))) (hmiddle t hxt hty)
      · have hyt := (lt_of_not_ge hty).le
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hmono.monotoneOn hy ht hyt))
          (sub_nonneg.mpr (hmonoPow.monotoneOn hx ht (hxy.le.trans hyt)))) (hright t hyt)
  have hgpos : 0 < g u := mul_pos (mul_pos (sub_pos.mpr (hmono hy hu' hyu))
    (sub_pos.mpr (hmonoPow hx hu' (hxy.trans hyu)))) hu
  have hexpand : g = fun t => (w t ^ (k + 1) * f t - w y * (w t ^ k * f t)) -
      (w x) ^ k * (w t ^ 1 * f t) + (w y * (w x) ^ k) * (w t ^ 0 * f t) := by
    funext t
    simp only [g, pow_succ, pow_zero, one_mul]
    ring
  have hk' := (hint k).const_mul (w y)
  have h1 := (hint 1).const_mul ((w x) ^ k)
  have h0 := (hint 0).const_mul (w y * (w x) ^ k)
  have hg : IntegrableOn g (Ioi 1) := hexpand ▸ (((hint (k + 1)).sub hk').sub h1).add h0
  have hp := positive_integral_of_signed_kernel hu' hgpos hcont hg hnonneg
  have hadd := integral_add (((hint (k + 1)).sub hk').sub h1) h0
  have hsub := integral_sub ((hint (k + 1)).sub hk') h1
  simp only [Pi.sub_apply] at hadd hsub
  rw [hexpand, hadd, hsub, integral_sub (hint (k + 1)) hk'] at hp
  simpa only [integral_const_mul] using hp

/-- One strict bound at degree two propagates to all higher moments,
even when the first moment could be negative. -/
theorem higher_moment_pos_of_recurrence {M : ℕ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hstep : ∀ k ≥ 2, b * M k + a ^ k * M 1 < M (k + 1))
    (hbase : 0 < M 2 - a ^ 2 / (b - a) * |M 1|) :
    ∀ k ≥ 2, 0 < M k := by
  let D (k : ℕ) := M k - a ^ k / (b - a) * |M 1|
  have hb : 0 < b := ha.trans_lt hab
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hDstep (k : ℕ) (hk : 2 ≤ k) : b * D k < D (k + 1) := by
    have hterm : -(a ^ k * |M 1|) ≤ a ^ k * M 1 := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (pow_nonneg ha _)
    have hidentity : b * D k = b * M k - a ^ k * |M 1| -
        a ^ (k + 1) / (b - a) * |M 1| := by
      dsimp [D]
      rw [pow_succ]
      field_simp [hdiff.ne']
      ring
    rw [hidentity]
    dsimp [D]
    linarith [hstep k hk]
  have hD (n : ℕ) : 0 < D (n + 2) := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
      exact (mul_pos hb ih).trans (hDstep (n + 2) (by omega))
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hnonneg : 0 ≤ a ^ (n + 2) / (b - a) * |M 1| :=
    mul_nonneg (div_nonneg (pow_nonneg ha _) hdiff.le) (abs_nonneg _)
  have hp := hD n
  dsimp [D] at hp
  linarith

/-- For an even weight-two completed L-function, this kernel sign pattern
forces the analytic order to be at most four. -/
theorem order_le_four {Λ : ℂ → ℂ} {f : ℝ → ℝ} {x y u : ℝ}
    (hΛ : AnalyticAt ℂ Λ 1)
    (hfold : ∀ k : ℕ, iteratedDeriv (2 * k) Λ 1 =
      2 * Complex.ofReal (∫ t in Ioi (1 : ℝ), Real.log t ^ (2 * k) * f t))
    (hx : 1 < x) (hxy : x < y) (hyu : y < u)
    (hf : ContinuousOn f (Ioi 1))
    (hleft : ∀ t ∈ Ioi (1 : ℝ), t ≤ x → 0 ≤ f t)
    (hmiddle : ∀ t : ℝ, x ≤ t → t ≤ y → f t ≤ 0)
    (hright : ∀ t : ℝ, y ≤ t → 0 ≤ f t) (hu : 0 < f u)
    (h0 : IntegrableOn f (Ioi 1))
    (h2 : IntegrableOn (fun t => Real.log t ^ 2 * f t) (Ioi 1))
    (h4 : IntegrableOn (fun t => Real.log t ^ 4 * f t) (Ioi 1)) :
    analyticOrderAt Λ 1 ≤ 4 := by
  apply le_of_not_gt
  intro habove
  have h5 : ((5 : ℕ) : ℕ∞) ≤ analyticOrderAt Λ 1 := by
    exact (ENat.add_one_le_iff (show (4 : ℕ∞) ≠ ⊤ by simp)).mpr habove
  have hvanish := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp h5
  have hz (k : ℕ) (hk : 2 * k < 5) :
      (∫ t in Ioi (1 : ℝ), Real.log t ^ (2 * k) * f t) = 0 := by
    have h := hvanish (2 * k) hk
    rw [hfold] at h
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have hzero : (∫ t in Ioi (1 : ℝ), f t) = 0 := by
    simpa only [mul_zero, pow_zero, one_mul] using hz 0 (by decide)
  have hsecond : (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * f t) = 0 := by
    simpa only [mul_one] using hz 1 (by decide)
  have hfourth : (∫ t in Ioi (1 : ℝ), Real.log t ^ 4 * f t) = 0 := hz 2 (by decide)
  exact (fourth_moment_positive hx hxy hyu hf hleft hmiddle hright hu h0 h2 h4 hzero hsecond).ne'
    hfourth

/-- Once the central value vanishes and the order is at most four, the
second derivative is the only remaining test for order four in even parity. -/
theorem order_four_iff_second_derivative_zero {Λ : ℂ → ℂ}
    (hΛ : AnalyticAt ℂ Λ 1) (hreflection : ∀ z : ℂ, Λ (2 - z) = Λ z)
    (hvalue : Λ 1 = 0) (hbound : analyticOrderAt Λ 1 ≤ 4) :
    analyticOrderAt Λ 1 = 4 ↔ iteratedDeriv 2 Λ 1 = 0 := by
  have hsign (n : ℕ) : (-1 : ℂ) ^ n * iteratedDeriv n Λ 1 = iteratedDeriv n Λ 1 := by
    have h := congrArg (fun F : ℂ → ℂ => iteratedDeriv n F 1) (funext hreflection)
    simpa only [iteratedDeriv_comp_const_sub, smul_eq_mul, show (2 - 1 : ℂ) = 1 by norm_num]
      using h
  have h1 : iteratedDeriv 1 Λ 1 = 0 := by
    have h := hsign 1
    norm_num only [pow_one, neg_mul, one_mul] at h
    linear_combination -h / 2
  have h3 : iteratedDeriv 3 Λ 1 = 0 := by
    have h := hsign 3
    rw [show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_mul, one_mul] at h
    linear_combination -h / 2
  constructor
  · intro hord
    have h4 : ((4 : ℕ) : ℕ∞) ≤ analyticOrderAt Λ 1 := le_of_eq hord.symm
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp h4 2 (by decide)
  · intro h2
    refine le_antisymm hbound ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mpr ?_)
    intro n hn
    interval_cases n
    · simpa using hvalue
    · exact h1
    · exact h2
    · exact h3

/-- Real values prevent cancellation of a finite sum of squares. -/
theorem sum_squares_ne_zero_of_real_values {s : Finset ℕ} {x : ℕ → ℂ}
    (hreal : ∀ j ∈ s, (x j).im = 0) (hvalue : ∃ j ∈ s, x j ≠ 0) :
    (∑ j ∈ s, x j ^ 2) ≠ 0 := by
  have hrealSquare (j : ℕ) (hj : j ∈ s) : (x j ^ 2).re = (x j).re ^ 2 := by
    simp [pow_two, Complex.mul_re, hreal j hj]
  obtain ⟨j, hj, hx⟩ := hvalue
  have hre : (x j).re ≠ 0 := by
    intro hz
    exact hx (Complex.ext (by simpa using hz) (by simpa using hreal j hj))
  have hpos : 0 < (∑ j ∈ s, x j ^ 2).re := by
    rw [Complex.re_sum]
    refine Finset.sum_pos' (fun i hi => ?_) ⟨j, hj, ?_⟩
    · rw [hrealSquare i hi]
      positivity
    · rw [hrealSquare j hj]
      exact sq_pos_of_ne_zero hre
  intro hz
  simp [hz] at hpos

/-- Factoring the common order from a sum of squares retains twice that order
when its leading values are real and at least one is nonzero. -/
theorem sum_squares_order_of_factored {s : Finset ℕ} {g : ℕ → ℂ → ℂ} {r : ℕ}
    (hg : ∀ j ∈ s, AnalyticAt ℂ (g j) 0) (hreal : ∀ j ∈ s, (g j 0).im = 0)
    (hleading : ∃ j ∈ s, g j 0 ≠ 0) :
    analyticOrderAt (fun z : ℂ => ∑ j ∈ s, (z ^ r * g j z) ^ 2) 0 = ((2 * r : ℕ) : ℕ∞) := by
  let G (z : ℂ) := ∑ j ∈ s, (g j z) ^ 2
  have hG : AnalyticAt ℂ G 0 := by
    exact Finset.analyticAt_fun_sum _ (fun j hj => (hg j hj).pow 2)
  have hG0 : G 0 ≠ 0 := sum_squares_ne_zero_of_real_values hreal hleading
  have hfactor : (fun z : ℂ => ∑ j ∈ s, (z ^ r * g j z) ^ 2) =
      (fun z : ℂ => z ^ (2 * r) * G z) := by
    ext1 z
    change (∑ j ∈ s, (z ^ r * g j z) ^ 2) = z ^ (2 * r) * ∑ j ∈ s, (g j z) ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, ← pow_mul, mul_comm r 2]
  rw [hfactor]
  apply (AnalyticAt.analyticOrderAt_eq_natCast (by fun_prop :
    AnalyticAt ℂ (fun z : ℂ => z ^ (2 * r) * G z) 0)).mpr
  exact ⟨G, hG, hG0, Filter.Eventually.of_forall (by simp [smul_eq_mul])⟩

end BSD.MellinSignChanges

#print axioms BSD.MellinSignChanges.quadratic_moment_positive
#print axioms BSD.MellinSignChanges.polynomial_moment_sum_positive
#print axioms BSD.MellinSignChanges.order_le_of_polynomial_moments
#print axioms BSD.MellinSignChanges.fourth_moment_positive
#print axioms BSD.MellinSignChanges.shifted_power_moment_positive
#print axioms BSD.MellinSignChanges.higher_moment_pos_of_recurrence
#print axioms BSD.MellinSignChanges.order_le_four
#print axioms BSD.MellinSignChanges.order_four_iff_second_derivative_zero
#print axioms BSD.MellinSignChanges.sum_squares_ne_zero_of_real_values
#print axioms BSD.MellinSignChanges.sum_squares_order_of_factored
