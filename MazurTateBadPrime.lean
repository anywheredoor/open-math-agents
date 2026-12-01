import Mathlib

/-! Sign certificate for the common additive limit of the packets relabeled
using the bad prime 2 of 234446.a1. -/

namespace BSD.MazurTateBadPrime

open Filter MeasureTheory Set

def clippedWeight (l x : ℝ) : ℝ := (max (x - 2 * l) 0) ^ 2 - 4 * (max (x - l) 0) ^ 2

noncomputable def chordSlope (l s t : ℝ) : ℝ := -3 + 4 * l / (s + t)

noncomputable def chordIntercept (l s t : ℝ) : ℝ := 4 * l * s * t / (s + t)

noncomputable def chordResidual (l s t x : ℝ) : ℝ :=
  clippedWeight l x - (chordSlope l s t * x ^ 2 + chordIntercept l s t)

private theorem clippedWeight_eq {l x : ℝ} (hl : 0 ≤ l) (hx : 2 * l ≤ x) :
    clippedWeight l x = -3 * x ^ 2 + 4 * l * x := by
  rw [clippedWeight, max_eq_left (sub_nonneg.mpr hx),
    max_eq_left (sub_nonneg.mpr (show l ≤ x by linarith))]
  ring

private theorem clippedWeight_le {l x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) :
    clippedWeight l x ≤ -3 * x ^ 2 + 4 * l * x := by
  by_cases h₂ : 2 * l ≤ x
  · exact (clippedWeight_eq hl h₂).le
  by_cases h₁ : l ≤ x
  · rw [clippedWeight, max_eq_right (show x - 2 * l ≤ 0 by linarith),
      max_eq_left (sub_nonneg.mpr h₁)]
    nlinarith only [sq_nonneg (x - 2 * l)]
  · rw [clippedWeight, max_eq_right (show x - 2 * l ≤ 0 by linarith),
      max_eq_right (show x - l ≤ 0 by linarith)]
    nlinarith only [mul_nonneg hx (show 0 ≤ 4 * l - 3 * x by linarith)]

private theorem polynomial_chord {l s t x : ℝ} (hst : s + t ≠ 0) :
    -3 * x ^ 2 + 4 * l * x - (chordSlope l s t * x ^ 2 + chordIntercept l s t) =
      -(4 * l / (s + t)) * (x - s) * (x - t) := by
  rw [chordSlope, chordIntercept]
  field_simp
  ring

private theorem residual_le {l s t x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) (hst : s + t ≠ 0) :
    chordResidual l s t x ≤ -(4 * l / (s + t)) * (x - s) * (x - t) := by
  rw [← polynomial_chord hst, chordResidual]
  exact sub_le_sub_right (clippedWeight_le hl hx) _

private theorem residual_eq {l s t x : ℝ} (hl : 0 ≤ l) (hx : 2 * l ≤ x) (hst : s + t ≠ 0) :
    chordResidual l s t x = -(4 * l / (s + t)) * (x - s) * (x - t) := by
  rw [← polynomial_chord hst, chordResidual, clippedWeight_eq hl hx]

theorem chordResidual_times_nonpos {l s t x f : ℝ} (hl : 0 < l)
    (hs : 2 * l < s) (hst : s < t) (hx : 0 ≤ x)
    (hleft : x ≤ s → 0 ≤ f) (hmiddle : s ≤ x → x ≤ t → f ≤ 0)
    (hright : t ≤ x → 0 ≤ f) : chordResidual l s t x * f ≤ 0 := by
  have hs₀ : 0 < s + t := by linarith
  have hc : 0 ≤ 4 * l / (s + t) := by positivity
  have hPolynomialSign (hprod : 0 ≤ (x - s) * (x - t)) :
      -(4 * l / (s + t)) * (x - s) * (x - t) ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hprod
  by_cases hxs : x ≤ s
  · have hprod := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxs)
      (sub_nonpos.mpr (hxs.trans hst.le))
    exact mul_nonpos_of_nonpos_of_nonneg ((residual_le hl.le hx hs₀.ne').trans
      (hPolynomialSign hprod)) (hleft hxs)
  by_cases htx : t ≤ x
  · have hprod := mul_nonneg (sub_nonneg.mpr (hst.le.trans htx)) (sub_nonneg.mpr htx)
    exact mul_nonpos_of_nonpos_of_nonneg ((residual_le hl.le hx hs₀.ne').trans
      (hPolynomialSign hprod)) (hright htx)
  have hsx : s ≤ x := le_of_not_ge hxs
  rw [residual_eq hl.le (hs.le.trans hsx) hs₀.ne', mul_assoc (-(4 * l / (s + t)))]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ (hmiddle hsx (le_of_not_ge htx))
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsx) (sub_nonpos.mpr (le_of_not_ge htx)))

private theorem residual_far_le {l s t x : ℝ} (hl : 0 < l) (hs : 2 * l < s) (hst : s < t)
    (hxs : 1 ≤ x - s) (hxt : 1 ≤ x - t) (hc : 1 / 4 ≤ 4 * l / (s + t)) :
    chordResidual l s t x ≤ -(1 / 4 : ℝ) := by
  have hh : 1 ≤ (x - s) * (x - t) := by
    simpa only [one_mul] using mul_le_mul hxs hxt (by norm_num) (by linarith)
  rw [residual_eq hl.le (by linarith) (by linarith), mul_assoc, neg_mul]
  have h := mul_le_mul hc hh (by norm_num) (by linarith : 0 ≤ 4 * l / (s + t))
  linarith

/-- The far positive part of the Mellin kernel gives a uniform negative
chord residual for the bad-prime relabeling test. -/
theorem integrated_chordResidual_le {F : ℝ → ℝ} {l s t : ℝ}
    (hl : 0 < l) (hs : 2 * l < s) (hst : s < t) (hc : 1 / 4 ≤ 4 * l / (s + t))
    (hleft : ∀ u : ℝ, 1 < u → Real.log u ≤ s → 0 ≤ F u)
    (hmiddle : ∀ u : ℝ, 1 < u → s ≤ Real.log u → Real.log u ≤ t → F u ≤ 0)
    (hright : ∀ u : ℝ, 1 < u → t ≤ Real.log u → 0 ≤ F u)
    (hfar : ∀ u ∈ Icc (500 : ℝ) 501, 1 ≤ Real.log u - s ∧ 1 ≤ Real.log u - t)
    (hmass : ∀ u ∈ Icc (500 : ℝ) 501, 1 / 20000 ≤ F u)
    (hint : IntegrableOn (fun u => chordResidual l s t (Real.log u) * F u) (Ioi 1)) :
    (∫ u in Ioi (1 : ℝ), chordResidual l s t (Real.log u) * F u) ≤ -(1 / 80000 : ℝ) := by
  let g (u : ℝ) := -(chordResidual l s t (Real.log u) * F u)
  have hg : IntegrableOn g (Ioi 1) := hint.neg
  have hincl : Icc (500 : ℝ) 501 ⊆ Ioi 1 := fun u hu => lt_of_lt_of_le (by norm_num) hu.1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with u hu
    exact neg_nonneg.mpr (chordResidual_times_nonpos hl hs hst (Real.log_nonneg hu.le)
      (hleft u hu) (hmiddle u hu) (hright u hu))
  have hlocal (u : ℝ) (hu : u ∈ Icc (500 : ℝ) 501) : (1 / 80000 : ℝ) ≤ g u := by
    have hr := residual_far_le hl hs hst (hfar u hu).1 (hfar u hu).2 hc
    have hprod := mul_le_mul (show (1 / 4 : ℝ) ≤ -chordResidual l s t (Real.log u) by linarith)
      (hmass u hu) (by norm_num) (by linarith)
    dsimp [g]
    rw [neg_mul] at hprod
    linarith
  have hmono := setIntegral_mono_on (integrableOn_const (C := (1 / 80000 : ℝ)) (by simp))
    (hg.mono_set hincl) measurableSet_Icc hlocal
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (500 : ℝ) ≤ 501)] at hmono
  have hsm := setIntegral_mono_set hg hnonneg (Filter.Eventually.of_forall hincl)
  have htotal := hmono.trans hsm
  norm_num [g, integral_neg, smul_eq_mul] at htotal
  linarith only [htotal]

/-- The constant intercept drops out because the central value is zero. -/
theorem weight_integral_split {F : ℝ → ℝ} {l s t : ℝ}
    (h₀ : IntegrableOn F (Ioi 1)) (h₂ : IntegrableOn (fun u => Real.log u ^ 2 * F u) (Ioi 1))
    (hR : IntegrableOn (fun u => chordResidual l s t (Real.log u) * F u) (Ioi 1))
    (hzero : (∫ u in Ioi (1 : ℝ), F u) = 0) :
    (∫ u in Ioi (1 : ℝ), clippedWeight l (Real.log u) * F u) =
      chordSlope l s t * (∫ u in Ioi (1 : ℝ), Real.log u ^ 2 * F u) +
        (∫ u in Ioi (1 : ℝ), chordResidual l s t (Real.log u) * F u) := by
  have hsplit : (fun u : ℝ => clippedWeight l (Real.log u) * F u) =
      (fun u => chordSlope l s t * (Real.log u ^ 2 * F u) + chordIntercept l s t * F u +
        chordResidual l s t (Real.log u) * F u) := by
    funext u
    unfold chordResidual
    ring
  have hleft : IntegrableOn (fun u => chordSlope l s t * (Real.log u ^ 2 * F u) +
      chordIntercept l s t * F u) (Ioi 1) := (h₂.const_mul _).add (h₀.const_mul _)
  rw [hsplit, integral_add hleft hR,
    integral_add (h₂.const_mul _) (h₀.const_mul _), integral_const_mul, integral_const_mul,
    hzero, mul_zero, add_zero]

/-- The residual on the positive far interval dominates the independent
enclosure of the original second completed derivative. -/
theorem common_limit_negative {l s t A R : ℝ}
    (hl : 0 < l) (hs : 2 * l < s) (hst : s < t)
    (hA : |A| ≤ 1 / (10 : ℝ) ^ 28) (hR : R ≤ -(1 / 80000 : ℝ)) :
    (33 / 4 + chordSlope l s t) * A + 2 * R < -(1 / 50000 : ℝ) := by
  have hden : 0 < s + t := by linarith
  have hfac : 0 ≤ 4 * l / (s + t) := by positivity
  have hfac' : 4 * l / (s + t) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hslope : 0 ≤ 33 / 4 + chordSlope l s t := by unfold chordSlope; linarith
  have hslope' : 33 / 4 + chordSlope l s t ≤ 7 := by unfold chordSlope; linarith
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp hA).2 hslope
  have hb := mul_le_mul_of_nonneg_right hslope' (by positivity : 0 ≤ 1 / (10 : ℝ) ^ 28)
  linarith only [ha, hb, hR]

/-- The recovered Fourier primitive fails the original bad-prime relation
at its first nontrivial coefficient. -/
theorem doubled_level_coefficient_ne {a₁ a₂ : ℂ} (h₁ : a₁ = 1) (h₂ : a₂ = -1) :
    (33 / 4 : ℂ) * a₂ - 8 * a₁ ≠ -((33 / 4 : ℂ) * a₁) := by
  norm_num [h₁, h₂]

/-- A lower-triangular convolution describes coefficients at the powers of
the bad prime after taking a finite sum of degeneracy pullbacks. -/
def geometricConvolution {R : Type*} [CommRing R] (a : R) (v : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), v k * a ^ (n - k)

theorem geometricConvolution_succ {R : Type*} [CommRing R] (a : R) (v : ℕ → R) (n : ℕ) :
    geometricConvolution a v (n + 1) = a * geometricConvolution a v n + v (n + 1) := by
  simp only [geometricConvolution, Finset.sum_range_succ (n := n + 1), Nat.sub_self, pow_zero,
    mul_one, Finset.mul_sum, add_left_inj]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (n + 1 : ℕ) - k = (n - k) + 1 from by have := Finset.mem_range.mp hk; omega,
    pow_succ]
  ring

theorem higher_pullbacks_zero_of_bad_prime_recurrence {R : Type*} [CommRing R]
    {a : R} {v : ℕ → R}
    (h : ∀ n, geometricConvolution a v (n + 1) = a * geometricConvolution a v n) (n : ℕ) :
    v (n + 1) = 0 := by
  have h' := (geometricConvolution_succ a v n).symm.trans (h n)
  exact add_left_cancel (by simpa only [add_zero] using h')

end BSD.MazurTateBadPrime

#print axioms BSD.MazurTateBadPrime.chordResidual_times_nonpos
#print axioms BSD.MazurTateBadPrime.integrated_chordResidual_le
#print axioms BSD.MazurTateBadPrime.weight_integral_split
#print axioms BSD.MazurTateBadPrime.common_limit_negative
#print axioms BSD.MazurTateBadPrime.doubled_level_coefficient_ne
#print axioms BSD.MazurTateBadPrime.higher_pullbacks_zero_of_bad_prime_recurrence
