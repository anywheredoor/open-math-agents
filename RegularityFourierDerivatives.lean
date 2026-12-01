import RegularityDerivativeNorm
import Breakdown.FreqTr.FreqTrL1
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open MeasureTheory Breakdown Breakdown.Freq VectorFourier
open scoped ContDiff ENNReal FourierTransform

noncomputable section

namespace ClayNavierStokesRegularity

/-- Taking an iterated derivative along fixed real directions agrees with
Fourier multiplication by the corresponding multilinear symbol. -/
theorem iteratedFDeriv_realVec_fourier_apply {f : Space → CSpace} {m : ℕ}
    (hf : AEStronglyMeasurable f volume)
    (hm : ∀ n : ℕ, n ≤ m → Integrable (fun ξ : Space => ‖ξ‖ ^ n * ‖f ξ‖) volume)
    (directions : Fin m → Space) (x : Space) :
    iteratedFDeriv ℝ m (fun y => realVec (𝓕 f y)) x directions =
      realVec (𝓕 (fun ξ => fourierPowSMulRight (innerSL ℝ) f ξ m directions) x) := by
  have hmom (n : ℕ) (hn : (n : ℕ∞) ≤ (m : ℕ∞)) :
      Integrable (fun ξ : Space => ‖ξ‖ ^ n * ‖f ξ‖) volume :=
    hm n (by exact_mod_cast hn)
  have hcont : ContDiff ℝ (m : ℕ∞) (𝓕 f) := Real.contDiff_fourier hmom
  have hmul := integrable_fourierPowSMulRight (innerSL ℝ) (hm m le_rfl) hf
  change iteratedFDeriv ℝ m (realVec ∘ 𝓕 f) x directions = _
  rw [realVec.iteratedFDeriv_comp_left hcont.contDiffAt (by exact_mod_cast (le_rfl : m ≤ m)),
    Real.iteratedFDeriv_fourier hmom hf le_rfl]
  change realVec ((𝓕 (fun ξ => fourierPowSMulRight (innerSL ℝ) f ξ m) x) directions) = _
  rw [Real.fourier_continuousMultilinearMap_apply hmul]

private theorem norm_realVec_le (v : CSpace) : ‖realVec v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  change ‖(v i).re‖ ^ 2 ≤ ‖v i‖ ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2

/-- Plancherel estimates the physical real vector of a Fourier transform. -/
theorem eLpNorm_realVec_fourier_le {f : Space → CSpace}
    (h1 : MemLp f 1 volume) (h2 : MemLp f 2 volume) :
    eLpNorm (fun x => realVec (𝓕 f x)) 2 volume ≤ eLpNorm f 2 volume := by
  have hae := freqTrL1L2.1 f h1 h2
  have hto : toLpOrZero 2 f = h2.toLp f := by simp [toLpOrZero, h2]
  have hnorm : eLpNorm (freqTrL2 (toLpOrZero 2 f) : Space → CSpace) 2 volume =
      eLpNorm f 2 volume := by
    have he : (eLpNorm (freqTrL2 (toLpOrZero 2 f) : Space → CSpace) 2 volume).toReal =
        (eLpNorm (toLpOrZero 2 f : Space → CSpace) 2 volume).toReal := by
      rw [← Lp.norm_def, ← Lp.norm_def]
      exact LinearIsometryEquiv.norm_map _ _
    rw [ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)] at he
    rw [he, hto]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp h2)
  calc
    eLpNorm (fun x => realVec (𝓕 f x)) 2 volume ≤ eLpNorm (𝓕 f) 2 volume :=
      eLpNorm_mono fun x => norm_realVec_le (𝓕 f x)
    _ = eLpNorm (freqTrL2 (toLpOrZero 2 f) : Space → CSpace) 2 volume :=
      eLpNorm_congr_ae hae.symm
    _ = eLpNorm f 2 volume := hnorm

local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Weighted Fourier \(L^2\) control bounds every spatial derivative in the
multilinear norm used by the whole-space reduction. -/
theorem eLpNorm_iteratedFDeriv_realVec_fourier_le {f : Space → CSpace} {m : ℕ}
    (hf : AEStronglyMeasurable f volume)
    (hm : ∀ n : ℕ, n ≤ m → Integrable (fun ξ : Space => ‖ξ‖ ^ n * ‖f ξ‖) volume)
    (h2 : MemLp (fun ξ : Space => ‖ξ‖ ^ m * ‖f ξ‖) 2 volume) :
    eLpNorm (iteratedFDeriv ℝ m (fun y => realVec (𝓕 f y))) 2 volume ≤
      ∑ _ : Fin m → Fin 3, eLpNorm (fun ξ : Space => (2 * Real.pi) ^ m * (‖ξ‖ ^ m * ‖f ξ‖)) 2 volume := by
  have hmom (n : ℕ) (hn : (n : ℕ∞) ≤ (m : ℕ∞)) :
      Integrable (fun ξ : Space => ‖ξ‖ ^ n * ‖f ξ‖) volume :=
    hm n (by exact_mod_cast hn)
  let D := iteratedFDeriv ℝ m (fun y => realVec (𝓕 f y))
  let d (j : Fin m → Fin 3) := fun i => e (j i)
  have hcont : ContDiff ℝ (m : ℕ∞) (fun y => realVec (𝓕 f y)) :=
    realVec.contDiff.comp (Real.contDiff_fourier hmom)
  have hc : Continuous D := hcont.continuous_iteratedFDeriv (by exact_mod_cast (le_rfl : m ≤ m))
  refine (eLpNorm_multilinear_le_sum_coordinateNorms (D := D)
    (fun j => (hc.eval_const (d j)).aestronglyMeasurable)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  let q := fun ξ => fourierPowSMulRight (innerSL ℝ) f ξ m (d j)
  have hq1 : Integrable q volume :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space) CSpace (d j)).integrable_comp
      (integrable_fourierPowSMulRight (innerSL ℝ) (hm m le_rfl) hf)
  have hprod : ∏ i : Fin m, ‖d j i‖ = 1 := Finset.prod_eq_one fun i _ =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one (j i)
  have hpt (ξ : Space) : ‖q ξ‖ ≤ (2 * Real.pi) ^ m * (‖ξ‖ ^ m * ‖f ξ‖) := by
    calc
      ‖q ξ‖ ≤ ‖fourierPowSMulRight (innerSL ℝ) f ξ m‖ * ∏ i, ‖d j i‖ :=
        (fourierPowSMulRight (innerSL ℝ) f ξ m).le_opNorm (d j)
      _ = ‖fourierPowSMulRight (innerSL ℝ) f ξ m‖ := by rw [hprod, mul_one]
      _ ≤ (2 * Real.pi * ‖innerSL ℝ (E := Space)‖) ^ m * ‖ξ‖ ^ m * ‖f ξ‖ :=
        norm_fourierPowSMulRight_le (innerSL ℝ) f ξ m
      _ ≤ (2 * Real.pi) ^ m * (‖ξ‖ ^ m * ‖f ξ‖) := by
        have hb : 2 * Real.pi * ‖innerSL ℝ (E := Space)‖ ≤ 2 * Real.pi :=
          mul_le_of_le_one_right (by positivity) (norm_innerSL_le ℝ)
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.pi * ‖innerSL ℝ (E := Space)‖) hb m
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ ‖ξ‖ ^ m))
            (norm_nonneg (f ξ))
  have hq2 : MemLp q 2 volume :=
    (h2.const_mul ((2 * Real.pi) ^ m)).mono' hq1.aestronglyMeasurable (ae_of_all _ hpt)
  have heq : (fun x => D x (d j)) = fun x => realVec (𝓕 q x) :=
    funext (iteratedFDeriv_realVec_fourier_apply hf hm (d j))
  rw [heq]
  exact (eLpNorm_realVec_fourier_le (memLp_one_iff_integrable.2 hq1) hq2).trans (eLpNorm_mono_real hpt)

#print axioms iteratedFDeriv_realVec_fourier_apply
#print axioms eLpNorm_realVec_fourier_le
#print axioms eLpNorm_iteratedFDeriv_realVec_fourier_le

end ClayNavierStokesRegularity
