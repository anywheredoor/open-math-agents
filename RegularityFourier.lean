import RegularityDatum
import Breakdown.FreqTr.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Fourier initial data for the whole-space regularity problem. -/

open scoped ContDiff ENNReal FourierTransform SchwartzMap RealInnerProductSpace
open Breakdown Breakdown.Freq MeasureTheory Real

noncomputable section

namespace ClayNavierStokesRegularity

variable {u₀ : Space → Space}

def complexDatum (h : NavierStokes.InitialVelocityConditionDecay u₀) : 𝓢(Space, CSpace) :=
  (schwartzDatum h).postcompCLM complexifyVec

def fourierDatum (h : NavierStokes.InitialVelocityConditionDecay u₀) : 𝓢(Space, CSpace) :=
  𝓕 (complexDatum h)

@[simp] theorem complexDatum_apply (h : NavierStokes.InitialVelocityConditionDecay u₀) (x : Space) :
    complexDatum h x = complexifyVec (u₀ x) := rfl

theorem recover_datum (h : NavierStokes.InitialVelocityConditionDecay u₀) (x : Space) :
    realVec ((𝓕⁻ (fourierDatum h : Space → CSpace)) x) = u₀ x := by
  rw [← SchwartzMap.fourierInv_coe, fourierDatum, FourierTransform.fourierInv_fourier_eq]
  ext i
  simp [realVec, complexifyVec]

theorem fourierDatum_weightedL2 (h : NavierStokes.InitialVelocityConditionDecay u₀) (m : ℕ) :
    (∫⁻ ξ : Space, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m) * ‖fourierDatum h ξ‖ₑ ^ 2) < ⊤ := by
  let weight : Space → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ m
  have hweight : weight.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (1 : ℝ)).add (Function.hasTemperateGrowth_norm_sq Space)).pow m
  let g := fourierDatum h
  let weighted := SchwartzMap.smulLeftCLM CSpace weight g
  obtain ⟨C, -, hC⟩ := g.decay 0 0
  have hbd : ∀ ξ, ‖g ξ‖ ≤ C := fun ξ => by simpa using hC ξ
  have hint : Integrable (fun ξ => ‖weighted ξ‖ * ‖g ξ‖) :=
    weighted.integrable.norm.mul_bdd g.continuous.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by simpa using hbd ξ)
  have heq : ∀ ξ, ENNReal.ofReal (weight ξ) * ‖g ξ‖ₑ ^ 2 =
      ENNReal.ofReal (‖weighted ξ‖ * ‖g ξ‖) := by
    intro ξ
    have hpos : 0 ≤ weight ξ := by dsimp [weight]; positivity
    rw [SchwartzMap.smulLeftCLM_apply_apply hweight, norm_smul, Real.norm_of_nonneg hpos,
      mul_assoc, ENNReal.ofReal_mul hpos, ← ofReal_norm, sq,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
  change (∫⁻ ξ : Space, ENNReal.ofReal (weight ξ) * ‖g ξ‖ₑ ^ 2) < ⊤
  simp_rw [heq]
  exact hint.lintegral_lt_top

theorem fourierDatum_neg (h : NavierStokes.InitialVelocityConditionDecay u₀) (ξ : Space) :
    fourierDatum h (-ξ) = conjVec (fourierDatum h ξ) := by
  have hg : Integrable (complexDatum h : Space → CSpace) := (complexDatum h).integrable
  have he : Integrable (fun v : Space => 𝐞 (-⟪v, ξ⟫) • complexDatum h v) := by
    rw [Real.fourierIntegral_convergent_iff]
    exact hg
  rw [fourierDatum, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← conjVec.integral_comp_comm he]
  congr 1
  ext v i
  simp [conjVec, complexifyVec, Circle.smul_def, Real.fourierChar_apply]
  left
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  exact Or.inl (map_ofNat _ 2).symm

private def traceMap : (Space →L[ℝ] CSpace) →L[ℝ] ℂ :=
  ∑ i : Fin 3, ((EuclideanSpace.proj i : CSpace →L[ℂ] ℂ).restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ CSpace (unitVector i))

private theorem traceMap_apply (A : Space →L[ℝ] CSpace) :
    traceMap A = ∑ i, A (unitVector i) i := by
  simp [traceMap]

private theorem datum_divergence (h : NavierStokes.InitialVelocityConditionDecay u₀) (x : Space) :
    divergenceAt u₀ x = 0 := by
  have hdiv := h.div_free x
  rw [NavierStokes.divergence,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)] at hdiv
  simpa [divergenceAt, unitVector, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    using hdiv

theorem fourierDatum_transverse (h : NavierStokes.InitialVelocityConditionDecay u₀) (ξ : Space) :
    ∑ i, ((ξ i : ℝ) : ℂ) * fourierDatum h ξ i = 0 := by
  let g := complexDatum h
  have hg : Integrable (g : Space → CSpace) := g.integrable
  have hgd : Integrable (fderiv ℝ (g : Space → CSpace)) := by
    exact (SchwartzMap.fderivCLM ℝ Space CSpace g).integrable
  have hF := congrFun (Real.fourier_fderiv hg g.differentiable hgd) ξ
  have hphase := (Real.fourierIntegral_convergent_iff (f := fderiv ℝ (g : Space → CSpace)) ξ).2 hgd
  have hL := congrArg traceMap hF
  rw [Real.fourier_eq, ← traceMap.integral_comp_comm hphase] at hL
  have hzero : ∀ x : Space, traceMap (𝐞 (-⟪x, ξ⟫) • fderiv ℝ g x) = 0 := by
    intro x
    have hd := datum_divergence h x
    have hderiv : fderiv ℝ g x = complexifyVec.comp (fderiv ℝ u₀ x) :=
      (complexifyVec.hasFDerivAt.comp x ((h.smooth.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [traceMap_apply, hderiv]
    simp [complexifyVec, Circle.smul_def, divergenceAt] at hd ⊢
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hd, Complex.ofReal_zero, mul_zero]
  simp only [hzero, integral_zero] at hL
  rw [traceMap_apply] at hL
  simp [unitVector] at hL
  simp only [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hL
  rw [← Finset.mul_sum] at hL
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum := (mul_eq_zero.mp hL.symm).resolve_left hne
  simpa only [fourierDatum, SchwartzMap.fourier_coe] using hsum

#print axioms recover_datum
#print axioms fourierDatum_weightedL2
#print axioms fourierDatum_neg
#print axioms fourierDatum_transverse

end ClayNavierStokesRegularity
