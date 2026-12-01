import RegularitySymbolDerivatives
import Breakdown.Uniqueness.RegEmbedAux
import Breakdown.Uniqueness.RegIdentifyAuxSymbol
import Breakdown.Uniqueness.RegLocalAuxEstPart3

open MeasureTheory Breakdown Breakdown.Freq Breakdown.SmoothFlow
open scoped ENNReal FourierTransform

noncomputable section

namespace ClayNavierStokesRegularity

private theorem eLpNorm_physField_eq_of_conjugate {f : Space → CSpace}
    (h1 : MemLp f 1 volume) (h2 : MemLp f 2 volume)
    (hSym : ∀ ξ, f (-ξ) = conjVec (f ξ)) :
    eLpNorm (physField f) 2 volume = eLpNorm f 2 volume := by
  have hin := memLp_one_iff_integrable.1 h1
  have hnorm (x : Space) : ‖physField f x‖ = ‖𝓕⁻ f x‖ := by
    have hReal := Internal.RegEmbed.complexifyVec_realVec (Internal.RegEmbed.conjVec_freqTrInv hin hSym x)
    calc
      ‖physField f x‖ = ‖complexifyVec (physField f x)‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by simp [complexifyVec])
      _ = ‖𝓕⁻ f x‖ := congrArg norm hReal
  have hto : toLpOrZero 2 f = h2.toLp f := by simp [toLpOrZero, h2]
  have hLp : eLpNorm (freqTrL2.symm (toLpOrZero 2 f) : Space → CSpace) 2 volume =
      eLpNorm (toLpOrZero 2 f : Space → CSpace) 2 volume := by
    have hR : (eLpNorm (freqTrL2.symm (toLpOrZero 2 f) : Space → CSpace) 2 volume).toReal =
        (eLpNorm (toLpOrZero 2 f : Space → CSpace) 2 volume).toReal := by
      rw [← Lp.norm_def, ← Lp.norm_def]
      exact LinearIsometryEquiv.norm_map _ _
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 hR
  calc
    eLpNorm (physField f) 2 volume = eLpNorm (𝓕⁻ f) 2 volume :=
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hnorm)
    _ = eLpNorm (freqTrL2.symm (toLpOrZero 2 f) : Space → CSpace) 2 volume :=
      eLpNorm_congr_ae (Internal.RegEmbed.freqTrInv_ae hin h2)
    _ = eLpNorm f 2 volume := hLp.trans (by rw [hto]; exact eLpNorm_congr_ae (MemLp.coeFn_toLp h2))

/-- A bound for the physical velocity controls the squared (L^2) norm of the
nonlinear frequency symbol by the homogeneous (H^1) norm, using the
pointwise identity between the physical and frequency advection fields. -/
theorem lintegral_nonlinSymbol_le_of_velocity_bound (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Space → CSpace}, AEStronglyMeasurable f volume →
      IsSolenoidalSymbol f → (∀ m, hsNormSq m f < ⊤) → (∀ x, ‖physField f x‖ ≤ M) →
      (fun x => advectionAt (physField f) x) = physField (advectionSymbol f) →
      (∫⁻ ξ, ‖nonlinSymbol f ξ‖ₑ ^ 2) ≤ ENNReal.ofReal K * homNormSq 1 f := by
  let C : ℝ≥0∞ := ‖M‖ₑ * ∑ _ : Fin 1 → Fin 3, ‖(2 * Real.pi) ^ (1 : ℕ)‖ₑ
  have hC : C < ⊤ := ENNReal.mul_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top)
    (ENNReal.sum_lt_top.2 (fun _ _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))
  refine ⟨(C ^ 2).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro f hf hSol hFin hU hIdentity
  let u := physField f
  have hAdv : eLpNorm (fun x => advectionAt u x) 2 volume ≤
      ‖M‖ₑ * eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume := by
    have h := eLpNorm_mono_real (p := 2) (μ := volume) (f := fun x => advectionAt u x)
      (g := fun x => M * ‖iteratedFDeriv ℝ 1 u x‖) (fun x => by
        rw [norm_iteratedFDeriv_one, advectionAt]
        exact ((fderiv ℝ u x).le_opNorm (u x)).trans
          (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _)))
    refine h.trans ?_
    change eLpNorm (M • fun x => ‖iteratedFDeriv ℝ 1 u x‖) 2 volume ≤ _
    exact eLpNorm_const_smul_le.trans_eq (by rw [eLpNorm_norm])
  have hAeq : eLpNorm (advectionSymbol f) 2 volume = eLpNorm (fun x => advectionAt u x) 2 volume := by
    rw [show (fun x => advectionAt u x) = physField (advectionSymbol f) from hIdentity]
    exact (eLpNorm_physField_eq_of_conjugate (memLp_one_advectionSymbol hf hSol hFin)
      (memLp_two_advectionSymbol hf hSol hFin) (advectionSymbol_neg hf hSol hFin)).symm
  have hL : eLpNorm (nonlinSymbol f) 2 volume ≤ C * homNormSq 1 f ^ (1 / 2 : ℝ) := by
    calc
      eLpNorm (nonlinSymbol f) 2 volume ≤ eLpNorm (advectionSymbol f) 2 volume :=
        eLpNorm_mono (fun ξ => by
          simpa only [nonlinSymbol, norm_neg] using norm_divFreeC_le_self ξ (advectionSymbol f ξ))
      _ = _ := hAeq
      _ ≤ ‖M‖ₑ * eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume := hAdv
      _ ≤ C * homNormSq 1 f ^ (1 / 2 : ℝ) := by
        unfold C
        rw [mul_assoc, Finset.sum_mul]
        exact mul_le_mul' le_rfl (eLpNorm_iteratedFDeriv_physField_hom_le hf hFin 1)
  have hsq : (∫⁻ ξ, ‖nonlinSymbol f ξ‖ₑ ^ 2) = eLpNorm (nonlinSymbol f) 2 volume ^ 2 := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := nonlinSymbol f) (p := 2) two_ne_zero).symm
  rw [hsq, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hC.ne)]
  refine (pow_le_pow_left' hL 2).trans_eq ?_
  have hpower : (homNormSq 1 f ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = homNormSq 1 f := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, hpower]

#print axioms lintegral_nonlinSymbol_le_of_velocity_bound

end ClayNavierStokesRegularity
