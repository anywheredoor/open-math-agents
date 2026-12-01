import RegularityPressureFourierBounds
import Breakdown.Uniqueness.RegPhysAuxPressurePart2
import Breakdown.Uniqueness.RegPhysAuxPressurePart3
import Breakdown.Uniqueness.RegPhysAuxDeriv
import Breakdown.Uniqueness.RegEmbedAux

open MeasureTheory Set Filter Breakdown Breakdown.Freq Breakdown.SmoothFlow
open scoped ENNReal FourierTransform

noncomputable section

namespace ClayNavierStokesRegularity

private theorem norm_pressureBilin_le_L2 {f : Space → CSpace} (hf : MemLp f 2 volume)
    (ξ : Space) : ‖pressureBilinSymbol f f ξ‖ ≤ 9 * ∫ η, ‖f η‖ ^ 2 := by
  have hshift : MemLp (fun η => f (ξ - η)) 2 volume :=
    hf.comp_measurePreserving ((volume : Measure Space).measurePreserving_sub_left ξ)
  have hi := hf.norm.integrable_mul hshift.norm
  rw [pressureBilinSymbol, norm_neg]
  calc
    _ ≤ ∫ η, (9 : ℝ) * (‖f η‖ * ‖f (ξ - η)‖) :=
      norm_integral_le_of_norm_le (hi.const_mul 9)
        (ae_of_all _ fun η => PressureSingle.Internal.norm_pairTerm_le ξ (f η) (f (ξ - η)))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_autocorrelation_le hf ξ) (by norm_num)

private theorem pressure_moment_L2 {f : Space → CSpace}
    (hf : ∀ k, MemLp f 1 (weightL1Measure k)) (h2 : MemLp f 2 volume)
    (hsol : IsSolenoidalSymbol f) :
    AEStronglyMeasurable (pressureSymbol f) volume ∧
      Integrable (fun ξ => (1 + ‖ξ‖) ^ 2 * ‖pressureSymbol f ξ‖) ∧
      MemLp (fun ξ => (((1 + ‖ξ‖) : ℝ) : ℂ) * pressureSymbol f ξ) 2 volume := by
  let single : CSpace := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  let g := pressureSymbol f
  have hV : MemLp (fun ξ => g ξ • single) 1 (weightL1Measure 2) := by
    change MemLp _ 1 (weightedVolume 2)
    refine MemLp.ae_eq ?_ (PressureSingle.Internal.memLp_pressureSingle (hf 2) (hf 2))
    refine (PressureSingle.Internal.weighted_ac 2).ae_le ?_
    filter_upwards [PressureSingle.Internal.pressureSymbol_ae_eq (hf 1) hsol] with ξ hξ
    change pressureBilinSymbol f f ξ • single = pressureSymbol f ξ • single
    rw [hξ]
  have hm : AEStronglyMeasurable g volume := by
    have hproj := (EuclideanSpace.proj (0 : Fin 3) : CSpace →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
      (hV.1.mono_ac (volume_ac_weight 2))
    exact hproj.congr (ae_of_all _ fun ξ => by simp [single])
  have hW : Integrable (fun ξ => (1 + ‖ξ‖) ^ 2 * ‖g ξ‖) :=
    (Breakdown.SmoothFlow.Internal.integrable_weight_smul hV).norm.congr
    (ae_of_all _ fun ξ => by
      simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg (1 + ‖ξ‖)), single]
      simp)
  have hB : ∀ᵐ ξ ∂(volume : Measure Space), ‖g ξ‖ ≤ 9 * ∫ η, ‖f η‖ ^ 2 := by
    filter_upwards [PressureSingle.Internal.pressureSymbol_ae_eq (hf 1) hsol] with ξ hξ
    rw [show g ξ = pressureSymbol f ξ from rfl, hξ]
    exact norm_pressureBilin_le_L2 h2 ξ
  exact ⟨hm, hW, weighted_memLp_two_of_norm_bound hm
    (continuous_const.add continuous_norm).aestronglyMeasurable hB hW⟩

/-- Weighted Fourier moments give physical square-integrability of the
corresponding real scalar and its gradient. -/
private theorem memLp_physScalar_gradient_of_moment {g : Space → ℂ}
    (hm : AEStronglyMeasurable g volume)
    (hW : Integrable (fun ξ => (1 + ‖ξ‖) ^ 2 * ‖g ξ‖))
    (h2w : MemLp (fun ξ => (((1 + ‖ξ‖) : ℝ) : ℂ) * g ξ) 2 volume) :
    MemLp (physScalar g) 2 volume ∧ MemLp (gradientAt (physScalar g)) 2 volume := by
  let single : CSpace := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  have hsingle : ∀ ξ : Space, ‖g ξ • single‖ = ‖g ξ‖ := fun ξ => by
    rw [norm_smul]
    simp [single]
  have hfreq : ∀ ξ : Space, ‖g ξ • freqVec ξ‖ = ‖ξ‖ * ‖g ξ‖ := fun ξ => by
    rw [norm_smul, Breakdown.SmoothFlow.Internal.norm_freqVec, mul_comm]
  have hWn (ξ : Space) : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hWg (ξ : Space) : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
  have hW0 (ξ : Space) : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
  have hgI : Integrable g := hW.mono' hm (ae_of_all _ fun ξ => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hW0 ξ) (norm_nonneg (g ξ)))
  have hSI : Integrable (fun ξ => g ξ • single) := hW.mono' (hm.smul aestronglyMeasurable_const)
    (ae_of_all _ fun ξ => by rw [hsingle]; simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hW0 ξ) (norm_nonneg (g ξ)))
  have hv : Continuous freqVec := complexifyVec.continuous
  have hFI : Integrable (fun ξ => g ξ • freqVec ξ) := hW.mono' (hm.smul hv.aestronglyMeasurable)
    (ae_of_all _ fun ξ => by rw [hfreq]; exact mul_le_mul_of_nonneg_right (hWg ξ) (norm_nonneg (g ξ)))
  have hwN (ξ : Space) : ‖(((1 + ‖ξ‖) : ℝ) : ℂ) * g ξ‖ = (1 + ‖ξ‖) * ‖g ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hS2 : MemLp (fun ξ => g ξ • single) 2 volume :=
    h2w.of_le hSI.aestronglyMeasurable (ae_of_all _ fun ξ => by
      rw [hsingle, hwN]; simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hWn ξ) (norm_nonneg (g ξ)))
  have hF2 : MemLp (fun ξ => g ξ • freqVec ξ) 2 volume :=
    h2w.of_le hFI.aestronglyMeasurable (ae_of_all _ fun ξ => by
      rw [hfreq, hwN]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg (g ξ)))
  constructor
  · have hS := Internal.RegEmbed.memLp_realVec_freqTrInv hSI hS2
    have hProj := (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).comp_memLp' hS
    refine hProj.ae_eq (ae_of_all _ fun x => ?_)
    change realVec (𝓕⁻ (fun ξ => g ξ • single) x) 0 = physScalar g x
    change ((𝓕⁻ (fun ξ => g ξ • single) x) 0).re = (𝓕⁻ g x).re
    rw [Internal.freqTrInv_coord hSI x 0]
    have he : (fun ξ => (g ξ • single) (0 : Fin 3)) = g := by
      funext ξ
      simp [single]
    rw [he]
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    have he : (c • fun ξ => g ξ • freqVec ξ) = fun ξ => (c * g ξ) • freqVec ξ := by
      funext ξ
      change c • (g ξ • freqVec ξ) = (c * g ξ) • freqVec ξ
      exact smul_smul c (g ξ) (freqVec ξ)
    have hGI : Integrable (fun ξ => (c * g ξ) • freqVec ξ) := by
      rw [← he]
      exact hFI.smul c
    have hG2 : MemLp (fun ξ => (c * g ξ) • freqVec ξ) 2 volume := by
      rw [← he]
      exact hF2.const_smul c
    have hG := Internal.RegEmbed.memLp_realVec_freqTrInv hGI hG2
    exact hG.ae_eq (ae_of_all _ fun x => (gradientAt_physScalar hgI hFI x).symm)

/-- The canonical pressure and its spatial gradient lie in physical (L²)
under the Fourier moment hypotheses of the classical solution construction. -/
theorem memLp_physPressure_and_gradient {f : Space → CSpace}
    (hf : ∀ k, MemLp f 1 (weightL1Measure k)) (h2 : MemLp f 2 volume)
    (hsol : IsSolenoidalSymbol f) :
    MemLp (physScalar (pressureSymbol f)) 2 volume ∧
      MemLp (gradientAt (physScalar (pressureSymbol f))) 2 volume := by
  obtain ⟨hm, hW, h2w⟩ := pressure_moment_L2 hf h2 hsol
  exact memLp_physScalar_gradient_of_moment hm hW h2w

#print axioms memLp_physPressure_and_gradient

end ClayNavierStokesRegularity
