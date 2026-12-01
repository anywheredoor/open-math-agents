import RegularitySymbolDerivatives
import Breakdown.Uniqueness.RegEmbedAux

open MeasureTheory Filter Breakdown Breakdown.SmoothFlow Breakdown.Freq
open scoped ENNReal FourierTransform

noncomputable section

namespace ClayNavierStokesRegularity

/-- Fourier Sobolev finiteness bounds the real reconstructed field in (L²). -/
theorem physField_square_le_hsNormSq_zero {f : Space → CSpace}
    (hf : AEStronglyMeasurable f volume) (hfin : ∀ m, hsNormSq m f < ⊤) :
    MemLp (physField f) 2 volume ∧ (∫ x, ‖physField f x‖ ^ 2) ≤ (hsNormSq 0 f).toReal := by
  have hMem : MemLp (physField f) 2 volume := Internal.RegEmbed.memLp_realVec_freqTrInv
    (Internal.RegEmbed.hasMoments_of hf hfin).integrable (Internal.RegEmbed.memLp_self hf hfin)
  refine ⟨hMem, ?_⟩
  have hm : eLpNorm (physField f) 2 volume ≤ hsNormSq 0 f ^ (1/2 : ℝ) := by
    calc
      _ = eLpNorm (iteratedFDeriv ℝ 0 (physField f)) 2 volume :=
        eLpNorm_congr_norm_ae (ae_of_all _ fun _ => (norm_iteratedFDeriv_zero ..).symm)
      _ ≤ _ := by simpa [Fintype.card_fun] using eLpNorm_iteratedFDeriv_physField_le hf hfin 0
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Space))
    (f := physField f) (p := 2) two_ne_zero
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  have hEq : ENNReal.ofReal (∫ x, ‖physField f x‖ ^ 2) = eLpNorm (physField f) 2 volume ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hMem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (ae_of_all _ fun _ => sq_nonneg _), h2]
    exact lintegral_congr fun x => by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hsq : eLpNorm (physField f) 2 volume ^ 2 ≤ hsNormSq 0 f := by
    calc
      _ ≤ (hsNormSq 0 f ^ (1/2 : ℝ)) ^ (2 : ℕ) := by gcongr
      _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hEq, ENNReal.ofReal_toReal (hfin 0).ne]
  exact hsq

#print axioms physField_square_le_hsNormSq_zero

end ClayNavierStokesRegularity
