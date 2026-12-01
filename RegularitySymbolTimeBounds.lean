import RegularityPhysicalSquare
import Breakdown.Uniqueness.RegCurve
import Breakdown.Uniqueness.RegLocalAuxEstPart2
import Breakdown.Uniqueness.RegLocalAuxEstPart3
import Breakdown.Uniqueness.RegEmbedAux
import Breakdown.Uniqueness.RegAprioriAuxEnergyPart1

open MeasureTheory Set Filter Breakdown Breakdown.SmoothFlow Breakdown.Freq
open scoped ENNReal FourierTransform

noncomputable section

namespace ClayNavierStokesRegularity

private theorem hsNormSq_laplacian_symbol_le (m : ℕ) (f : Space → CSpace) :
    hsNormSq m (fun ξ => -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ) ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ 2) * hsNormSq (m + 2) f := by
  unfold hsNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  have hN : ‖-(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ‖ =
      (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖f ξ‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (show 0 ≤ hsWeight (m+2) ξ by unfold hsWeight; positivity),
    ← ENNReal.ofReal_mul (sq_nonneg (4 * Real.pi ^ 2)), hN]
  rw [← ENNReal.ofReal_pow (show 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖f ξ‖ by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ hsWeight m ξ by unfold hsWeight; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold hsWeight
  rw [pow_add]
  calc
    _ = (4 * Real.pi ^ 2) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ m * ((‖ξ‖ ^ 2) ^ 2 * ‖f ξ‖ ^ 2)) := by ring
    _ ≤ (4 * Real.pi ^ 2) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ m * ((1 + ‖ξ‖ ^ 2) ^ 2 * ‖f ξ‖ ^ 2)) := by
      have hx : (‖ξ‖ ^ 2) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by gcongr; linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) (by positivity))
        (sq_nonneg _)
    _ = _ := by ring

theorem timeDerivSymbol_sobolev_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Space → CSpace}, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (timeDerivSymbol f) volume ∧
      hsNormSq m (timeDerivSymbol f) ≤ 2 *
        (ENNReal.ofReal ((4 * Real.pi ^ 2)^2) * hsNormSq (m+2) f +
         ENNReal.ofReal C * hsNormSq (m+3) f ^ 2) := by
  obtain ⟨C, hC, hN⟩ := hsNormSq_nonlinSymbol_le (m + 3) (by omega)
  refine ⟨C, hC, ?_⟩
  intro f hf
  let L : Space → CSpace := fun ξ => -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ
  have hmL : AEStronglyMeasurable L volume :=
    (show Continuous fun ξ : Space => -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) by fun_prop).aestronglyMeasurable.smul hf
  have hmN : AEStronglyMeasurable (nonlinSymbol f) volume :=
    (measurable_nonlinSymbol hf).aestronglyMeasurable
  change AEStronglyMeasurable (L + nonlinSymbol f) volume ∧ _
  refine ⟨hmL.add hmN, (hsNormSq_add_le_two_mul m hmL).trans ?_⟩
  have hnonlinear := (hsNormSq_le_hsNormSq_of_le (by omega : m ≤ m + 3 - 1) _).trans (hN f hf)
  exact mul_le_mul' (le_refl (2 : ℝ≥0∞)) (add_le_add (hsNormSq_laplacian_symbol_le m f) hnonlinear)

/-- A bounded classical Sobolev curve controls the physical time-derivative
symbol in (L²), uniformly on its closed interval. -/
theorem physField_timeDerivSymbol_square_boundedOn {a b : ℝ} {F : ℝ → Space → CSpace}
    (hF : ∀ m, IsHsCurve m F a b) : ∃ C : ℝ, ∀ t ∈ Icc a b,
      MemLp (physField (timeDerivSymbol (F t))) 2 volume ∧
        (∫ x, ‖physField (timeDerivSymbol (F t)) x‖ ^ 2) ≤ C := by
  obtain ⟨B₂, hB₂, hb₂⟩ := hsCurve_bound (hF 2)
  obtain ⟨B₃, hB₃, hb₃⟩ := hsCurve_bound (hF 3)
  obtain ⟨K, _, hK⟩ := timeDerivSymbol_sobolev_le 0
  let A : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi ^ 2)^2)
  let B : ℝ≥0∞ := 2 * (A * B₂ + ENNReal.ofReal K * B₃ ^ 2)
  have hA : A < ⊤ := ENNReal.ofReal_lt_top
  have hB : B < ⊤ := ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top hA hB₂.lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hB₃.lt_top)⟩)
  refine ⟨B.toReal, fun t ht => ?_⟩
  have hFt : AEStronglyMeasurable (F t) volume := ((hF 0).1 t ht).1
  have hfin (m : ℕ) : hsNormSq m (timeDerivSymbol (F t)) < ⊤ := by
    obtain ⟨D, _, hD⟩ := timeDerivSymbol_sobolev_le m
    refine ((hD hFt).2).trans_lt (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ?_))
    exact ⟨ENNReal.mul_lt_top hA ((hF (m+2)).1 t ht).2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ((hF (m+3)).1 t ht).2)⟩
  obtain ⟨hmem, hbound⟩ := physField_square_le_hsNormSq_zero (hK hFt).1 hfin
  refine ⟨hmem, hbound.trans (ENNReal.toReal_mono hB.ne ?_)⟩
  refine (hK hFt).2.trans ?_
  change 2 * (A * hsNormSq 2 (F t) + ENNReal.ofReal K * hsNormSq 3 (F t) ^ 2) ≤ B
  dsimp only [B]
  gcongr
  · exact hb₂ t ht
  · exact hb₃ t ht

#print axioms timeDerivSymbol_sobolev_le
#print axioms physField_timeDerivSymbol_square_boundedOn

end ClayNavierStokesRegularity
