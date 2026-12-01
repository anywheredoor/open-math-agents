import RegularityFourierDerivatives
import Breakdown.Uniqueness.RegToolkit
import Breakdown.Uniqueness.RegUniqueAux2

open MeasureTheory Set Filter Breakdown Breakdown.Freq Breakdown.SmoothFlow
open scoped ContDiff ENNReal FourierTransform Topology

noncomputable section

namespace ClayNavierStokesRegularity

private theorem frequency_weight_neg_input (weight : Space → ℝ≥0∞)
    (hEven : ∀ ξ, weight (-ξ) = weight ξ) (f : Space → CSpace) :
    ∫⁻ ξ, weight ξ * ‖f (-ξ)‖ₑ ^ 2 = ∫⁻ ξ, weight ξ * ‖f ξ‖ₑ ^ 2 := by
  calc
    ∫⁻ ξ, weight ξ * ‖f (-ξ)‖ₑ ^ 2 =
        ∫⁻ ξ, (fun y => weight y * ‖f y‖ₑ ^ 2) (-ξ) :=
      lintegral_congr fun ξ => by simp [hEven]
    _ = _ := (Measure.measurePreserving_neg (volume : Measure Space)).lintegral_comp_emb
      measurableEmbedding_neg (fun y : Space => weight y * ‖f y‖ₑ ^ 2)

private theorem homNormSq_le_hsNormSq_self (m : ℕ) (f : Space → CSpace) :
    homNormSq m f ≤ hsNormSq m f := by
  apply lintegral_mono
  intro ξ
  have h : ‖ξ‖ ^ (2 * m) ≤ hsWeight m ξ := by
    rw [pow_mul]
    unfold hsWeight
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl

private theorem integrable_frequency_moment {f : Space → CSpace}
    (hf : AEStronglyMeasurable f volume) {m : ℕ} (hm : hsNormSq (m + 2) f < ⊤) :
    Integrable (fun ξ : Space => ‖ξ‖ ^ m * ‖f ξ‖) volume := by
  obtain ⟨C, hC⟩ := weightedFreqL1_le m
  have hmeas : AEStronglyMeasurable (fun ξ : Space => ‖ξ‖ ^ m * ‖f ξ‖) volume :=
    (continuous_norm.pow m).aestronglyMeasurable.mul hf.norm
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
  refine ((lintegral_mono fun ξ => ?_).trans (hC f)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.ne))
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

private theorem frequency_moment_L2 {f : Space → CSpace}
    (hf : AEStronglyMeasurable f volume) {m : ℕ} (hm : hsNormSq m f < ⊤) :
    MemLp (fun ξ : Space => ‖ξ‖ ^ m * ‖f ξ‖) 2 volume ∧
      eLpNorm (fun ξ : Space => ‖ξ‖ ^ m * ‖f ξ‖) 2 volume = homNormSq m f ^ (1 / 2 : ℝ) := by
  let q := fun ξ : Space => ‖ξ‖ ^ m * ‖f ξ‖
  have hsq : (∫⁻ ξ, ‖q ξ‖ₑ ^ (2 : ℝ)) = homNormSq m f := by
    apply lintegral_congr
    intro ξ
    rw [ENNReal.rpow_two, ← ofReal_norm, Real.norm_of_nonneg (by dsimp [q]; positivity),
      ← ENNReal.ofReal_pow (by dsimp [q]; positivity), show q ξ ^ 2 = ‖ξ‖ ^ (2 * m) * ‖f ξ‖ ^ 2 by
        dsimp [q]
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 2],
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg (f ξ)) 2, ofReal_norm]
  have hbound : eLpNorm q 2 volume = homNormSq m f ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat, eLpNorm', hsq]
  refine ⟨⟨(continuous_norm.pow m).aestronglyMeasurable.mul hf.norm, hbound.trans_lt ?_⟩, hbound⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ((homNormSq_le_hsNormSq_self m f).trans_lt hm).ne

/-- Inhomogeneous estimates ensure that the derivative is classical. The
size of a derivative of exact order is controlled by the homogeneous moment. -/
theorem eLpNorm_iteratedFDeriv_physField_hom_le {f : Space → CSpace}
    (hf : AEStronglyMeasurable f volume) (hfin : ∀ k, hsNormSq k f < ⊤) (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (physField f)) 2 volume ≤
      ∑ _ : Fin m → Fin 3, ‖(2 * Real.pi) ^ m‖ₑ * homNormSq m f ^ (1 / 2 : ℝ) := by
  let g := fun ξ : Space => f (-ξ)
  let q := fun ξ : Space => ‖ξ‖ ^ m * ‖g ξ‖
  have hg : AEStronglyMeasurable g volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hfin' (k : ℕ) : hsNormSq k g < ⊤ := by
    rw [show hsNormSq k g = hsNormSq k f from
      frequency_weight_neg_input (fun ξ => ENNReal.ofReal (hsWeight k ξ))
        (fun ξ => by simp [hsWeight]) f]
    exact hfin k
  obtain ⟨h2, h2b⟩ := frequency_moment_L2 hg (hfin' m)
  have hphys : physField f = fun y => realVec (𝓕 g y) := by
    funext y
    simp only [physField, Real.fourierInv_eq_fourier_comp_neg, g]
  rw [hphys]
  refine (eLpNorm_iteratedFDeriv_realVec_fourier_le hg
    (fun n _ => integrable_frequency_moment hg (hfin' (n + 2))) h2).trans ?_
  apply Finset.sum_le_sum
  intro j _
  change eLpNorm (((2 * Real.pi) ^ m : ℝ) • q) 2 volume ≤ _
  rw [show homNormSq m g = homNormSq m f from
    frequency_weight_neg_input (fun ξ => ENNReal.ofReal (‖ξ‖ ^ (2 * m)))
      (fun ξ => by simp) f] at h2b
  exact eLpNorm_const_smul_le.trans (by rw [h2b])

/-- The inhomogeneous Sobolev norm gives a bound for the physical derivative. -/
theorem eLpNorm_iteratedFDeriv_physField_le {f : Space → CSpace}
    (hf : AEStronglyMeasurable f volume) (hfin : ∀ k, hsNormSq k f < ⊤) (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (physField f)) 2 volume ≤
      ∑ _ : Fin m → Fin 3, ‖(2 * Real.pi) ^ m‖ₑ * hsNormSq m f ^ (1 / 2 : ℝ) := by
  refine (eLpNorm_iteratedFDeriv_physField_hom_le hf hfin m).trans ?_
  apply Finset.sum_le_sum
  intro j _
  gcongr
  exact homNormSq_le_hsNormSq_self m f

/-- A symbol curve with Sobolev bounds on a closed interval gives the corresponding
physical derivative bounds on the same interval. -/
theorem eLpNorm_iteratedFDeriv_physField_boundedOn {a b : ℝ} {F : ℝ → Space → CSpace}
    (hF : ∀ m, IsHsCurve m F a b) (m : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b,
      eLpNorm (iteratedFDeriv ℝ m (physField (F t))) 2 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hBound⟩ := hsCurve_bound (hF m)
  let B : ℝ≥0∞ := ∑ _ : Fin m → Fin 3, ‖(2 * Real.pi) ^ m‖ₑ * C ^ (1 / 2 : ℝ)
  have hconstant : ‖(2 * Real.pi) ^ m‖ₑ < ⊤ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_top
  have hB : B < ⊤ := ENNReal.sum_lt_top.2 fun _ _ =>
    ENNReal.mul_lt_top hconstant (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC)
  refine ⟨B.toReal, fun t ht => ?_⟩
  rw [ENNReal.ofReal_toReal hB.ne]
  refine (eLpNorm_iteratedFDeriv_physField_le ((hF 0).1 t ht).1 (fun k => ((hF k).1 t ht).2) m).trans ?_
  apply Finset.sum_le_sum
  intro j _
  gcongr
  exact hBound t ht

/-- Local Sobolev symbol bounds below the endpoint give the physical derivative
bounds on each closed interval required in the desk's finite-lifespan branch. -/
theorem eLpNorm_iteratedFDeriv_physField_boundedBefore {T : ℝ} {F : ℝ → Space → CSpace}
    (hT : 0 < T) (hF : ∀ b ∈ Ioo 0 T, ∀ m, IsHsCurve m F 0 b) :
    ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (physField (F t))) 2 volume ≤ ENNReal.ofReal C := by
  intro m T' hT'
  let b := (max 0 T' + T) / 2
  have hmax : max 0 T' < T := max_lt hT hT'
  have hb₀ : 0 < b := by
    dsimp [b]
    linarith [le_max_left (0 : ℝ) T']
  have hbT : b < T := by dsimp [b]; linarith
  have hT'b : T' ≤ b := by
    dsimp [b]
    linarith [le_max_right (0 : ℝ) T']
  obtain ⟨C, hC⟩ := eLpNorm_iteratedFDeriv_physField_boundedOn (hF b ⟨hb₀, hbT⟩) m
  exact ⟨C, fun t ht => hC t ⟨ht.1, ht.2.trans hT'b⟩⟩

#print axioms eLpNorm_iteratedFDeriv_physField_hom_le
#print axioms eLpNorm_iteratedFDeriv_physField_le
#print axioms eLpNorm_iteratedFDeriv_physField_boundedOn
#print axioms eLpNorm_iteratedFDeriv_physField_boundedBefore

end ClayNavierStokesRegularity
