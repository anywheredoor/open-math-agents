import RegularityAdvectionBound
import RegularitySymbolEnstrophy
import Breakdown.Uniqueness.RegAprioriAuxEnergyPart1
import Breakdown.Uniqueness.RegGlueAux
import Breakdown.Uniqueness.RegIdentifyAuxAdvect
import Breakdown.Uniqueness.RegPersistAuxMeas

open MeasureTheory Set Filter Real Breakdown Breakdown.Freq Breakdown.SmoothFlow
open scoped ENNReal Topology

noncomputable section

namespace ClayNavierStokesRegularity

private theorem hsNormSq_zero_norm_smul (f : Space → CSpace) :
    hsNormSq 0 (fun ξ => ‖ξ‖ • f ξ) = homNormSq 1 f := by
  unfold hsNormSq hsWeight homNormSq
  refine lintegral_congr fun ξ => ?_
  rw [pow_zero, ENNReal.ofReal_one, one_mul, ← ofReal_norm, norm_smul,
    Real.norm_of_nonneg (norm_nonneg ξ), ENNReal.ofReal_mul (norm_nonneg _), mul_pow,
    ← ENNReal.ofReal_pow (norm_nonneg ξ), ofReal_norm]

private theorem continuousOn_homNormSq_one_toReal {T : ℝ} {F : ℝ → Space → CSpace}
    (hF : IsHsCurve 1 F 0 T) : ContinuousOn (fun t => (homNormSq 1 (F t)).toReal) (Icc 0 T) := by
  let G := fun t ξ => ‖ξ‖ • F t ξ
  have hG : IsHsCurve 0 G 0 T := by
    refine ⟨fun t ht => ⟨continuous_norm.aestronglyMeasurable.smul (hF.1 t ht).1, ?_⟩, ?_⟩
    · change hsNormSq 0 (fun ξ => ‖ξ‖ • F t ξ) < ⊤
      rw [hsNormSq_zero_norm_smul]
      exact (homNormSq_le_hsNormSq le_rfl _).trans_lt (hF.1 t ht).2
    · intro t₀ ht₀
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hF.2 t₀ ht₀)
        (fun _ => bot_le) (fun t => ?_)
      rw [show G t - G t₀ = fun ξ => ‖ξ‖ • (F t - F t₀) ξ from by
        funext ξ
        exact (smul_sub _ _ _).symm, hsNormSq_zero_norm_smul]
      exact homNormSq_le_hsNormSq le_rfl _
  simpa only [G, hsNormSq_zero_norm_smul] using continuousOn_hsNormSq_toReal hG

/-- A uniform velocity bound on a finite interval bounds the first homogeneous
Sobolev norm on that entire interval. The constants are uniform up to its endpoint. -/
theorem homNormSq_one_bounded_of_symbolFlow_sup_velocity {T : ℝ} (hT : 0 < T)
    {F₀ : Space → CSpace} {F : ℝ → Space → CSpace}
    (hFin : ∀ m, hsNormSq m F₀ < ⊤)
    (hFlow : ∀ b ∈ Ioo 0 T, IsSymbolFlow 3 F F₀ b) (M : ℝ)
    (hU : ∀ t ∈ Ico 0 T, ∀ x, ‖physField (F t) x‖ ≤ M) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, homNormSq 1 (F t) ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK, hNL⟩ := lintegral_nonlinSymbol_le_of_velocity_bound M
  have hall (b : ℝ) (hb : b ∈ Ioo 0 T) (m : ℕ) : IsHsCurve m F 0 b :=
    isHsCurve_of_flow (hFlow b hb) hFin m
  have hslice (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ b ∈ Ioo 0 T, t ∈ Icc 0 b := by
    have ht0 := ht.1
    have htT := ht.2
    exact ⟨(t + T) / 2, ⟨by linarith, by linarith⟩, ht0, by linarith⟩
  obtain ⟨b, hb, h0b⟩ := hslice 0 ⟨le_rfl, hT⟩
  refine ⟨_, homNormSq_one_bounded_of_nonlin_control hT hK ((hall b hb 3).1 0 h0b).1 ?_
    (fun s hs => continuousOn_homNormSq_one_toReal (hall s hs 1)) (fun s hs => (hFlow s hs).2.1)
    (fun s hs => continuousOn_nonlinSymbol_of_hsCurve (hall s hs 1))
    (fun s hs => aemeasurable_enorm_nonlinSymbol (hall s hs 3) (hFlow s hs).2.2.1) ?_⟩
  · intro t ht
    obtain ⟨b, hb, htb⟩ := hslice t ht
    exact (homNormSq_le_hsNormSq le_rfl _).trans_lt ((hall b hb 1).1 t htb).2
  · intro t ht
    obtain ⟨b, hb, htb⟩ := hslice t ht
    have hm := ((hall b hb 3).1 t htb).1
    have hf m := ((hall b hb m).1 t htb).2
    have hs := (hFlow b hb).2.2.1 t htb
    exact hNL hm hs hf (hU t ht) (advectionAt_physField_eq hm hs hf)

#print axioms homNormSq_one_bounded_of_symbolFlow_sup_velocity

end ClayNavierStokesRegularity
