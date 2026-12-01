import RegularityMaximal
import RegularityFourier
import RegularitySymbolDerivatives
import ClayBridge
import Breakdown.Uniqueness.RegGlueAux
import Breakdown.Uniqueness.RegUnique
import Breakdown.Uniqueness.RegPhys
import Breakdown.Uniqueness.RegBounds

/-! Classical Navier–Stokes lifespan and physical reconstruction from the Fourier flow. -/

open scoped ContDiff ENNReal Laplacian
open Set MeasureTheory Breakdown Breakdown.Freq Breakdown.SmoothFlow

namespace NavierStokesMaximal

private theorem restrictSymbolFlow {F₀ : Space → CSpace} {F : ℝ → Space → CSpace}
    {a b : ℝ} (hab : a ≤ b) (hF : IsSymbolFlow 3 F F₀ b) : IsSymbolFlow 3 F F₀ a := by
  refine ⟨isHsCurve_restrict le_rfl hab hF.1, isVarConstSymbol_restrict hab hF.2.1, ?_,
    hF.2.2.2⟩
  exact fun t ht => hF.2.2.1 t ⟨ht.1, ht.2.trans hab⟩

private theorem congrSymbolFlow {F₀ : Space → CSpace} {F G : ℝ → Space → CSpace}
    {a : ℝ} (ha : 0 ≤ a) (hG : IsSymbolFlow 3 G F₀ a) (heq : EqOn F G (Icc 0 a)) :
    IsSymbolFlow 3 F F₀ a := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha⟩
  refine ⟨isHsCurve_congr hG.1 (fun t ht => by rw [heq ht]), ?_, ?_, ?_⟩
  · intro t ht ξ
    calc
      F t ξ = G t ξ := congrFun (heq ht) ξ
      _ = _ := hG.2.1 t ht ξ
      _ = _ := by
        rw [heq h0]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        rw [heq (show s ∈ Icc 0 a from ⟨hs.1, hs.2.trans ht.2⟩)]
  · intro t ht
    rw [heq ht]
    exact hG.2.2.1 t ht
  · rw [heq h0]
    exact hG.2.2.2

private theorem startSymbolFlow {F₀ : Space → CSpace}
    (hMeas : AEStronglyMeasurable F₀ volume) (hSol : IsSolenoidalSymbol F₀)
    (hFinite : hsNormSq 3 F₀ < ⊤) : ∃ a > 0, ∃ F, IsSymbolFlow 3 F F₀ a := by
  obtain ⟨δ, hδ, hLocal⟩ := exists_local_varConst 3 le_rfl (hsNormSq 3 F₀).toReal
  obtain ⟨F, h0, hHs, hVar, hSol⟩ :=
    hLocal 0 F₀ hMeas hSol (le_of_eq (ENNReal.ofReal_toReal hFinite.ne).symm)
  exact ⟨δ, hδ, F, by simpa only [zero_add] using hHs, by simpa only [zero_add] using hVar,
    by simpa only [zero_add] using hSol, h0⟩

private theorem extendSymbolFlow {F₀ : Space → CSpace} {F : ℝ → Space → CSpace}
    {a : ℝ} (ha : 0 ≤ a) (hF : IsSymbolFlow 3 F F₀ a) :
    ∃ b > a, ∃ G, IsSymbolFlow 3 G F₀ b := by
  have haMem : a ∈ Icc 0 a := ⟨ha, le_rfl⟩
  obtain ⟨hMeas, hFinite⟩ := hF.1.1 a haMem
  obtain ⟨δ, hδ, hLocal⟩ := exists_local_varConst 3 le_rfl (hsNormSq 3 (F a)).toReal
  obtain ⟨G, hG0, hHs, hVar, hSol⟩ :=
    hLocal a (F a) hMeas (hF.2.2.1 a haMem) (le_of_eq (ENNReal.ofReal_toReal hFinite.ne).symm)
  have hEnd : a < a + δ := lt_add_of_pos_right a hδ
  refine ⟨a + δ, hEnd, fun t => if t ≤ a then F t else G t,
    isHsCurve_concat ha hEnd.le hF.1 hHs hG0,
    isVarConstSymbol_concat ha hEnd.le hF.1 hHs hF.2.1 hVar hG0, ?_, ?_⟩
  · intro t ht
    by_cases h : t ≤ a
    · simpa [h] using hF.2.2.1 t ⟨ht.1, h⟩
    · simpa [h] using hSol t ⟨(lt_of_not_ge h).le, ht.2⟩
  · simpa [ha] using hF.2.2.2

/-- Maximal lifespan for the unit-viscosity Fourier symbol. The quantity in
    the breakdown alternative is the homogeneous first Sobolev norm squared. -/
theorem symbolFlowDichotomy {F₀ : Space → CSpace}
    (hMeas : AEStronglyMeasurable F₀ volume) (hSol : IsSolenoidalSymbol F₀)
    (hFinite : hsNormSq 3 F₀ < ⊤) :
    ∃ F, (∀ t ≥ 0, IsSymbolFlow 3 F F₀ t) ∨
      ∃ a > 0, (∀ t ∈ Ico 0 a, IsSymbolFlow 3 F F₀ t) ∧
        (∀ G, ¬ IsSymbolFlow 3 G F₀ a) ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 a, ENNReal.ofReal M < homNormSq 1 (F t) := by
  simpa only [not_le] using
    (strongCurveDichotomy (fun t F => IsSymbolFlow 3 F F₀ t)
      (fun M f => homNormSq 1 f ≤ ENNReal.ofReal M)
      (fun _ hab hF => restrictSymbolFlow hab hF)
      (fun hF hG t ht => varConst_unique hF.1 hG.1 hF.2.1 hG.2.1
        hF.2.2.1 hG.2.2.1 (hF.2.2.2.trans hG.2.2.2.symm) t ht)
      (fun ha hG hEq => congrSymbolFlow ha hG hEq)
      (startSymbolFlow hMeas hSol hFinite) extendSymbolFlow
      (fun ha ⟨M, hM⟩ => exists_symbolFlow_of_homBound hMeas hSol hFinite ha hM))

end NavierStokesMaximal

#print axioms NavierStokesMaximal.symbolFlowDichotomy

namespace ClayNavierStokesRegularity

variable {u₀ : Space → Space}

theorem fourierDatum_hsNormSq_lt_top
    (hu₀ : NavierStokes.InitialVelocityConditionDecay u₀) (m : ℕ) :
    hsNormSq m (fourierDatum hu₀) < ⊤ :=
  fourierDatum_weightedL2 hu₀ m

theorem fourierDatum_isSolenoidal
    (hu₀ : NavierStokes.InitialVelocityConditionDecay u₀) :
    IsSolenoidalSymbol (fourierDatum hu₀) :=
  fun ξ => ⟨fourierDatum_transverse hu₀ ξ, fourierDatum_neg hu₀ ξ⟩

/-- The maximal Fourier-flow alternative for any admissible Clay initial datum. -/
theorem fourierDatum_symbolFlowDichotomy
    (hu₀ : NavierStokes.InitialVelocityConditionDecay u₀) :
    ∃ F, (∀ t ≥ 0, IsSymbolFlow 3 F (fourierDatum hu₀) t) ∨
      ∃ a > 0, (∀ t ∈ Ico 0 a, IsSymbolFlow 3 F (fourierDatum hu₀) t) ∧
        (∀ G, ¬ IsSymbolFlow 3 G (fourierDatum hu₀) a) ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 a, ENNReal.ofReal M < homNormSq 1 (F t) :=
  NavierStokesMaximal.symbolFlowDichotomy
    (fourierDatum hu₀).continuous.aestronglyMeasurable
    (fourierDatum_isSolenoidal hu₀) (fourierDatum_hsNormSq_lt_top hu₀ 3)

/-- Persistence and Fourier inversion give the classical equations and all
local spatial derivative bounds for the finite-lifespan symbol flow. -/
theorem clay_R3_local_solution_of_symbolFlow
    (hu₀ : NavierStokes.InitialVelocityConditionDecay u₀) {F : ℝ → Space → CSpace} {T : ℝ}
    (hT : 0 < T) (hFlow : ∀ b ∈ Ioo 0 T, IsSymbolFlow 3 F (fourierDatum hu₀) b) :
    let u := fun t => physField (F t)
    let p := fun t => physScalar (pressureSymbol (F t))
    (∀ x, ∀ t ∈ Ico 0 T, derivWithin (fun s => u s x) (Ici 0) t +
      fderiv ℝ (u t) x (u t x) = Δ (u t) x - gradient (p t) x) ∧
    (∀ x, ∀ t ∈ Ico 0 T, NavierStokes.divergence (u t) x = 0) ∧
    (∀ x, u 0 x = u₀ x) ∧
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => u z.2 z.1) (univ ×ˢ Ico 0 T) ∧
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => p z.2 z.1) (univ ×ˢ Ico 0 T) ∧
    ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (u t)) 2 volume ≤ ENNReal.ofReal C := by
  have hall (b : ℝ) (hb : b ∈ Ioo 0 T) (m : ℕ) : IsHsCurve m F 0 b :=
    isHsCurve_of_flow (hFlow b hb) (fourierDatum_hsNormSq_lt_top hu₀) m
  have hSol (b : ℝ) (hb : b ∈ Ioo 0 T) :
      IsSolutionOn b (fun t => physField (F t)) (fun t => physScalar (pressureSymbol (F t))) :=
    isSolutionOn_physField hb.1 (hall b hb) (hFlow b hb).2.1 (hFlow b hb).2.2.1
  have hInitial (x : Space) : physField (F 0) x = u₀ x := by
    have hHalf : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    rw [(hFlow (T / 2) hHalf).2.2.2]
    exact recover_datum hu₀ x
  obtain ⟨hEq, hDiv, hDatum, hU, hP⟩ :=
    ClayNavierStokesBridge.clay_R3_local_solution_of_initialIntervals hSol hInitial
  exact ⟨hEq, hDiv, hDatum, hU, hP, eLpNorm_iteratedFDeriv_physField_boundedBefore hT hall⟩

/-- A global symbol flow with bounded Fourier kinetic energy realizes a smooth
unit-viscosity solution in the original variables. -/
theorem clay_R3_solution_of_symbolFlow
    (hu₀ : NavierStokes.InitialVelocityConditionDecay u₀) {F : ℝ → Space → CSpace}
    (hFlow : ∀ T > 0, IsSymbolFlow 3 F (fourierDatum hu₀) T)
    (hE : ∃ C : ℝ, ∀ t ≥ 0, hsNormSq 0 (F t) ≤ ENNReal.ofReal C) :
    NavierStokes.NavierStokesExistenceAndSmoothnessRn 1 u₀ 0
      (fun x t => physField (F t) x) (fun x t => physScalar (pressureSymbol (F t)) x) := by
  have hall (T : ℝ) (hT : 0 < T) (m : ℕ) : IsHsCurve m F 0 T :=
    isHsCurve_of_flow (hFlow T hT) (fourierDatum_hsNormSq_lt_top hu₀) m
  refine ClayNavierStokesBridge.clay_R3_solution_of_initialIntervals
    (fun T hT => isSolutionOn_physField hT (hall T hT) (hFlow T hT).2.1
      (hFlow T hT).2.2.1) ?_ ?_
  · intro x
    rw [(hFlow 1 zero_lt_one).2.2.2]
    exact recover_datum hu₀ x
  · obtain ⟨C, hC⟩ := hE
    refine ⟨C, fun t ht => ?_⟩
    have hT : 0 < t + 1 := by linarith
    have hmem : t ∈ Icc 0 (t + 1) := ⟨ht, le_add_of_nonneg_right zero_le_one⟩
    obtain ⟨hm, hF₂⟩ := (hall (t + 1) hT 2).1 t hmem
    exact (integral_sq_physField_le hm ((hFlow (t + 1) hT).2.2.1 t hmem) hF₂).trans (hC t ht)

end ClayNavierStokesRegularity

#print axioms ClayNavierStokesRegularity.fourierDatum_symbolFlowDichotomy
#print axioms ClayNavierStokesRegularity.clay_R3_local_solution_of_symbolFlow
#print axioms ClayNavierStokesRegularity.clay_R3_solution_of_symbolFlow
