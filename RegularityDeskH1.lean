import RegularityClassicalSymbolEnergy
import RegularitySymbolMaximal
import RegularityVelocityContinuation

/-! The classical lifespan and bounded-energy alternative for the whole-space desk. -/

open Set MeasureTheory Breakdown Breakdown.Freq Breakdown.SmoothFlow
open scoped ENNReal ContDiff Laplacian

noncomputable section

namespace ClayNavierStokesRegularity

/-- The whole-space classical alternative used by the viscosity-one desk reduction. -/
theorem clay_R3_classical_alternative {u₀ : Space → Space}
    (hu₀ : NavierStokes.InitialVelocityConditionDecay u₀) :
    (∃ u p, NavierStokes.NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 u p) ∨
    ∃ T > 0, ∃ (u : Space → ℝ → Space) (p : Space → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (u x ·) (Ici 0) t + fderiv ℝ (u · t) x (u x t) =
          Δ (u · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, NavierStokes.divergence (u · t) x = 0) ∧
        (∀ x, u x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (u · t)) 2 volume ≤ ENNReal.ofReal C) ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖u x t‖ := by
  obtain ⟨F, hGlobal | ⟨T, hT, hFlow, _, hHom⟩⟩ := fourierDatum_symbolFlowDichotomy hu₀
  · let u := fun t => physField (F t)
    let p := fun t => physScalar (pressureSymbol (F t))
    have hLocal (b : ℝ) (hb : 0 < b) : IsSolutionOn b u p :=
      isSolutionOn_physField hb
        (isHsCurve_of_flow (hGlobal b hb.le) (fourierDatum_hsNormSq_lt_top hu₀))
        (hGlobal b hb.le).2.1 (hGlobal b hb.le).2.2.1
    have hSquare (t : ℝ) (ht : 0 ≤ t) : MemLp (u t) 2 volume := by
      have hb : 0 ≤ t + 1 := by linarith
      have hF := isHsCurve_of_flow (hGlobal (t + 1) hb) (fourierDatum_hsNormSq_lt_top hu₀)
      have htc : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
      exact (physField_square_le_hsNormSq_zero ((hF 0).1 t htc).1
        (fun m => ((hF m).1 t htc).2)).1
    have hKinetic (t : ℝ) (ht : 0 ≤ t) : (∫ x, ‖u t x‖ ^ 2) ≤ ∫ x, ‖u 0 x‖ ^ 2 := by
      have hb : 0 < t + 1 := by linarith
      have h := hGlobal (t + 1) hb.le
      exact kineticEnergy_le_initial_of_symbolCurve hb
        (isHsCurve_of_flow h (fourierDatum_hsNormSq_lt_top hu₀)) h.2.1 h.2.2.1 ht (by linarith)
    have hInit (x : Space) : u 0 x = u₀ x := by
      change physField (F 0) x = u₀ x
      rw [(hGlobal 1 zero_le_one).2.2.2]
      exact recover_datum hu₀ x
    exact Or.inl ⟨fun x t => u t x, fun x t => p t x,
      ClayNavierStokesBridge.clay_R3_solution_of_initialIntervals hLocal hInit
        (hasBoundedEnergy_of_kinetic_le_initial hSquare hKinetic)⟩
  · have hFlowOpen (b : ℝ) (hb : b ∈ Ioo 0 T) := hFlow b ⟨hb.1.le, hb.2⟩
    refine Or.inr ⟨T, hT, fun x t => physField (F t) x, fun x t => physScalar (pressureSymbol (F t)) x,
      clay_R3_local_solution_of_symbolFlow hu₀ hT hFlowOpen, ?_⟩
    intro M
    by_contra! hU
    obtain ⟨C, hC⟩ := homNormSq_one_bounded_of_symbolFlow_sup_velocity (F := F) hT
      (fourierDatum_hsNormSq_lt_top hu₀) hFlowOpen M (fun t ht x => hU x t ht)
    obtain ⟨t, ht, hLarge⟩ := hHom C
    exact (not_lt_of_ge (hC t ht)) hLarge

#print axioms clay_R3_classical_alternative

end ClayNavierStokesRegularity
