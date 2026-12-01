import FormalConjectures.Millennium.NavierStokes
import Breakdown.Defs
import RegularityTimeBoundary

/-! # Connecting the Alpöge–Buckmaster breakdown conclusions to the Clay statements -/

open scoped ContDiff Laplacian
open Filter InnerProductSpace MeasureTheory Set

namespace ClayNavierStokesBridge

open Breakdown

private theorem divergence_eq (v : Space → Space) (x : Space) :
    NavierStokes.divergence v x = divergenceAt v x := by
  rw [NavierStokes.divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [divergenceAt, unitVector, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem laplacian_eq (v : Space → Space) (x : Space) :
    Δ v x = sumSecondPartialsAt v x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [sumSecondPartialsAt, unitVector, EuclideanSpace.basisFun_apply]

private theorem gradient_eq (p : Space → ℝ) (x : Space) :
    gradient p x = gradientAt p x := by
  classical
  calc
    gradient p x = ∑ i, ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) i, gradient p x⟫_ℝ •
        (EuclideanSpace.basisFun (Fin 3) ℝ) i :=
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' _).symm
    _ = gradientAt p x := by
      simp [gradientAt, unitVector, EuclideanSpace.basisFun_apply]

private theorem compactDatum_decay {u₀ : Space → Space} (hs : ContDiff ℝ ∞ u₀)
    (hc : HasCompactSupport u₀) (hd : ∀ x, divergenceAt u₀ x = 0) :
    NavierStokes.InitialVelocityConditionDecay u₀ := by
  refine ⟨⟨fun x => by rw [divergence_eq]; exact hd x, hs⟩, ?_⟩
  intro m K
  let weight : Space → ℝ := fun x => (1 + ‖x‖) ^ K
  let normDerivative : Space → ℝ := fun x => ‖iteratedFDeriv ℝ m u₀ x‖
  have hweight : Continuous weight := by
    apply (continuous_const.add continuous_norm).rpow_const
    exact fun x => Or.inl (by positivity : 0 < 1 + ‖x‖).ne'
  have hcont : Continuous normDerivative := (hs.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hcompact : HasCompactSupport normDerivative := (hc.iteratedFDeriv m).norm
  obtain ⟨x₀, hx₀⟩ := (hcont.mul hweight).exists_forall_ge_of_hasCompactSupport
    hcompact.mul_right
  refine ⟨normDerivative x₀ * weight x₀, fun x => (le_div_iff₀ ?_).2 (hx₀ x)⟩
  exact Real.rpow_pos_of_pos (by positivity) K

private theorem timeFirstSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Space → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => w z.2 z.1) (Ici 0 ×ˢ univ) := by
  change ContDiffOn ℝ ∞ ((↿w) ∘ Prod.swap) (Ici 0 ×ˢ univ)
  apply hw.comp
  · exact (contDiff_snd.prodMk contDiff_fst).contDiffOn
  · intro z hz
    exact ⟨mem_univ _, hz.1⟩

private theorem smoothSolution_of_clay {ν : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ 0 u p) :
    IsSmoothSolution ν u₀ (fun t x => u x t) (fun t x => p x t) where
  smooth_velocity := timeFirstSmooth h.velocity_smooth
  smooth_pressure := timeFirstSmooth h.pressure_smooth
  initial := h.initial_condition
  momentum t ht x := by
    have hm := h.navier_stokes x t ht.le
    simpa [derivWithin_of_mem_nhds (Ici_mem_nhds ht), advectionAt, laplacian_eq,
      gradient_eq] using hm
  incompressible t ht x := (divergence_eq (u · t) x) ▸ h.div_free x t ht.le

private theorem spaceFirstSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → Space → F} {times : Set ℝ}
    (hw : ContDiffOn ℝ ∞ (fun z : ℝ × Space => w z.1 z.2) (times ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => w z.2 z.1) (univ ×ˢ times) := by
  change ContDiffOn ℝ ∞ ((fun z : ℝ × Space => w z.1 z.2) ∘ Prod.swap) (univ ×ˢ times)
  apply hw.comp
  · exact (contDiff_snd.prodMk contDiff_fst).contDiffOn
  · intro z hz
    exact ⟨hz.2, mem_univ _⟩

/-- A time-first classical solution with a uniform kinetic energy bound supplies the
exact whole-space Clay solution, including the right derivative at the initial time. -/
theorem clay_R3_solution_of_smoothSolution {ν : ℝ} {u₀ : Space → Space}
    {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (h : IsSmoothSolution ν u₀ u p)
    (hE : ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C) :
    NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 (fun x t => u t x) (fun x t => p t x) := by
  have hsmooth : ∀ t ≥ 0, Continuous (u t) := by
    intro t ht
    exact continuousOn_univ.mp (h.smooth_velocity.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x _ => ⟨ht, mem_univ x⟩)
  obtain ⟨C, hC⟩ := hE
  have hnn (t : ℝ) : 0 ≤ᵐ[volume] fun x => ‖u t x‖ ^ 2 :=
    Eventually.of_forall fun x => sq_nonneg ‖u t x‖
  have hint (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x => ‖u t x‖ ^ 2) :=
    ⟨((hsmooth t ht).norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hnn t)).2 ((hC t ht).trans_lt ENNReal.ofReal_lt_top)⟩
  refine
    { navier_stokes := ?_
      div_free := ?_
      initial_condition := h.initial
      velocity_smooth := spaceFirstSmooth h.smooth_velocity
      pressure_smooth := spaceFirstSmooth h.smooth_pressure
      integrable := fun t ht => ((memLp_two_iff_integrable_sq_norm
        ((hsmooth t ht).aestronglyMeasurable)).2 (hint t ht)).norm
      globally_bounded_energy := ⟨max C 0 + 1, ?_⟩ }
  · intro x t ht
    simpa [advectionAt, laplacian_eq, gradient_eq] using
      NavierStokesTimeBoundary.momentum_nonnegative h x t ht
  · intro x t ht
    rw [divergence_eq]
    exact NavierStokesTimeBoundary.divergence_nonnegative h x t ht
  · intro t ht
    rw [integral_eq_lintegral_of_nonneg_ae (hnn t) (hint t ht).aestronglyMeasurable]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC t ht)
    rw [ENNReal.toReal_ofReal'] at hle
    exact hle.trans_lt (lt_add_one _)

#print axioms clay_R3_solution_of_smoothSolution

/-- A compatible unit-viscosity evolution on every finite initial interval yields
the Clay global solution once the kinetic energy is uniformly bounded. -/
theorem clay_R3_solution_of_initialIntervals {u₀ : Space → Space}
    {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (h : ∀ T > 0, IsSolutionOn T u p) (hu₀ : ∀ x, u 0 x = u₀ x)
    (hE : HasBoundedEnergy u) :
    NavierStokes.NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 (fun x t => u t x) (fun x t => p t x) :=
  clay_R3_solution_of_smoothSolution
    (NavierStokesTimeBoundary.smoothSolution_of_initialIntervals h hu₀) hE

#print axioms clay_R3_solution_of_initialIntervals

/-- The finite-lifespan equation in the space-first coordinates used by the
whole-space Clay reduction. -/
theorem clay_R3_local_solution_of_initialIntervals {a : ℝ} {u₀ : Space → Space}
    {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (h : ∀ T ∈ Ioo 0 a, IsSolutionOn T u p) (hu₀ : ∀ x, u 0 x = u₀ x) :
    (∀ x, ∀ t ∈ Ico 0 a, derivWithin (fun s => u s x) (Ici 0) t +
      fderiv ℝ (u t) x (u t x) = Δ (u t) x - gradient (p t) x) ∧
    (∀ x, ∀ t ∈ Ico 0 a, NavierStokes.divergence (u t) x = 0) ∧
    (∀ x, u 0 x = u₀ x) ∧
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => u z.2 z.1) (univ ×ˢ Ico 0 a) ∧
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => p z.2 z.1) (univ ×ˢ Ico 0 a) := by
  have hinterval (t : ℝ) (ht : t ∈ Ico 0 a) : ∃ T ∈ Ioo 0 a, t ∈ Ico 0 T := by
    have ht0 := ht.1
    have hta := ht.2
    exact ⟨(t + a) / 2, ⟨by linarith, by linarith⟩, ht0, by linarith⟩
  refine ⟨?_, ?_, hu₀, ?_, ?_⟩
  · intro x t ht
    obtain ⟨T, hT, htT⟩ := hinterval t ht
    simpa only [advectionAt, laplacian_eq, gradient_eq] using
      NavierStokesTimeBoundary.momentum_on_initialInterval hT.1 (h T hT) x htT
  · intro x t ht
    obtain ⟨T, hT, htT⟩ := hinterval t ht
    rw [divergence_eq]
    exact (h T hT).incompressible t ⟨htT.1, htT.2.le⟩ x
  · exact spaceFirstSmooth (NavierStokesTimeBoundary.smoothOnInitialIco_of_initialIntervals
      fun T hT => (h T hT).smooth_velocity)
  · exact spaceFirstSmooth (NavierStokesTimeBoundary.smoothOnInitialIco_of_initialIntervals
      fun T hT => (h T hT).smooth_pressure)

#print axioms clay_R3_local_solution_of_initialIntervals

private theorem unforced_R3_counterexample (h : BreakdownOnSpace) (ν : ℝ) (hν : 0 < ν) :
    ∃ u₀ : Space → Space, NavierStokes.InitialVelocityConditionDecay u₀ ∧
      ¬ ∃ u p, NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 u p := by
  obtain ⟨u₀, hs, hc, hd, hnone⟩ := h ν hν
  refine ⟨u₀, compactDatum_decay hs hc hd, ?_⟩
  rintro ⟨u, p, hu⟩
  obtain ⟨E, hE⟩ := hu.globally_bounded_energy
  refine hnone ⟨fun t x => u x t, fun t x => p x t,
    smoothSolution_of_clay hu.toNavierStokesExistenceAndSmoothness, E, ?_⟩
  intro t ht
  rw [← ofReal_integral_eq_lintegral_ofReal (hu.integrable t ht).integrable_sq
    (Eventually.of_forall fun x => sq_nonneg ‖u x t‖)]
  exact ENNReal.ofReal_le_ofReal (hE t ht).le

private theorem unforced_periodic_counterexample (h : BreakdownOnTorus) (ν : ℝ) (hν : 0 < ν) :
    ∃ u₀ : Space → Space, NavierStokes.InitialVelocityConditionPeriodic u₀ ∧
      ¬ ∃ u p, NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 u p := by
  obtain ⟨u₀, hs, hp, hd, hnone⟩ := h ν hν
  have hdatum : NavierStokes.InitialVelocityConditionPeriodic u₀ :=
    ⟨⟨fun x => by rw [divergence_eq]; exact hd x, hs⟩, fun x i => hp i x⟩
  refine ⟨u₀, hdatum, ?_⟩
  rintro ⟨u, p, hu⟩
  exact hnone ⟨fun t x => u x t, fun t x => p x t,
    smoothSolution_of_clay hu.toNavierStokesExistenceAndSmoothness,
    fun t ht i x => hu.isOnePeriodic_velocity t ht x i⟩

/-- The authors' whole-space breakdown conclusion refutes the exact desk statement (A). -/
theorem refutes_R3 (h : BreakdownOnSpace) :
    ¬ (type_of% @NavierStokes.navier_stokes_existence_and_smoothness_R3) := by
  intro regularity
  obtain ⟨u₀, h₀, hnone⟩ := unforced_R3_counterexample h 1 zero_lt_one
  exact hnone (regularity 1 zero_lt_one u₀ h₀)

/-- The authors' torus breakdown conclusion refutes the exact Clay statement (B). -/
theorem refutes_periodic (h : BreakdownOnTorus) :
    ¬ (type_of% @NavierStokes.navier_stokes_existence_and_smoothness_periodic) := by
  intro regularity
  obtain ⟨u₀, h₀, hnone⟩ := unforced_periodic_counterexample h 1 zero_lt_one
  exact hnone (regularity 1 zero_lt_one u₀ h₀)

/-- An unforced whole-space counterexample meets Clay alternative (C) with force zero. -/
theorem proves_R3_breakdown (h : BreakdownOnSpace) :
    type_of% @NavierStokes.navier_stokes_breakdown_R3 := by
  intro ν hν
  obtain ⟨u₀, h₀, hnone⟩ := unforced_R3_counterexample h ν hν
  refine ⟨u₀, 0, h₀, ⟨⟨contDiffOn_const⟩, ?_⟩, hnone⟩
  intro m K
  exact ⟨0, fun x t _ => by
    change ‖iteratedFDerivWithin ℝ m (fun _ : Space × ℝ => (0 : Space)) _ (x, t)‖ ≤ _
    simp⟩

/-- An unforced periodic counterexample meets Clay alternative (D) with force zero. -/
theorem proves_periodic_breakdown (h : BreakdownOnTorus) :
    type_of% @NavierStokes.navier_stokes_breakdown_periodic := by
  intro ν hν
  obtain ⟨u₀, h₀, hnone⟩ := unforced_periodic_counterexample h ν hν
  refine ⟨u₀, 0, h₀, ⟨⟨contDiffOn_const⟩, fun _ _ _ _ => rfl, ?_⟩, hnone⟩
  intro m K
  exact ⟨0, fun x t _ => by
    change ‖iteratedFDerivWithin ℝ m (fun _ : Space × ℝ => (0 : Space)) _ (x, t)‖ ≤ _
    simp⟩

#print axioms refutes_R3
#print axioms refutes_periodic
#print axioms proves_R3_breakdown
#print axioms proves_periodic_breakdown

end ClayNavierStokesBridge
