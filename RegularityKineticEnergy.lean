import Breakdown.Uniqueness.EnergyDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Breakdown
open scoped ENNReal Topology

noncomputable section

namespace ClayNavierStokesRegularity

private theorem cutoffEnergy_tendsto {v : Space → Space} (hv : Continuous v)
    (hi : Integrable (fun x => ‖v x‖ ^ 2) volume) :
    Tendsto (fun r : ℝ => cutoffEnergy r v) atTop (𝓝 ((1 / 2) * ∫ x, ‖v x‖ ^ 2)) := by
  unfold cutoffEnergy
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖v x‖ ^ 2) ?_ ?_ hi ?_)
  · exact Eventually.of_forall fun r => by
      have hφ : Continuous (radialCutoff r) :=
        Real.smoothTransition.continuous.comp
          (continuous_const.sub (continuous_norm.div_const r))
      exact ((hφ.pow 4).mul (hv.norm.pow 2)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro r
    apply ae_of_all
    intro x
    change ‖(radialCutoff r x ^ 4) * ‖v x‖ ^ 2‖ ≤ ‖v x‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
  · apply ae_of_all
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with r hr
    have hrp : 0 < r := one_pos.trans_le ((le_max_left _ _).trans hr)
    have hrx : ‖x‖ / r ≤ 1 := (div_le_one hrp).2 ((le_max_right _ _).trans hr)
    have hφ : radialCutoff r x = 1 := by
      unfold radialCutoff
      exact Real.smoothTransition.one_of_one_le (by linarith)
    simp [cutoffPow, hφ]

/-- An upper bound on the derivative of cutoff energy with error proportional to
the inverse cutoff radius proves monotonicity from the initial slice. -/
theorem kineticEnergy_le_initial_of_cutoffDerivative {T : ℝ} {u : ℝ → Space → Space}
    (hE : EnergyBoundedOn T u) (hu : ∀ t ∈ Icc 0 T, Continuous (u t))
    (hcont : ∀ r ≥ 1, ContinuousOn (fun s => cutoffEnergy r (u s)) (Icc 0 T))
    {K : ℝ} (hder : ∀ r ≥ 1, ∀ s ∈ Ioo 0 T, ∃ d ≤ K / r,
      HasDerivAt (fun t => cutoffEnergy r (u t)) d s) :
    ∀ t ∈ Icc 0 T, (∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (‖u 0 x‖ ^ 2) := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hi : ∀ s ∈ Icc 0 T, Integrable (fun x => ‖u s x‖ ^ 2) volume := by
    obtain ⟨A, hA⟩ := hE
    intro s hs
    refine ⟨((hu s hs).norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg ‖u s x‖)]
    exact (hA s hs).trans_lt ENNReal.ofReal_lt_top
  have hc : ∀ r ≥ 1, cutoffEnergy r (u t) ≤ cutoffEnergy r (u 0) + K / r * t := by
    intro r hr
    let g := fun s : ℝ => cutoffEnergy r (u s)
    have hanti : AntitoneOn (fun s => g s - K / r * s) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (f' := fun s => deriv g s - K / r)
        ((hcont r hr).sub (continuous_const.mul continuous_id).continuousOn) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, _, hd⟩ := hder r hr s hs
        exact ((hd.sub ((hasDerivAt_id s).const_mul (K / r))).congr_deriv
          (by rw [hd.deriv]; simp)).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, hd'⟩ := hder r hr s hs
        show deriv (fun s => cutoffEnergy r (u s)) s - K / r ≤ 0
        rw [hd'.deriv]
        exact sub_nonpos.mpr hd
    have h := hanti h0 ht ht.1
    dsimp [g] at h
    linarith
  have htend : Tendsto (fun r : ℝ => K / r * t) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ => K / r) atTop
      (𝓝 0)).mul_const t
  have hlimit := le_of_tendsto_of_tendsto (cutoffEnergy_tendsto (hu t ht) (hi t ht))
    ((cutoffEnergy_tendsto (hu 0 h0) (hi 0 h0)).add htend)
    ((eventually_ge_atTop (1 : ℝ)).mono hc)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi t ht) (ae_of_all _ fun x => sq_nonneg ‖u t x‖),
    ← ofReal_integral_eq_lintegral_ofReal (hi 0 h0) (ae_of_all _ fun x => sq_nonneg ‖u 0 x‖)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

#print axioms kineticEnergy_le_initial_of_cutoffDerivative

end ClayNavierStokesRegularity
