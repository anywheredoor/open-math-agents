import Breakdown.Uniqueness.Basic
import RegularitySliceIntegration
import RegularityEnergySpatialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory Set Filter Breakdown
open scoped ContDiff ENNReal Topology

noncomputable section

namespace ClayNavierStokesRegularity

/-- The kinetic energy decreases when the spatial velocity--time derivative
pairing is nonpositive and the velocity and derivative have uniform square norms. -/
theorem kineticEnergy_le_of_velocityPairing {a b : ℝ} (hab : a ≤ b)
    {u du : ℝ → Space → Space} {bound : ℝ}
    (hu_cont : ∀ x, ContinuousOn (fun t => u t x) (Icc a b))
    (hdu_cont : ∀ x, ContinuousOn (fun t => du t x) (Icc a b))
    (hderiv : ∀ x, ∀ t ∈ Ioo a b, HasDerivAt (fun s => u s x) (du t x) t)
    (hrate_meas : AEStronglyMeasurable (fun z : ℝ × Space => 2 * inner ℝ (u z.1 z.2) (du z.1 z.2))
      ((volume.restrict (Ioc a b)).prod volume))
    (hU : ∀ t ∈ Icc a b, MemLp (u t) 2 volume)
    (hDU : ∀ t ∈ Ioc a b, MemLp (du t) 2 volume)
    (hbound : ∀ t ∈ Ioc a b, (∫ x, ‖u t x‖ ^ 2 + ‖du t x‖ ^ 2) ≤ bound)
    (hsign : ∀ t ∈ Ioc a b, (∫ x, inner ℝ (u t x) (du t x)) ≤ 0) :
    (∫ x, ‖u b x‖ ^ 2) ≤ ∫ x, ‖u a x‖ ^ 2 := by
  let rate := fun (t : ℝ) (x : Space) => 2 * inner ℝ (u t x) (du t x)
  have hsize (t : ℝ) (x : Space) : ‖rate t x‖ ≤ ‖u t x‖ ^ 2 + ‖du t x‖ ^ 2 := by
    dsimp [rate]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hi : |inner ℝ (u t x) (du t x)| ≤ ‖u t x‖ * ‖du t x‖ :=
      norm_inner_le_norm (𝕜 := ℝ) _ _
    nlinarith [sq_nonneg (‖u t x‖ - ‖du t x‖)]
  have hspace (t : ℝ) (ht : t ∈ Ioc a b) :
      Integrable (fun x => ‖u t x‖ ^ 2 + ‖du t x‖ ^ 2) :=
    ((hU t (Ioc_subset_Icc_self ht)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      ((hDU t ht).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have iRate (t : ℝ) (ht : t ∈ Ioc a b) : Integrable (rate t) := by
    have hu := (hU t (Ioc_subset_Icc_self ht)).aestronglyMeasurable
    have hv := (hDU t ht).aestronglyMeasurable
    exact (hspace t ht).mono' ((hu.inner hv).const_mul _) (Filter.Eventually.of_forall (hsize t))
  have hRateBound (t : ℝ) (ht : t ∈ Ioc a b) : (∫ x, ‖rate t x‖) ≤ bound :=
    (integral_mono (iRate t ht).norm (hspace t ht) (hsize t)).trans (hbound t ht)
  have hprod : Integrable (Function.uncurry rate) ((volume.restrict (Ioc a b)).prod volume) :=
    integrable_uncurry_of_spatialIntegralBound hrate_meas iRate hRateBound
  refine integral_sliceEnergy_le_of_derivative hab (energy := fun t x => ‖u t x‖ ^ 2)
    (rate := rate) ?_ ?_ ?_ hprod ?_ ?_ ?_
  · intro x
    exact (hu_cont x).norm.pow 2
  · intro x t ht
    exact (hderiv x t ht).norm_sq
  · intro x
    exact (continuousOn_const.mul ((hu_cont x).inner (𝕜 := ℝ) (hdu_cont x))).intervalIntegrable_of_Icc hab
  · exact (hU a ⟨le_rfl, hab⟩).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  · exact (hU b ⟨hab, le_rfl⟩).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  · intro t ht
    change (∫ x, 2 * inner ℝ (u t x) (du t x)) ≤ 0
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hsign t ht)

/-- The time component of the derivative of the velocity on a closed solution slab. -/
def timeDerivativeOn (T : ℝ) (u : ℝ → Space → Space) (t : ℝ) (x : Space) : Space :=
  fderivWithin ℝ (Function.uncurry u) (Icc 0 T ×ˢ univ) (t,x) (1,0)

/-- The direct kinetic-energy inequality on a classical solution slab with
square-integrable spatial and temporal derivatives. -/
theorem kineticEnergy_le_initial_of_classicalSlab {T : ℝ} (hT : 0 < T)
    {u : ℝ → Space → Space} {p : ℝ → Space → ℝ} (hsol : IsSolutionOn T u p)
    {M bound : ℝ}
    (hBoundU : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M)
    (hu2 : ∀ t ∈ Icc 0 T, MemLp (u t) 2 volume)
    (hp2 : ∀ t ∈ Icc 0 T, MemLp (p t) 2 volume)
    (hdu2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      MemLp (fun x => fderiv ℝ (u t) x (unitVector i)) 2 volume)
    (hddu2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      MemLp (fun x => iteratedFDeriv ℝ 2 (u t) x ![unitVector i, unitVector i]) 2 volume)
    (hdp2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      MemLp (fun x => fderiv ℝ (p t) x (unitVector i)) 2 volume)
    (hdt2 : ∀ t ∈ Ioo 0 T, MemLp (timeDerivativeOn T u t) 2 volume)
    (hRateSquare : ∀ t ∈ Ioo 0 T,
      (∫ x, ‖u t x‖ ^ 2 + ‖timeDerivativeOn T u t x‖ ^ 2) ≤ bound)
    {b : ℝ} (hb0 : 0 ≤ b) (hbT : b < T) :
    (∫ x, ‖u b x‖ ^ 2) ≤ ∫ x, ‖u 0 x‖ ^ 2 := by
  let slab : Set (ℝ × Space) := Icc 0 T ×ˢ univ
  let du := timeDerivativeOn T u
  have hsmoothU : ContDiffOn ℝ ∞ (Function.uncurry u) slab := hsol.smooth_velocity
  have hsmoothP : ContDiffOn ℝ ∞ (Function.uncurry p) slab := hsol.smooth_pressure
  have hUnique : UniqueDiffOn ℝ slab := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hduCont : ContinuousOn (Function.uncurry du) slab :=
    (hsmoothU.continuousOn_fderivWithin hUnique (by simp)).clm_apply continuousOn_const
  have hTime (x : Space) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => u s x) (du t x) t := by
    have hAt :=
      ((hsmoothU (t,x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hNhds : slab ∈ 𝓝 (t,x) := prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
    exact (hAt.hasFDerivAt hNhds).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hsubset : Icc 0 b ⊆ Icc 0 T := fun _ ht => ⟨ht.1, ht.2.trans hbT.le⟩
  have hRate : ContinuousOn (fun z : ℝ × Space => 2 * inner ℝ (u z.1 z.2) (du z.1 z.2)) slab :=
    continuousOn_const.mul (hsmoothU.continuousOn.inner (𝕜 := ℝ) hduCont)
  have hRateMeas : AEStronglyMeasurable (fun z : ℝ × Space =>
      2 * inner ℝ (u z.1 z.2) (du z.1 z.2)) ((volume.restrict (Ioc 0 b)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hRate.mono (fun z hz => ⟨hsubset (Ioc_subset_Icc_self hz.1), hz.2⟩)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  refine kineticEnergy_le_of_velocityPairing hb0 (du := du) (bound := bound) ?_ ?_ ?_ hRateMeas
    (fun t ht => hu2 t (hsubset ht)) ?_ ?_ ?_
  · intro x
    exact hsmoothU.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hsubset ht, mem_univ _⟩)
  · intro x
    exact hduCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hsubset ht, mem_univ _⟩)
  · intro x t ht
    exact hTime x t ⟨ht.1, ht.2.trans hbT⟩
  · intro t ht
    exact hdt2 t ⟨ht.1, ht.2.trans_lt hbT⟩
  · intro t ht
    exact hRateSquare t ⟨ht.1, ht.2.trans_lt hbT⟩
  · intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt hbT⟩
    have htC := Ioo_subset_Icc_self htT
    have hsU : ContDiff ℝ ∞ (u t) := hsmoothU.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x => ⟨htC, mem_univ x⟩)
    have hsP : ContDiff ℝ ∞ (p t) := hsmoothP.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x => ⟨htC, mem_univ x⟩)
    have eqPressure : ∀ x, du t x = sumSecondPartialsAt (u t) x -
        gradientAt (p t) x - advectionAt (u t) x := by
      intro x
      have hh := hsol.momentum t htT x
      rw [(hTime x t htT).deriv] at hh
      exact eq_sub_of_add_eq hh
    simp_rw [eqPressure]
    exact classical_momentum_energy_nonpos hsU (hsP.of_le (by simp))
      (hsol.incompressible t htC) (hBoundU t htC) (hu2 t htC) (hp2 t htC)
      (hdu2 t htC) (hddu2 t htC) (hdp2 t htC)

/-- A monotone real kinetic energy supplies the nonnegative-integral bound
in the whole-space classical solution interface. -/
theorem hasBoundedEnergy_of_kinetic_le_initial {u : ℝ → Space → Space}
    (hu : ∀ t ≥ 0, MemLp (u t) 2 volume)
    (hkinetic : ∀ t ≥ 0, (∫ x, ‖u t x‖ ^ 2) ≤ ∫ x, ‖u 0 x‖ ^ 2) :
    HasBoundedEnergy u := by
  refine ⟨∫ x, ‖u 0 x‖ ^ 2, fun t ht => ?_⟩
  have hu2 := (hu t ht).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hu2 (Filter.Eventually.of_forall fun x => sq_nonneg ‖u t x‖)]
  exact ENNReal.ofReal_le_ofReal (hkinetic t ht)

#print axioms hasBoundedEnergy_of_kinetic_le_initial
#print axioms kineticEnergy_le_of_velocityPairing
#print axioms kineticEnergy_le_initial_of_classicalSlab

end ClayNavierStokesRegularity
