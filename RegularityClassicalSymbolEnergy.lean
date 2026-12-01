import RegularityKineticBalance
import RegularitySymbolDerivatives
import RegularityPressureFromSymbol
import RegularitySymbolTimeBounds
import Breakdown.Uniqueness.RegPhys
import Breakdown.Uniqueness.RegBounds
import Breakdown.Uniqueness.Restrict

/-! Whole-space classical kinetic energy for the physical Fourier reconstruction. -/

open MeasureTheory Set Filter Breakdown Breakdown.SmoothFlow Breakdown.Freq
open scoped ContDiff ENNReal Topology

noncomputable section

namespace ClayNavierStokesRegularity

private theorem physical_directional_memLp {f : Space → CSpace}
    (hm : AEStronglyMeasurable f volume) (hf : ∀ k, hsNormSq k f < ⊤)
    (hs : ContDiff ℝ ∞ (physField f)) (m : ℕ) (v : Fin m → Space) :
    MemLp (fun x => iteratedFDeriv ℝ m (physField f) x v) 2 volume := by
  have hc := (contDiff_infty.mp hs m).continuous_iteratedFDeriv'
  have hI : MemLp (iteratedFDeriv ℝ m (physField f)) 2 volume := by
    refine ⟨hc.aestronglyMeasurable, (eLpNorm_iteratedFDeriv_physField_le hm hf m).trans_lt ?_⟩
    exact ENNReal.sum_lt_top.2 fun _ _ =>
      ENNReal.mul_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf m).ne)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space) Space v).comp_memLp' hI

private theorem hasDerivAt_slab_timeDerivative {T t : ℝ} {u : ℝ → Space → Space}
    (hU : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (x : Space) :
    HasDerivAt (fun s => u s x) (timeDerivativeOn T u t x) t := by
  let slab : Set (ℝ × Space) := Icc 0 T ×ˢ univ
  have hAt := ((hU (t,x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hNhds : slab ∈ 𝓝 (t,x) := prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  exact (hAt.hasFDerivAt hNhds).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem memLp_directional_pressure_of_gradient {p : Space → ℝ}
    (h : MemLp (gradientAt p) 2 volume) (i : Fin 3) :
    MemLp (fun x => fderiv ℝ p x (unitVector i)) 2 volume := by
  have hcoord := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp_memLp' h
  refine hcoord.ae_eq (ae_of_all _ fun x => ?_)
  change gradientAt p x i = fderiv ℝ p x (unitVector i)
  exact Internal.sum_smul_unitVector_apply _ _

set_option maxHeartbeats 300000 in
/-- The physical reconstruction of a classical symbol flow obeys the kinetic-energy
inequality by direct integration of its momentum equation. -/
theorem kineticEnergy_le_initial_of_symbolCurve {T b : ℝ} (hT : 0 < T)
    {F : ℝ → Space → CSpace} (hF : ∀ m, IsHsCurve m F 0 T)
    (hd : IsVarConstSymbol F 0 T) (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t))
    (hb0 : 0 ≤ b) (hbT : b < T) :
    (∫ x, ‖physField (F b) x‖ ^ 2) ≤ ∫ x, ‖physField (F 0) x‖ ^ 2 := by
  let u := fun t => physField (F t)
  let p := fun t => physScalar (pressureSymbol (F t))
  have hsol : IsSolutionOn T u p := isSolutionOn_physField hT hF hd hs
  obtain ⟨M, hM⟩ := gradientBoundedOn_physField (hF 4)
  obtain ⟨C₀, hC₀, hb₀⟩ := hsCurve_bound (hF 0)
  obtain ⟨C₁, hC₁⟩ := physField_timeDerivSymbol_square_boundedOn hF
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) :=
    physField_square_le_hsNormSq_zero ((hF 0).1 t ht).1 (fun m => ((hF m).1 t ht).2)
  have hP (t : ℝ) (ht : t ∈ Icc 0 T) :=
    memLp_physPressure_and_gradient (fun k => memLp_weight_of_curve hF ht k)
      (Internal.RegEmbed.memLp_self ((hF 0).1 t ht).1 (fun m => ((hF m).1 t ht).2)) (hs t ht)
  have hdiff (t : ℝ) (ht : t ∈ Ioo 0 T) : timeDerivativeOn T u t = physField (timeDerivSymbol (F t)) := by
    funext x
    exact (hasDerivAt_slab_timeDerivative (T := T) (u := u) hsol.smooth_velocity ht x).unique
      (hasDerivAt_physField_curve hT hF hd hs ht x)
  have hSmooth (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (u t) :=
    IsSolutionOn.contDiff_velocity (u := u) (p := p) hsol ht
  refine kineticEnergy_le_initial_of_classicalSlab (u := u) (p := p) hT hsol (M := M) (bound := C₀.toReal + C₁)
    (fun t ht x => (hM t ht x).1) (fun t ht => (hU t ht).1) (fun t ht => (hP t ht).1)
    ?_ ?_ ?_ ?_ ?_ hb0 hbT
  · intro t ht i
    change MemLp (fun x => fderiv ℝ (physField (F t)) x (unitVector i)) 2 volume
    simpa only [iteratedFDeriv_one_apply] using physical_directional_memLp (f := F t)
      ((hF 0).1 t ht).1 (fun m => ((hF m).1 t ht).2) (hSmooth t ht) 1 (fun _ => unitVector i)
  · intro t ht i
    exact physical_directional_memLp (f := F t) ((hF 0).1 t ht).1 (fun m => ((hF m).1 t ht).2)
      (hSmooth t ht) 2 ![unitVector i, unitVector i]
  · exact fun t ht i => memLp_directional_pressure_of_gradient (p := p t) (hP t ht).2 i
  · intro t ht
    rw [hdiff t ht]
    exact (hC₁ t (Ioo_subset_Icc_self ht)).1
  · intro t ht
    rw [hdiff t ht]
    have htc := Ioo_subset_Icc_self ht
    rw [integral_add ((hU t htc).1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((hC₁ t htc).1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
    exact add_le_add ((hU t htc).2.trans (ENNReal.toReal_mono hC₀ (hb₀ t htc))) (hC₁ t htc).2

#print axioms kineticEnergy_le_initial_of_symbolCurve

end ClayNavierStokesRegularity
