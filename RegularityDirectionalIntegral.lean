import Breakdown.Uniqueness.FundSolDefs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set Breakdown
open scoped ENNReal ContDiff

noncomputable section

namespace ClayNavierStokesRegularity

/-- Integrating a smooth integrable directional derivative gives zero when the
function itself is integrable. Translation invariance gives the result without a
pointwise decay assumption on either function. -/
theorem integral_directionalDerivative_eq_zero {f : Space → ℝ} (v : Space)
    (hf : ContDiff ℝ 1 f) (hfi : Integrable f)
    (hgi : Integrable (fun x => fderiv ℝ f x v)) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  let g := fun x => fderiv ℝ f x v
  let m : Measure ℝ := volume.restrict (Ioc 0 1)
  let H := fun (t : ℝ) (x : Space) => g (x + t • v)
  have hg : Continuous g := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hH : Continuous (Function.uncurry H) := hg.comp
    (continuous_snd.add (continuous_fst.smul continuous_const))
  have hprod : Integrable (Function.uncurry H) (m.prod volume) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun t =>
        (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable hgi
    · have he : (fun t => ∫ x, ‖H t x‖) = fun _ => ∫ x, ‖g x‖ := by
        funext t
        exact integral_add_right_eq_self (fun x => ‖g x‖) (t • v)
      change Integrable (fun t => ∫ x, ‖H t x‖) m
      rw [he]
      exact integrable_const _
  have hline (x : Space) : (∫ t, H t x ∂m) = f (x + v) - f x := by
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • v)) (H t x) t := by
      have hdir : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hdir)
    have hi : IntervalIntegrable (fun t : ℝ => H t x) volume 0 1 :=
      (hg.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
    rw [intervalIntegral.integral_of_le zero_le_one] at he
    simpa [m] using he
  calc
    (∫ x, fderiv ℝ f x v) = ∫ t, (∫ x, H t x) ∂m := by
      have he (t : ℝ) : (∫ x, H t x) = ∫ x, g x := integral_add_right_eq_self g (t • v)
      simp_rw [he]
      simp [m, Measure.real_def, g]
    _ = ∫ x, ∫ t, H t x ∂m := integral_integral_swap hprod
    _ = ∫ x, f (x + v) - f x := integral_congr_ae (Filter.Eventually.of_forall hline)
    _ = 0 := by
      have hshift : Integrable (fun x => f (x + v)) :=
        (measurePreserving_add_right volume v).integrable_comp_of_integrable hfi
      rw [integral_sub hshift hfi, integral_add_right_eq_self, sub_self]

#print axioms integral_directionalDerivative_eq_zero

end ClayNavierStokesRegularity
