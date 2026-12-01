import Breakdown.Uniqueness.FundSolDefs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set Filter Breakdown
open scoped ENNReal

noncomputable section

namespace ClayNavierStokesRegularity

/-- A translate-reflected autocorrelation is bounded by the square norm. -/
theorem integral_autocorrelation_le {E : Type*} [NormedAddCommGroup E]
    {f : Space → E} (hf : MemLp f 2 volume) (ξ : Space) :
    (∫ η, ‖f η‖ * ‖f (ξ - η)‖) ≤ ∫ η, ‖f η‖ ^ 2 := by
  have hshift : MemLp (fun η => f (ξ - η)) 2 volume :=
    hf.comp_measurePreserving ((volume : Measure Space).measurePreserving_sub_left ξ)
  have hf2 : Integrable (fun η => ‖f η‖ ^ 2) :=
    hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hs2 : Integrable (fun η => ‖f (ξ - η)‖ ^ 2) :=
    hshift.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hi : Integrable (fun η => ‖f η‖ * ‖f (ξ - η)‖) :=
    hf.norm.integrable_mul hshift.norm
  calc
    _ ≤ ∫ η, (1/2 : ℝ) * (‖f η‖ ^ 2 + ‖f (ξ - η)‖ ^ 2) := by
      apply integral_mono hi ((hf2.add hs2).const_mul _)
      intro η
      change ‖f η‖ * ‖f (ξ - η)‖ ≤ (1/2 : ℝ) * (‖f η‖ ^ 2 + ‖f (ξ - η)‖ ^ 2)
      nlinarith [sq_nonneg (‖f η‖ - ‖f (ξ - η)‖)]
    _ = _ := by
      rw [integral_const_mul, integral_add hf2 hs2,
        integral_sub_left_eq_self (fun η => ‖f η‖ ^ 2) volume ξ]
      ring

/-- A uniform magnitude bound and a square-weighted first moment imply a
weighted square moment. This is used to handle a pressure symbol and its gradient. -/
theorem weighted_memLp_two_of_norm_bound {f : Space → ℂ} {w : Space → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f volume) (hw : AEStronglyMeasurable w volume)
    (hM : ∀ᵐ x ∂(volume : Measure Space), ‖f x‖ ≤ M)
    (hW : Integrable (fun x => w x ^ 2 * ‖f x‖)) :
    MemLp (fun x => (w x : ℂ) * f x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x => (w x : ℂ) * f x) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw).mul hf
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hW.const_mul M).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs (w x), sq_abs]
  calc
    w x ^ 2 * ‖f x‖ ^ 2 ≤ w x ^ 2 * (M * ‖f x‖) := by
      have he : ‖f x‖ ^ 2 ≤ M * ‖f x‖ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = M * (w x ^ 2 * ‖f x‖) := by ring

#print axioms integral_autocorrelation_le
#print axioms weighted_memLp_two_of_norm_bound

end ClayNavierStokesRegularity
