import FormalConjectures.Millennium.NavierStokes
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Rapidly decreasing initial data for the whole-space regularity problem. -/

open scoped ContDiff SchwartzMap

namespace ClayNavierStokesRegularity

/-- The datum in the whole-space Clay statement is a Schwartz vector field. -/
def schwartzDatum {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : NavierStokes.InitialVelocityConditionDecay u₀) :
    𝓢(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) where
  toFun := u₀
  smooth' := h.smooth
  decay' k n := by
    obtain ⟨C, hC⟩ := h.decay n (k : ℝ)
    refine ⟨C, fun x => ?_⟩
    have hden : 0 < (1 + ‖x‖) ^ k := by positivity
    have hnorm : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    have hbound : ‖iteratedFDeriv ℝ n u₀ x‖ * (1 + ‖x‖) ^ k ≤ C :=
      (le_div_iff₀ hden).mp (by simpa only [Real.rpow_natCast] using hC x)
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u₀ x‖ ≤
          (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n u₀ x‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ ≤ C := by simpa only [mul_comm] using hbound

#print axioms schwartzDatum

end ClayNavierStokesRegularity
