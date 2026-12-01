import RegularityDirectionalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory Breakdown
open scoped ContDiff

noncomputable section

namespace ClayNavierStokesRegularity

private theorem space_sum_coords (x : Space) :
    (∑ i : Fin 3, x i • unitVector i) = x := by
  simpa [unitVector] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

private theorem advection_coords (u : Space → Space) (x : Space) :
    advectionAt u x = ∑ i : Fin 3, u x i • fderiv ℝ u x (unitVector i) := by
  unfold advectionAt
  conv_lhs => rw [← space_sum_coords (u x)]
  simp [map_sum, map_smul]

/-- The convection pairing vanishes if its coordinate energy fluxes and
their diagonal partial derivatives are integrable. -/
theorem integral_advection_pairing_eq_zero {u : Space → Space}
    (hu : ContDiff ℝ 1 u) (hdiv : ∀ x, divergenceAt u x = 0)
    (hflux : ∀ i : Fin 3, Integrable (fun x => u x i * ‖u x‖ ^ 2))
    (hderiv : ∀ i : Fin 3, Integrable
      (fun x => fderiv ℝ (fun y => u y i * ‖u y‖ ^ 2) x (unitVector i))) :
    (∫ x, inner ℝ (u x) (advectionAt u x)) = 0 := by
  let flux := fun (i : Fin 3) (x : Space) => u x i * ‖u x‖ ^ 2
  have hcont (i : Fin 3) : ContDiff ℝ 1 (flux i) := by
    have hc : ContDiff ℝ 1 (fun x => u x i) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hu
    exact hc.mul (ContDiff.norm_sq (𝕜 := ℝ) hu)
  have hd (x : Space) (i : Fin 3) :
      fderiv ℝ (flux i) x (unitVector i) =
        2 * (u x i * inner ℝ (u x) (fderiv ℝ u x (unitVector i))) +
          ‖u x‖ ^ 2 * (fderiv ℝ u x (unitVector i)) i := by
    have hx := (hu.differentiable one_ne_zero x).hasFDerivAt
    have hc := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hx
    have he := (hc.mul hx.norm_sq).fderiv
    change fderiv ℝ (flux i) x = _ at he
    rw [he]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      two_smul, smul_eq_mul, innerSL_apply_apply]
    change (u x i) * (inner ℝ (u x) (fderiv ℝ u x (unitVector i)) +
      inner ℝ (u x) (fderiv ℝ u x (unitVector i))) +
      ‖u x‖ ^ 2 * (fderiv ℝ u x (unitVector i)) i = _
    ring
  have hp (x : Space) :
      (∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) =
        2 * inner ℝ (u x) (advectionAt u x) := by
    simp_rw [hd]
    have hw : (∑ i : Fin 3, ‖u x‖ ^ 2 * (fderiv ℝ u x (unitVector i)) i) = 0 := by
      rw [← Finset.mul_sum]
      change ‖u x‖ ^ 2 * divergenceAt u x = 0
      rw [hdiv, mul_zero]
    rw [Finset.sum_add_distrib, hw, add_zero, ← Finset.mul_sum, advection_coords, inner_sum]
    simp [real_inner_smul_right]
  have hzero : (∫ x, ∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hderiv i)]
    have h_each (i : Fin 3) : (∫ x, fderiv ℝ (flux i) x (unitVector i)) = 0 :=
      integral_directionalDerivative_eq_zero _ (hcont i) (hflux i) (hderiv i)
    apply Finset.sum_eq_zero
    intro i _
    exact h_each i
  simp_rw [hp, integral_const_mul] at hzero
  linarith

/-- The pressure pairing vanishes under integrable coordinate pressure fluxes. -/
theorem integral_pressure_pairing_eq_zero {u : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p) (hdiv : ∀ x, divergenceAt u x = 0)
    (hflux : ∀ i : Fin 3, Integrable (fun x => p x * u x i))
    (hderiv : ∀ i : Fin 3, Integrable
      (fun x => fderiv ℝ (fun y => p y * u y i) x (unitVector i))) :
    (∫ x, inner ℝ (u x) (gradientAt p x)) = 0 := by
  let flux := fun (i : Fin 3) (x : Space) => p x * u x i
  have hcont (i : Fin 3) : ContDiff ℝ 1 (flux i) := hp.mul
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hu)
  have hd (x : Space) (i : Fin 3) :
      fderiv ℝ (flux i) x (unitVector i) =
        p x * (fderiv ℝ u x (unitVector i)) i + u x i * fderiv ℝ p x (unitVector i) := by
    have hx := (hu.differentiable one_ne_zero x).hasFDerivAt
    have hpx := (hp.differentiable one_ne_zero x).hasFDerivAt
    have hc := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hx
    have he := (hpx.mul hc).fderiv
    change fderiv ℝ (flux i) x = _ at he
    rw [he]
    rfl
  have hsum (x : Space) :
      (∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) =
        inner ℝ (u x) (gradientAt p x) := by
    have hw : (∑ i : Fin 3, p x * (fderiv ℝ u x (unitVector i)) i) = 0 := by
      rw [← Finset.mul_sum]
      change p x * divergenceAt u x = 0
      rw [hdiv, mul_zero]
    simp_rw [hd]
    rw [Finset.sum_add_distrib, hw, zero_add, real_inner_comm (gradientAt p x) (u x), gradientAt, sum_inner]
    simp [unitVector, inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  have hzero : (∫ x, ∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hderiv i)]
    apply Finset.sum_eq_zero
    intro i _
    exact integral_directionalDerivative_eq_zero _ (hcont i) (hflux i) (hderiv i)
  simpa only [hsum] using hzero

/-- Diffusion pairs to nonpositive energy when the coordinate viscous fluxes
and their derivatives are integrable. -/
theorem integral_diffusion_pairing_le_zero {u : Space → Space}
    (hu : ContDiff ℝ ∞ u)
    (hflux : ∀ i : Fin 3, Integrable
      (fun x => inner ℝ (u x) (fderiv ℝ u x (unitVector i))))
    (hderiv : ∀ i : Fin 3, Integrable
      (fun x => fderiv ℝ (fun y => inner ℝ (u y) (fderiv ℝ u y (unitVector i))) x
        (unitVector i)))
    (hgrad : ∀ i : Fin 3, Integrable (fun x => ‖fderiv ℝ u x (unitVector i)‖ ^ 2)) :
    (∫ x, inner ℝ (u x) (sumSecondPartialsAt u x)) ≤ 0 := by
  let flux := fun (i : Fin 3) (x : Space) => inner ℝ (u x) (fderiv ℝ u x (unitVector i))
  have hfirst : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := ∞) (by simp)
  have hgrad_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (unitVector i)) :=
    hfirst.clm_apply contDiff_const
  have hcont (i : Fin 3) : ContDiff ℝ 1 (flux i) :=
    (hu.inner ℝ (hgrad_smooth i)).of_le (by simp)
  have hd (x : Space) (i : Fin 3) :
      fderiv ℝ (flux i) x (unitVector i) =
        ‖fderiv ℝ u x (unitVector i)‖ ^ 2 +
          inner ℝ (u x) (iteratedFDeriv ℝ 2 u x ![unitVector i, unitVector i]) := by
    have hsecond : fderiv ℝ (fun y => fderiv ℝ u y (unitVector i)) x (unitVector i) =
        iteratedFDeriv ℝ 2 u x ![unitVector i, unitVector i] := by
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply
        (hfirst.differentiable (by simp) x) (differentiableAt_const _)]
      simp
    change fderiv ℝ (fun y => inner ℝ (u y) (fderiv ℝ u y (unitVector i))) x (unitVector i) = _
    rw [fderiv_inner_apply ℝ (hu.differentiable (by simp) x)
      ((hgrad_smooth i).differentiable (by simp) x), hsecond, real_inner_self_eq_norm_sq]
    ring
  let dissipation := fun x : Space => ∑ i : Fin 3, ‖fderiv ℝ u x (unitVector i)‖ ^ 2
  have hsum (x : Space) :
      (∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) =
        dissipation x + inner ℝ (u x) (sumSecondPartialsAt u x) := by
    simp_rw [hd]
    rw [Finset.sum_add_distrib, sumSecondPartialsAt, inner_sum]
  have hD : Integrable dissipation := integrable_finsetSum _ (fun i _ => hgrad i)
  have hderiv_sum : Integrable (fun x => ∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) :=
    integrable_finsetSum _ (fun i _ => hderiv i)
  have hpair : Integrable (fun x => inner ℝ (u x) (sumSecondPartialsAt u x)) := by
    convert hderiv_sum.sub hD using 1
    ext x
    simp [hsum]
  have hzero : (∫ x, ∑ i : Fin 3, fderiv ℝ (flux i) x (unitVector i)) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hderiv i)]
    apply Finset.sum_eq_zero
    intro i _
    exact integral_directionalDerivative_eq_zero _ (hcont i) (hflux i) (hderiv i)
  simp_rw [hsum] at hzero
  rw [integral_add hD hpair] at hzero
  have hd_nonneg : (0 : ℝ) ≤ ∫ x, dissipation x :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  linarith

#print axioms integral_diffusion_pairing_le_zero
#print axioms integral_advection_pairing_eq_zero
#print axioms integral_pressure_pairing_eq_zero

end ClayNavierStokesRegularity
