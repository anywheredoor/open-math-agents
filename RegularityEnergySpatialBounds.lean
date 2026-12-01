import RegularityClassicalPairings
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Breakdown
open scoped ContDiff ENNReal

noncomputable section

namespace ClayNavierStokesRegularity

private theorem integrable_inner_of_memLp_two {f g : Space → Space}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℝ (f x) (g x)) :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => norm_inner_le_norm _ _)

private theorem integrable_directional_mul {f g : Space → ℝ} {v : Space}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hF : MemLp f 2 volume) (hG : MemLp g 2 volume)
    (hDf : MemLp (fun x => fderiv ℝ f x v) 2 volume)
    (hDg : MemLp (fun x => fderiv ℝ g x v) 2 volume) :
    Integrable (fun x => fderiv ℝ (fun y => f y * g y) x v) := by
  have he : (fun x => fderiv ℝ (fun y => f y * g y) x v) =
      fun x => f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
    funext x
    have h := ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => f y * g y) x = _ at h
    rw [h]
    rfl
  rw [he]
  exact (hF.integrable_mul hDg).add (hG.integrable_mul hDf)

private theorem integrable_directional_inner {f g : Space → Space} {v : Space}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hF : MemLp f 2 volume) (hG : MemLp g 2 volume)
    (hDf : MemLp (fun x => fderiv ℝ f x v) 2 volume)
    (hDg : MemLp (fun x => fderiv ℝ g x v) 2 volume) :
    Integrable (fun x => fderiv ℝ (fun y => inner ℝ (f y) (g y)) x v) := by
  have he : (fun x => fderiv ℝ (fun y => inner ℝ (f y) (g y)) x v) =
      fun x => inner ℝ (f x) (fderiv ℝ g x v) + inner ℝ (fderiv ℝ f x v) (g x) :=
    funext fun x => fderiv_inner_apply ℝ (hf x) (hg x) v
  rw [he]
  exact (integrable_inner_of_memLp_two hF hDg).add (integrable_inner_of_memLp_two hDf hG)

private theorem memLp_coordinate {f : Space → Space} (hf : MemLp f 2 volume) (i : Fin 3) :
    MemLp (fun x => f x i) 2 volume :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp_memLp' hf

private theorem memLp_directional_coordinate {f : Space → Space} {v : Space} (hf : Differentiable ℝ f)
    (hfv : MemLp (fun x => fderiv ℝ f x v) 2 volume) (i : Fin 3) :
    MemLp (fun x => fderiv ℝ (fun y => f y i) x v) 2 volume := by
  have he : (fun x => fderiv ℝ (fun y => f y i) x v) = fun x => (fderiv ℝ f x v) i := by
    funext x
    have h := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => f y i) x = _ at h
    rw [h]
    rfl
  rw [he]
  exact memLp_coordinate hfv i

private theorem memLp_sqNorm {u : Space → Space} (hu : Continuous u)
    (hU : MemLp u 2 volume) {M : ℝ} (hb : ∀ x, ‖u x‖ ≤ M) :
    MemLp (fun x => ‖u x‖ ^ 2) 2 volume := by
  apply (hU.norm.const_mul M).mono' (hu.norm.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖(‖u x‖ ^ 2 : ℝ)‖ ≤ M * ‖u x‖
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private theorem memLp_directional_sqNorm {u : Space → Space} {v : Space}
    (hu : ContDiff ℝ 1 u) (hDu : MemLp (fun x => fderiv ℝ u x v) 2 volume)
    {M : ℝ} (hb : ∀ x, ‖u x‖ ≤ M) :
    MemLp (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x v) 2 volume := by
  have hs : ContDiff ℝ 1 (fun y => ‖u y‖ ^ 2) := ContDiff.norm_sq (𝕜 := ℝ) hu
  have hm : Continuous (fun x => fderiv ℝ (fun y => ‖u y‖ ^ 2) x v) :=
    (hs.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply (hDu.norm.const_mul (2*M)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    have h := ((hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq).fderiv
    rw [h]
    have hpoint : (2 • (innerSL ℝ (u x)).comp (fderiv ℝ u x)) v =
        2 * inner ℝ (u x) (fderiv ℝ u x v) := by
      simp [two_smul, innerSL_apply_apply, two_mul]
    rw [hpoint, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinner := (norm_inner_le_norm (𝕜 := ℝ) (u x) (fderiv ℝ u x v)).trans
      (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_assoc 2 M _).symm

/-- The three spatial momentum terms obey the classic energy signs on a
bounded smooth solenoidal slice with the stated square-integrable derivatives. -/
theorem classical_energy_spatialPairings {u : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ 1 p) (hdiv : ∀ x, divergenceAt u x = 0)
    {M : ℝ} (hb : ∀ x, ‖u x‖ ≤ M) (hU : MemLp u 2 volume) (hP : MemLp p 2 volume)
    (hDu : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ u x (unitVector i)) 2 volume)
    (hD2u : ∀ i : Fin 3, MemLp
      (fun x => iteratedFDeriv ℝ 2 u x ![unitVector i, unitVector i]) 2 volume)
    (hDp : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ p x (unitVector i)) 2 volume) :
    (∫ x, inner ℝ (u x) (advectionAt u x)) = 0 ∧
    (∫ x, inner ℝ (u x) (gradientAt p x)) = 0 ∧
    (∫ x, inner ℝ (u x) (sumSecondPartialsAt u x)) ≤ 0 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hF := hu1.differentiable one_ne_zero
  have hQ := memLp_sqNorm hu.continuous hU hb
  have hQdiff := (ContDiff.norm_sq (𝕜 := ℝ) hu1).differentiable one_ne_zero
  have hcoord (i : Fin 3) : Differentiable ℝ (fun x => u x i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiable.comp hF
  have hfirst : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := ∞) (by simp)
  have hDir (i : Fin 3) : Differentiable ℝ (fun x => fderiv ℝ u x (unitVector i)) :=
    (hfirst.clm_apply contDiff_const).differentiable (by simp)
  have hSecond (i : Fin 3) :
      MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ u y (unitVector i)) x (unitVector i)) 2 volume := by
    convert hD2u i using 1
    ext x
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply
      (hfirst.differentiable (by simp) x) (differentiableAt_const _)]
    simp
  refine ⟨integral_advection_pairing_eq_zero hu1 hdiv ?_ ?_,
    integral_pressure_pairing_eq_zero hu1 hp hdiv ?_ ?_,
    integral_diffusion_pairing_le_zero hu ?_ ?_ ?_⟩
  · intro i
    exact (memLp_coordinate hU i).integrable_mul hQ
  · intro i
    exact integrable_directional_mul (hcoord i) hQdiff (memLp_coordinate hU i) hQ
      (memLp_directional_coordinate hF (hDu i) i) (memLp_directional_sqNorm hu1 (hDu i) hb)
  · intro i
    exact hP.integrable_mul (memLp_coordinate hU i)
  · intro i
    exact integrable_directional_mul (hp.differentiable one_ne_zero) (hcoord i)
      hP (memLp_coordinate hU i) (hDp i) (memLp_directional_coordinate hF (hDu i) i)
  · intro i
    exact integrable_inner_of_memLp_two hU (hDu i)
  · intro i
    exact integrable_directional_inner hF (hDir i) hU (hDu i) (hDu i) (hSecond i)
  · intro i
    exact (hDu i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

/-- The space-integrated kinetic-energy derivative has the correct sign for
the three physical momentum terms. -/
theorem classical_momentum_energy_nonpos {u : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ 1 p) (hdiv : ∀ x, divergenceAt u x = 0)
    {M : ℝ} (hb : ∀ x, ‖u x‖ ≤ M) (hU : MemLp u 2 volume) (hP : MemLp p 2 volume)
    (hDu : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ u x (unitVector i)) 2 volume)
    (hD2u : ∀ i : Fin 3, MemLp
      (fun x => iteratedFDeriv ℝ 2 u x ![unitVector i, unitVector i]) 2 volume)
    (hDp : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ p x (unitVector i)) 2 volume) :
    (∫ x, inner ℝ (u x)
      (sumSecondPartialsAt u x - gradientAt p x - advectionAt u x)) ≤ 0 := by
  have hLap : MemLp (sumSecondPartialsAt u) 2 volume := by
    change MemLp (fun x => ∑ i : Fin 3, iteratedFDeriv ℝ 2 u x ![unitVector i, unitVector i]) 2 volume
    exact memLp_finsetSum Finset.univ (fun i _ => hD2u i)
  have iLap := integrable_inner_of_memLp_two hU hLap
  have iPressure : Integrable (fun x => inner ℝ (u x) (gradientAt p x)) := by
    have he (x : Space) : inner ℝ (u x) (gradientAt p x) =
        ∑ i : Fin 3, (u x) i * fderiv ℝ p x (unitVector i) := by
      rw [real_inner_comm (gradientAt p x) (u x), gradientAt, sum_inner]
      simp [inner_smul_left, unitVector, EuclideanSpace.inner_single_left, mul_comm]
    simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => (memLp_coordinate hU i).integrable_mul (hDp i))
  have iAdvection : Integrable (fun x => inner ℝ (u x) (advectionAt u x)) := by
    have he (x : Space) : inner ℝ (u x) (advectionAt u x) =
        ∑ i : Fin 3, (u x) i * inner ℝ (u x) (fderiv ℝ u x (unitVector i)) := by
      have hCoords : (∑ i : Fin 3, (u x) i • unitVector i) = u x := by
        simpa [unitVector] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u x)
      have hAdv : advectionAt u x = ∑ i : Fin 3, (u x) i • fderiv ℝ u x (unitVector i) := by
        unfold advectionAt
        conv_lhs => rw [← hCoords]
        simp [map_sum, map_smul]
      rw [hAdv, inner_sum]
      simp [real_inner_smul_right]
    simp_rw [he]
    refine integrable_finsetSum _ (fun i _ => ?_)
    exact (integrable_inner_of_memLp_two hU (hDu i)).bdd_mul
      (memLp_coordinate hU i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (PiLp.norm_apply_le (u x) i).trans (hb x))
  obtain ⟨hAdv, hPres, hDiff⟩ := classical_energy_spatialPairings hu hp hdiv hb hU hP hDu hD2u hDp
  simp_rw [inner_sub_right]
  have iDifference : Integrable (fun x =>
      inner ℝ (u x) (sumSecondPartialsAt u x) - inner ℝ (u x) (gradientAt p x)) := iLap.sub iPressure
  rw [integral_sub iDifference iAdvection, integral_sub iLap iPressure,
    hPres, hAdv, sub_zero, sub_zero]
  exact hDiff

#print axioms classical_momentum_energy_nonpos

#print axioms classical_energy_spatialPairings

end ClayNavierStokesRegularity
