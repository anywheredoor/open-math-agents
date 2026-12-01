import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

open scoped ENNReal BigOperators
open MeasureTheory

namespace ClayNavierStokesRegularity

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The norm used in the desk's spatial derivative hypothesis can be bounded by the sum
of its coordinate evaluations. These evaluations take values in the Euclidean space
to which the vector-valued Plancherel theorem applies. -/
theorem multilinearNorm_le_sum_coordinateNorms {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Space) Space) :
    ‖A‖ ≤ ∑ j : Fin m → Fin 3, ‖A (fun i => e (j i))‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro v
  have hexpand (i : Fin m) : v i = ∑ k : Fin 3, (v i) k • e k := by
    simpa only [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v i)).symm
  have hsum : A v = ∑ j : Fin m → Fin 3, A (fun i => (v i) (j i) • e (j i)) := by
    have hv : v = fun i => ∑ k : Fin 3, (v i) k • e k := funext hexpand
    conv_lhs => rw [hv]
    exact A.toMultilinearMap.map_sum (fun i k => (v i) k • e k)
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [show A (fun i => (v i) (j i) • e (j i)) =
    (∏ i : Fin m, (v i) (j i)) • A (fun i => e (j i)) from
      A.toMultilinearMap.map_smul_univ (fun i => (v i) (j i)) (fun i => e (j i)),
    norm_smul, mul_comm, Real.norm_eq_abs, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => abs_nonneg _) ?_) (norm_nonneg _)
  intro i _
  have h := abs_real_inner_le_norm (e (j i)) (v i)
  have he : ‖e (j i)‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one (j i)
  rwa [EuclideanSpace.basisFun_inner, he, one_mul] at h

private theorem eLpNorm_le_sum_of_norm_le {α ι G H : Type*} [Fintype ι]
    [MeasurableSpace α] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {μ : Measure α} {D : α → G} {v : ι → α → H}
    (hv : ∀ i, AEStronglyMeasurable (v i) μ) (hD : ∀ x, ‖D x‖ ≤ ∑ i, ‖v i x‖) :
    eLpNorm D 2 μ ≤ ∑ i, eLpNorm (v i) 2 μ := by
  classical
  let g (i : ι) (x : α) : ℝ := ‖v i x‖
  calc
    eLpNorm D 2 μ ≤ eLpNorm (∑ i, g i) 2 μ := by
      refine eLpNorm_mono_real fun x => ?_
      simpa only [Finset.sum_apply, g] using hD x
    _ ≤ ∑ i, eLpNorm (g i) 2 μ := eLpNorm_sum_le (s := Finset.univ)
      (f := g) (fun i _ => (hv i).norm) (by norm_num)
    _ = ∑ i, eLpNorm (v i) 2 μ := by simp only [g, eLpNorm_norm]

/-- A finite family of coordinate bounds yields the multilinear L² bound. -/
theorem eLpNorm_multilinear_le_sum_coordinateNorms {m : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure α}
    {D : α → ContinuousMultilinearMap ℝ (fun _ : Fin m => Space) Space}
    (hD : ∀ j : Fin m → Fin 3, AEStronglyMeasurable (fun x => D x (fun i => e (j i))) μ) :
    eLpNorm D 2 μ ≤ ∑ j : Fin m → Fin 3, eLpNorm (fun x => D x (fun i => e (j i))) 2 μ := by
  exact eLpNorm_le_sum_of_norm_le (v := fun (j : Fin m → Fin 3) x => D x (fun i => e (j i)))
    hD (fun x => multilinearNorm_le_sum_coordinateNorms (D x))

#print axioms multilinearNorm_le_sum_coordinateNorms
#print axioms eLpNorm_multilinear_le_sum_coordinateNorms

end ClayNavierStokesRegularity
