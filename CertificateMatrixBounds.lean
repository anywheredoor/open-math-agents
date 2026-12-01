import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Sufficient interval bounds for real matrices in the cell certificate -/

open Matrix

namespace ClayNavierStokesBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row bounds on a left inverse residual certify the `IsUnit` condition on a frame matrix. -/
theorem matrix_isUnit_of_residual_bounds (preconditioner frame radius : Matrix ι ι ℝ)
    (enclosure : ∀ i j, ‖(1 - preconditioner * frame) i j‖ ≤ radius i j)
    (row_lt : ∀ i, ∑ j, radius i j < 1) : IsUnit frame := by
  let fitted := preconditioner * frame
  have hdet : fitted.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have offDiag : ∑ j ∈ Finset.univ.erase i, ‖fitted i j‖ ≤
        ∑ j ∈ Finset.univ.erase i, radius i j := by
      apply Finset.sum_le_sum
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1.symm
      simpa [fitted, Matrix.sub_apply, Matrix.one_apply_ne hne] using enclosure i j
    have diagonal : 1 - ‖fitted i i‖ ≤ radius i i := by
      have bound := enclosure i i
      have triangle := norm_sub_norm_le (1 : ℝ) (fitted i i)
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at bound
      simpa only [norm_one] using triangle.trans bound
    have hrow := row_lt i
    rw [← Finset.sum_erase_add _ (fun j => radius i j) (Finset.mem_univ i)] at hrow
    linarith
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  exact hdet (by simp [fitted, Matrix.det_mul, hzero])

/-- Entry enclosures for a frame can be propagated through a fixed preconditioner. -/
theorem matrix_isUnit_of_entry_enclosures (preconditioner frame center width : Matrix ι ι ℝ)
    (enclosure : ∀ i j, ‖frame i j - center i j‖ ≤ width i j)
    (row_lt : ∀ i, ∑ j, (‖(1 - preconditioner * center) i j‖ +
      ∑ k, ‖preconditioner i k‖ * width k j) < 1) : IsUnit frame := by
  refine matrix_isUnit_of_residual_bounds preconditioner frame
    (fun i j => ‖(1 - preconditioner * center) i j‖ +
      ∑ k, ‖preconditioner i k‖ * width k j) ?_ row_lt
  intro i j
  have split : (1 - preconditioner * frame) i j =
      (1 - preconditioner * center) i j + (preconditioner * (center - frame)) i j := by
    rw [Matrix.mul_sub]
    simp only [Matrix.sub_apply]
    ring
  rw [split]
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  simp only [norm_mul, Matrix.sub_apply]
  exact mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using enclosure k j) (norm_nonneg _)

/-- Lower diagonal bounds and upper absolute off-diagonal bounds certify a real quadratic form. -/
theorem matrix_posSemidef_of_row_bounds (form radius : Matrix ι ι ℝ) (diagonalLower : ι → ℝ)
    (hermitian : form.IsHermitian) (diag : ∀ i, diagonalLower i ≤ form i i)
    (offDiag : ∀ i j, i ≠ j → ‖form i j‖ ≤ radius i j)
    (row_le : ∀ i, ∑ j ∈ Finset.univ.erase i, radius i j ≤ diagonalLower i) :
    form.PosSemidef := by
  apply hermitian.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  change 0 ≤ hermitian.eigenvalues i
  have eigenvalue : Module.End.HasEigenvalue (form.toLin') (hermitian.eigenvalues i) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
        (x := ⇑(hermitian.eigenvectorBasis i))
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [Matrix.toLin'_apply]
      exact hermitian.mulVec_eigenvectorBasis i
    · exact (WithLp.ofLp_eq_zero 2).ne.2 (hermitian.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball eigenvalue
  rw [mem_closedBall_iff_norm', Real.norm_eq_abs] at hj
  have hrow : ∑ k ∈ Finset.univ.erase j, ‖form j k‖ ≤ diagonalLower j :=
    (Finset.sum_le_sum fun k hk => offDiag j k (Finset.mem_erase.mp hk).1.symm).trans (row_le j)
  have hdiff := (le_abs_self (form j j - hermitian.eigenvalues i)).trans hj
  linarith [diag j]

#print axioms matrix_isUnit_of_residual_bounds
#print axioms matrix_isUnit_of_entry_enclosures
#print axioms matrix_posSemidef_of_row_bounds

end ClayNavierStokesBridge
