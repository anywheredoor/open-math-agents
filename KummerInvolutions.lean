import Mathlib

namespace BSD.KummerInvolutions

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An affine lift of a linear involution squares to the identity exactly when
its translation is in the minus eigenspace. -/
theorem affine_square_iff (A : M →ₗ[R] M) (hA : ∀ x, A (A x) = x) (v : M) :
    (∀ x, A (A x + v) + v = x) ↔ A v + v = 0 := by
  constructor
  · intro h
    simpa using h 0
  · intro h x
    rw [map_add, hA, add_assoc, h, add_zero]

/-- When two is invertible, an affine lift of a linear involution has a fixed
point exactly when the affine lift is an involution. -/
theorem affine_fixed_iff_square (half : R) (hhalf : half + half = 1)
    (A : M →ₗ[R] M) (hA : ∀ x, A (A x) = x) (v : M) :
    (∃ x, A x + v = x) ↔ ∀ x, A (A x + v) + v = x := by
  rw [affine_square_iff A hA]
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg (fun z => A z) hx
    rw [map_add, hA] at h
    calc
      A v + v = (x + A v) + v - x := by abel
      _ = A x + v - x := by rw [h]
      _ = 0 := by rw [hx, sub_self]
  · intro h
    have hAv : A v = -v := eq_neg_of_add_eq_zero_left h
    have hv : half • v + half • v = v := by rw [← add_smul, hhalf, one_smul]
    refine ⟨half • v, ?_⟩
    calc
      A (half • v) + v = -(half • v) + v := by rw [map_smul, hAv, smul_neg]
      _ = -(half • v) + (half • v + half • v) := by rw [hv]
      _ = half • v := by abel

/-- Over a real coset, the fiber of the semilinear square and the fiber for
fixed points have the same size. The decomposition uses the positive and
negative eigenspaces of conjugation. -/
def squareFiberEquiv (b q : R) (hq : q * (1 + b) = 1) (wPlus wMinus : M) :
    {v : M × M // (1 + b) • v.1 = wPlus ∧ (1 - b) • v.2 = wMinus} ≃
      {x : M // (1 - b * b) • x = wMinus} := by
  have hq' : (1 + b) * q = 1 := by simpa [mul_comm] using hq
  have hFactor : 1 - b * b = (1 - b) * (1 + b) := by ring
  refine {
    toFun := fun v => ⟨q • v.val.2, ?_⟩
    invFun := fun x => ⟨(q • wPlus, (1 + b) • x.val), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · calc
      (1 - b * b) • (q • v.val.2) = (1 - b) • v.val.2 := by
        rw [hFactor, smul_smul, mul_assoc, hq', mul_one]
      _ = wMinus := v.property.2
  · constructor
    · change (1 + b) • (q • wPlus) = wPlus
      rw [smul_smul, hq', one_smul]
    · change (1 - b) • ((1 + b) • x.val) = wMinus
      rw [smul_smul, ← hFactor]
      exact x.property
  · intro v
    apply Subtype.ext
    apply Prod.ext
    · change q • wPlus = v.val.1
      calc
        q • wPlus = q • ((1 + b) • v.val.1) := congrArg (q • ·) v.property.1.symm
        _ = v.val.1 := by rw [smul_smul, hq, one_smul]
    · change (1 + b) • (q • v.val.2) = v.val.2
      rw [smul_smul, hq', one_smul]
  · intro x
    apply Subtype.ext
    change q • ((1 + b) • x.val) = x.val
    rw [smul_smul, hq, one_smul]

/-- The commutator with a linear complex conjugation doubles the
parameter of an elementary unipotent, with a negative sign. -/
theorem upper_conjugation_commutator (x : R) :
    let c : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]
    let u : R → Matrix (Fin 2) (Fin 2) R := fun t => !![1, t; 0, 1]
    c * u x * c * u (-x) = u (-(2 * x)) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private abbrev Gaussian11 := ZMod 11 × ZMod 11

private def gaussNorm (u : Gaussian11) : ZMod 11 := u.1 ^ 2 + u.2 ^ 2

private def conjugateMultiply (u v : Gaussian11) : Gaussian11 :=
  (u.1 * v.1 + u.2 * v.2, u.2 * v.1 - u.1 * v.2)

theorem conjugate_multiply_square (u v : Gaussian11) :
    conjugateMultiply u (conjugateMultiply u v) = (gaussNorm u * v.1, gaussNorm u * v.2) := by
  apply Prod.ext <;> simp only [conjugateMultiply, gaussNorm] <;> ring

theorem gaussian11_norm_one_count :
    (Finset.univ.filter fun u : Gaussian11 => gaussNorm u = 1).card = 12 := by
  decide

set_option maxRecDepth 4096 in
theorem gaussian11_minus_eigenspace_count (u : Gaussian11) : gaussNorm u = 1 →
    (Finset.univ.filter fun v : Gaussian11 => conjugateMultiply u v = (-v.1, -v.2)).card = 11 := by
  revert u
  decide

private abbrev Gaussian3 := ZMod 3 × ZMod 3
private abbrev Affine3 := Gaussian3 × Gaussian3

private def add3 (a b : Gaussian3) : Gaussian3 := (a.1 + b.1, a.2 + b.2)
private def mul3 (a b : Gaussian3) : Gaussian3 :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def conj3 (a : Gaussian3) : Gaussian3 := (a.1, -a.2)

private abbrev unitMultiplier3 (h : Affine3) : Prop := h.2 ≠ (0, 0)

private def semilinearSquare3 (h : Affine3) : Affine3 :=
  (add3 h.1 (mul3 h.2 (conj3 h.1)), mul3 h.2 (conj3 h.2))

private abbrev fixesRealCoset3 (x h : Affine3) : Prop :=
  x.2.2 = 0 ∧ (mul3 (conj3 h.2) (add3 x.1 (mul3 (x.2.1 - 1, x.2.2) h.1))).2 = 0

set_option maxRecDepth 4096 in
/-- At auxiliary level three the square-root count equals the fixed-coset count.
Each real coset is represented by six elements of the affine group. -/
theorem gaussian3_square_distribution (x : Affine3) (hx : unitMultiplier3 x) :
    6 * (Finset.univ.filter (fun h => unitMultiplier3 h ∧ semilinearSquare3 h = x)).card =
      (Finset.univ.filter (fun h => unitMultiplier3 h ∧ fixesRealCoset3 x h)).card := by
  revert x
  decide

end BSD.KummerInvolutions

#print axioms BSD.KummerInvolutions.affine_fixed_iff_square
#print axioms BSD.KummerInvolutions.squareFiberEquiv
#print axioms BSD.KummerInvolutions.upper_conjugation_commutator
#print axioms BSD.KummerInvolutions.conjugate_multiply_square
#print axioms BSD.KummerInvolutions.gaussian11_norm_one_count
#print axioms BSD.KummerInvolutions.gaussian11_minus_eigenspace_count
#print axioms BSD.KummerInvolutions.gaussian3_square_distribution
