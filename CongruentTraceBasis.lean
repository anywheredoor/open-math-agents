import Mathlib

namespace BSD.CongruentTraceBasis

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

private def residueRows : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![1, 6, 12, 8;
      1, 2, 2, 9;
      9, 8, 12, 5;
      11, 4, 4, 1]

theorem four_direction_residue_determinant : residueRows.det = 1 := by
  rw [Matrix.det_apply]
  decide

/-- Every choice of lifts of the four directions gives a bijection at every
    prime-power level. The four direction vectors are the columns of the lift. -/
theorem four_direction_bijection
    (A : Matrix (Fin 4) (Fin 4) ℤ_[13])
    (hA : A.map (PadicInt.toZMod : ℤ_[13] →+* ZMod 13) = residueRows.transpose)
    (r : ℕ) :
    Function.Bijective (A.map (PadicInt.toZModPow r)).mulVec := by
  have hd : (PadicInt.toZMod : ℤ_[13] →+* ZMod 13) A.det = 1 := by
    rw [RingHom.map_det]
    change (A.map (PadicInt.toZMod : ℤ_[13] →+* ZMod 13)).det = 1
    rw [hA, Matrix.det_transpose, four_direction_residue_determinant]
  have hu : IsUnit A.det := by
    by_contra h
    have hm : A.det ∈ IsLocalRing.maximalIdeal ℤ_[13] := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hd] at hm
    exact one_ne_zero hm
  let f : ℤ_[13] →+* ZMod (13 ^ r) := PadicInt.toZModPow r
  let B := A.map f
  have hB : IsUnit B.det := by
    change IsUnit (f.mapMatrix A).det
    rw [← f.map_det]
    exact hu.map f
  change Function.Bijective B.mulVec
  constructor
  · apply Function.LeftInverse.injective (g := fun x => B⁻¹.mulVec x)
    intro x
    change B⁻¹.mulVec (B.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
  · intro x
    refine ⟨B⁻¹.mulVec x, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]

end BSD.CongruentTraceBasis
