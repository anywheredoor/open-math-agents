import Mathlib

/-! Residue calculations for the rank-five ordinary Selmer height pencil. -/

namespace BSD.CongruentSmallCompanionPencil

open scoped Matrix

private def height13 : Matrix (Fin 4) (Fin 4) (ZMod 169) :=
  !![108, 134, 112, 114; 134, 48, 73, 102; 112, 73, 51, 155; 114, 102, 155, 86]

private def height29 : Matrix (Fin 4) (Fin 4) (ZMod 841) :=
  !![315, 75, 553, 185; 75, 731, 241, 515; 553, 241, 759, 101; 185, 515, 101, 168]

theorem height_determinants : height13.det = 57 ∧ height29.det = 49 := by
  simp only [Matrix.det_apply]
  decide

theorem mixed_contraction_13 :
    let v : Fin 4 → ZMod 169 := ![39, 57, 63, 106]
    let w : Fin 4 → ZMod 169 := ![57, 95, 154, 11]
    height13.mulVec w = v ∧ v ⬝ᵥ w = 85 ∧ (129 * 19 : ZMod 169) = 85 := by
  decide

theorem mixed_contraction_29 :
    let v : Fin 4 → ZMod 841 := ![233, 38, 772, 235]
    let w : Fin 4 → ZMod 841 := ![8, 791, 824, 86]
    height29.mulVec w = v ∧ v ⬝ᵥ w = 322 ∧ (23 * 14 : ZMod 841) = 322 := by
  decide

theorem residual_slope_squares_excluded :
    (∀ z : ZMod 13, z ^ 2 ≠ 6) ∧ (∀ z : ZMod 29, z ^ 2 ≠ 14) := by
  decide

private def symbols13 : Fin 13 → ℤ := ![-56, 8, 0, -8, 56, -32, 0, -48, -8, 8, 48, 0, 32]

private def symbols29 : Fin 29 → ℤ := ![0, 56, -64, 8, 64, 48, -8, -24, -40, 48, -32,
  -16, 144, 8, 0, 0, -8, -144, 16, 32, -48, 40, 24, 8, -48, -64, -8, 64, -56]

theorem companion_cyclotomic_residues :
    (∑ t : Fin 13, (t.val : ZMod 13) * (symbols13 t : ZMod 13)) = 12 ∧
    (∑ t : Fin 29, (t.val : ZMod 29) * (symbols29 t : ZMod 29)) = 25 ∧
    (2 : ZMod 13) ^ 2 * 12 = 8 * 6 ∧ (26 : ZMod 29) ^ 2 * 25 = 8 * 10 := by
  decide

#print axioms height_determinants
#print axioms mixed_contraction_13
#print axioms mixed_contraction_29
#print axioms residual_slope_squares_excluded
#print axioms companion_cyclotomic_residues

end BSD.CongruentSmallCompanionPencil
