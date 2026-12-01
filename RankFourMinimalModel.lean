import RankFourDescent
import RegisteredMordellWeil

/-! Transfer the explicit 2-descent lower bound to the minimal model of 234446.a1. -/

namespace BSD.RankFourDescent

open WeierstrassCurve

/-- The minimal Weierstrass equation for 234446.a1. -/
def minimalModel : WeierstrassCurve ℚ := ⟨1, -1, 0, -79, 289⟩

instance : minimalModel.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [minimalModel, Δ, b₂, b₄, b₆, b₈]

private def scaling : VariableChange ℚ :=
  ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), 0, -1 / 2, 0⟩

theorem scaling_eq : scaling • minimalModel = curve := by
  ext <;> norm_num [scaling, minimalModel, curve, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]

private noncomputable def toMinimalModel : curve.Point ≃+ minimalModel.toAffine.Point :=
  (Affine.Point.equivOfEq scaling_eq.symm).trans
    (Affine.Point.equivVariableChange minimalModel scaling)

/-- The explicit descent yields a rank lower bound for the minimal model. -/
theorem minimalModel_rank_at_least_four : 4 ≤ Module.finrank ℤ minimalModel.toAffine.Point := by
  let _ : Module.Finite ℤ minimalModel.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField
  have hind : LinearIndependent ℤ (fun i => toMinimalModel (generators i)) := by
    have hgen := generators_independent
    rw [Fintype.linearIndependent_iff] at hgen ⊢
    intro z hz i
    apply hgen z _ i
    apply toMinimalModel.injective
    simpa only [map_sum, map_zsmul, map_zero] using hz
  simpa using hind.fintype_card_le_finrank

end BSD.RankFourDescent

#print axioms BSD.RankFourDescent.minimalModel_rank_at_least_four
