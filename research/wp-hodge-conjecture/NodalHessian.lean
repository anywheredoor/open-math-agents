import Mathlib.Algebra.Group.Basic

namespace HodgeResearch

/-- An injective mixed block in each direction makes a Hessian with zero
tangent-tangent block injective, regardless of the normal-normal block. -/
theorem nodalHessian_injective {V W P Q : Type*} [AddLeftCancelSemigroup P]
    (normal : V → P) (mixed : W → P) (mixedTranspose : V → Q)
    (hMixed : Function.Injective mixed) (hTranspose : Function.Injective mixedTranspose) :
    Function.Injective (fun xy : V × W =>
      (normal xy.1 + mixed xy.2, mixedTranspose xy.1)) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have hx : x = x' := hTranspose (congrArg Prod.snd h)
  subst x'
  have hy : y = y' := hMixed (add_left_cancel (congrArg Prod.fst h))
  subst y'
  rfl

#print axioms HodgeResearch.nodalHessian_injective

end HodgeResearch
