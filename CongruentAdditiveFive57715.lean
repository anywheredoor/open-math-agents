import Mathlib

open scoped BigOperators

namespace BSD.CongruentAdditiveFive57715

def tameOne : Fin 5 → ℤ := ![-320, -320, 480, 480, -320]

def tameTwo : Fin 25 → ℤ :=
  ![-904, -888, 3128, -1616, -664, 176, -664, -1616, 3128, -888, -904, 1808, 128,
    -1088, 1472, 496, -2368, 408, 408, -2368, 496, 1472, -1088, 128, 1808]

def additiveOne : Fin 5 → ℤ := ![-1600, 0, 800, 800, 0]

def additiveTwo : Fin 25 → ℤ :=
  ![1080, 1368, -3240, 3936, 1816, -2800, 1816, 3936, -3240, 1368, 1080, -3616,
    -3248, 5024, -4400, 320, 4832, -2472, -2472, 4832, 320, -4400, 5024, -3248, -3616]

/-- Multiplication by the quadratic Gauss polynomial in the cyclic group ring. -/
def quadraticGaussProduct {m : ℕ} (stride : Fin m) (f : Fin m → ℤ) (i : Fin m) : ℤ :=
  f (i - stride) - f (i - stride - stride) - f (i - stride - stride - stride) +
    f (i - stride - stride - stride - stride)

theorem level_one_gauss :
    ∀ i, additiveOne i = quadraticGaussProduct 1 tameOne i := by
  decide

theorem level_two_gauss :
    ∀ i, additiveTwo i = quadraticGaussProduct 5 tameTwo i := by
  decide

theorem unit_root_mod_twenty_five :
    (12 : ZMod 25)^2 - 2 * 12 + 5 = 0 ∧ (12 : ZMod 25) * 23 = 1 := by
  decide

private def stabilize (i : Fin 25) : ZMod 25 :=
  (23 : ZMod 25)^3 *
    ((tameTwo i : ZMod 25) - 23 * (tameOne ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : ZMod 25))

def stabilizedCoefficient (j : ℕ) : ZMod 25 :=
  ∑ i : Fin 25, stabilize i * (i.val.choose j : ZMod 25)

theorem stabilized_low_coefficients :
    (∀ j : Fin 4, stabilizedCoefficient j.val = 0) ∧ stabilizedCoefficient 4 = 10 := by
  decide

/-- The fourth coefficient divided by five, then divided by the first unit coefficient. -/
theorem eisenstein_constant_residue :
    (stabilizedCoefficient 4).val / 5 % 5 =
      ((stabilizedCoefficient 8).val % 5) * 4 % 5 ∧
    (stabilizedCoefficient 8).val % 5 = 3 := by
  decide

def jetModFive (f : Fin 25 → ℤ) (j : ℕ) : ZMod 5 :=
  ∑ i : Fin 25, (f i : ZMod 5) * (i.val.choose j : ZMod 5)

theorem tame_first_mod_five :
    (∀ j : Fin 8, jetModFive tameTwo j.val = 0) ∧ jetModFive tameTwo 8 = 4 := by
  decide

theorem additive_first_mod_five :
    (∀ j : Fin 18, jetModFive additiveTwo j.val = 0) ∧ jetModFive additiveTwo 18 = 3 := by
  decide

end BSD.CongruentAdditiveFive57715

#print axioms BSD.CongruentAdditiveFive57715.level_one_gauss
#print axioms BSD.CongruentAdditiveFive57715.level_two_gauss
#print axioms BSD.CongruentAdditiveFive57715.unit_root_mod_twenty_five
#print axioms BSD.CongruentAdditiveFive57715.stabilized_low_coefficients
#print axioms BSD.CongruentAdditiveFive57715.eisenstein_constant_residue
#print axioms BSD.CongruentAdditiveFive57715.tame_first_mod_five
#print axioms BSD.CongruentAdditiveFive57715.additive_first_mod_five
