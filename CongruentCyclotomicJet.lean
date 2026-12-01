import Mathlib

open scoped BigOperators

namespace BSD.CongruentCyclotomicJet

def rawBucket : Fin 13 → ℤ :=
  ![-3584, 832, 3536, 952, -768, -2208, 2480, -2208, -768, 952, 3536, 832, -3584]

def jet (j : ℕ) : ZMod 13 :=
  ∑ t : Fin 13, (rawBucket t : ZMod 13) * (t.val.choose j : ZMod 13)

theorem fourth_jet :
    jet 0 = 0 ∧ jet 1 = 0 ∧ jet 2 = 0 ∧ jet 3 = 0 ∧ jet 4 = 8 := by
  decide

theorem ordinary_inverse : (7 : ZMod 13) * 2 = 1 ∧ (2 : ZMod 13)^2 * jet 4 = 6 := by
  rcases fourth_jet with ⟨_, _, _, _, h⟩
  rw [h]
  decide

/-- The first coefficients of the tame trace of a primitive root of unity. -/
theorem tame_trace_first_coefficients :
    (∀ j : Fin 11,
      (∑ a : Fin 12, ((a.val + 1).choose (j.val + 1) : ZMod 13)) = 0) ∧
    (∑ a : Fin 12, ((a.val + 1).choose 12 : ZMod 13)) = 1 := by
  decide

/-- Four applications of wild inertia to the first tame term have unit coefficient. -/
theorem fourth_additive_leading_coefficient :
    (12 : ZMod 13) * 24 * 36 * 48 = 11 := by
  decide

/-- These bad primes have Frobenius generators in the first wild layer. -/
theorem bad_prime_fermat_residues :
    (2 : ZMod 169)^12 = 40 ∧ (5 : ZMod 169)^12 = 14 ∧
    (7 : ZMod 169)^12 = 118 ∧ (17 : ZMod 169)^12 = 118 ∧
    (97 : ZMod 169)^12 = 157 := by
  decide

def rawBucket29 : Fin 29 → ℤ :=
  ![-16, 3672, -240, -936, 4176, 5488, -8936, -192, -3488, -192, -8936, 5488,
    4176, -936, -240, 3672, -16, -6032, 4016, 1744, -128, -2496, 1624, 1624,
    -2496, -128, 1744, 4016, -6032]

private def jet29 (j : ℕ) : ZMod 29 :=
  ∑ t : Fin 29, (rawBucket29 t : ZMod 29) * (t.val.choose j : ZMod 29)

theorem fourth_jet_at_29 :
    jet29 0 = 0 ∧ jet29 1 = 0 ∧ jet29 2 = 0 ∧ jet29 3 = 0 ∧ jet29 4 = 22 ∧
      ((-10 : ZMod 29) * 26 = 1) ∧ (8 * 11 : ZMod 29) = 1 ∧
      (26 : ZMod 29)^2 * 11 * jet29 4 = 3 := by
  decide

end BSD.CongruentCyclotomicJet

#print axioms BSD.CongruentCyclotomicJet.fourth_jet
#print axioms BSD.CongruentCyclotomicJet.ordinary_inverse
#print axioms BSD.CongruentCyclotomicJet.tame_trace_first_coefficients
#print axioms BSD.CongruentCyclotomicJet.fourth_additive_leading_coefficient
#print axioms BSD.CongruentCyclotomicJet.bad_prime_fermat_residues
#print axioms BSD.CongruentCyclotomicJet.fourth_jet_at_29
