import Mathlib

namespace BSD.KatoCompanions

theorem coefficient_two_of_product {R : Type*} [CommSemiring R]
    (f g : PowerSeries R) (h0 : PowerSeries.coeff 0 f = 0) (h1 : PowerSeries.coeff 1 f = 0) :
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by
    decide
  rw [PowerSeries.coeff_mul, h]
  simp [h0, h1]

theorem cm_companion_residues :
    (9 : ZMod 41)^2 = -1 ∧ (27 : ZMod 73)^2 = -1 ∧
    (13 : ZMod 41)^20 = -1 ∧ (13 : ZMod 73)^36 = -1 ∧
    57715 * 41 * 73 = (172740995 : ℕ) := by decide

theorem non_cm_auxiliary_small_residues :
    (-3 : ZMod 11)^5 = -1 ∧ (13 : ZMod 11)^5 = -1 ∧
    (-39 : ZMod 11)^5 = 1 ∧ (8 : ZMod 11)^5 = -1 ∧
    (-3 : ZMod 8) = 5 ∧ (13 : ZMod 8) = 5 ∧ (-39 : ZMod 8) = 1 := by decide

end BSD.KatoCompanions

#print axioms BSD.KatoCompanions.coefficient_two_of_product
#print axioms BSD.KatoCompanions.cm_companion_residues
#print axioms BSD.KatoCompanions.non_cm_auxiliary_small_residues
