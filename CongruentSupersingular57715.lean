import Mathlib

open scoped BigOperators

namespace BSD.CongruentSupersingular57715

def layerTwo : Fin 9 → ℤ :=
  ![2408, 104, -848, -2512, -2512, -848, 104, 2408, 1696]

def layerThree : Fin 27 → ℤ :=
  ![-1648, 3248, 2792, -1456, 880, -4792, -1368, 728, 864, 728, -1368, -4792,
    880, -1456, 2792, 3248, -1648, 336, 152, -2648, 3536, -192, -192, 3536,
    -2648, 152, 336]

def jet {size : ℕ} (buckets : Fin size → ℤ) (j : ℕ) : ZMod 3 :=
  ∑ i : Fin size, (buckets i : ZMod 3) * (i.val.choose j : ZMod 3)

theorem layer_two_initial_term :
    (∀ j : Fin 6, jet layerTwo j = 0) ∧ jet layerTwo 6 = 2 := by
  decide

theorem layer_three_initial_term :
    (∀ j : Fin 10, jet layerThree j = 0) ∧ jet layerThree 10 = 1 := by
  decide

theorem signed_leading_difference : jet layerThree 10 - jet layerTwo 6 = 2 := by
  rw [layer_three_initial_term.2, layer_two_initial_term.2]
  decide

private def doublePoint (point : ℚ × ℚ) : ℚ × ℚ :=
  let (x, y) := point
  let slope := (3 * x ^ 2 - 57715 ^ 2) / (2 * y)
  let nextX := slope ^ 2 - 2 * x
  (nextX, slope * (x - nextX) - y)

theorem primitive_formal_parameter :
    let (x, y) := doublePoint (doublePoint (-56644, 2633946))
    let parameter := -x / (3 * y)
    parameter.den % 3 ≠ 0 ∧ (parameter.num - 7 * (parameter.den : ℤ)) % 9 = 0 := by
  norm_num [doublePoint]

def oppositeParityDegree (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 n, if j % 2 ≠ n % 2 then 2 * 3 ^ (j - 1) else 0

theorem first_opposite_parity_degrees :
    oppositeParityDegree 1 = 0 ∧ oppositeParityDegree 2 = 2 ∧
      oppositeParityDegree 3 = 6 ∧ oppositeParityDegree 4 = 20 ∧
      oppositeParityDegree 5 = 60 := by
  decide

theorem damping_factor {F : Type*} [Field F] (x δ : F) (hx : x ≠ 0) :
    1 - (1 - δ) / x = (x - 1 + δ) / x := by
  field_simp
  ring

private def squaredBinomial (n : ℤ) : ℤ := (n + 1)^2 * (n + 2)^2 * (n + 3)^2

theorem squared_binomial_seventh_difference (n : ℤ) :
    squaredBinomial (n + 7) - 7 * squaredBinomial (n + 6) +
      21 * squaredBinomial (n + 5) - 35 * squaredBinomial (n + 4) +
      35 * squaredBinomial (n + 3) - 21 * squaredBinomial (n + 2) +
      7 * squaredBinomial (n + 1) - squaredBinomial n = 0 := by
  simp only [squaredBinomial]
  ring

private def differenceCoefficients : Fin 8 → ℤ := ![1, -7, 21, -35, 35, -21, 7, -1]

theorem squared_binomial_initial_coefficients :
    ∀ n : Fin 7,
      (∑ j : Fin 8, if j.val ≤ n.val then
        differenceCoefficients j * squaredBinomial ((n.val : ℤ) - j.val) else 0) =
      36 * (![1, 9, 9, 1, 0, 0, 0] : Fin 7 → ℤ) n := by
  decide

private def controlLayerTwo : Fin 9 → ℤ :=
  ![88, -64, -112, -112, -64, 88, 24, 128, 24]

private def controlLayerThree : Fin 27 → ℤ :=
  ![24, 80, 88, 88, 80, 24, -16, 24, 64, 16, 8, -64, -32, -72, -48, -56,
    -32, -56, -48, -72, -32, -64, 8, 16, 64, 24, -16]

private def reweight {size : ℕ} (shift : Fin size) (packet : Fin size → ℤ)
    (i : Fin size) : ℤ :=
  packet i - 2 * packet (i - shift) + packet (i - shift - shift)

theorem control_original_orders :
    ((∀ j : Fin 4, jet controlLayerTwo j = 0) ∧ jet controlLayerTwo 4 = 2) ∧
    ((∀ j : Fin 8, jet controlLayerThree j = 0) ∧ jet controlLayerThree 8 = 1) := by
  decide

theorem control_target_orders_and_phase :
    let a := reweight 1 controlLayerTwo
    let b := reweight 19 controlLayerThree
    ((∀ j : Fin 6, jet a j = 0) ∧ jet a 6 = 2 ∧ ∀ i : Fin 9, a i = a (7 - i)) ∧
    ((∀ j : Fin 10, jet b j = 0) ∧ jet b 10 = 1 ∧ ∀ i : Fin 27, b i = b (16 - i)) := by
  decide

theorem control_shift_and_points :
    (4 : ZMod 9) * 57715 = 145 ∧
      (4 : ZMod 27) * 57715 = 145 ∧ (4 : ZMod 81)^19 * 57715 = 145 ∧
      (204 : ℤ)^2 = (-144)^3 - 145^2 * (-144) ∧
      (1050 : ℤ)^2 = (-100)^3 - 145^2 * (-100) := by
  decide

private def tameTargetRow : Fin 9 → ℤ :=
  ![12024, -3152, 1200, 7376, -9040, 5640, 512, -6208, 1600]

private def tameControlRow : Fin 9 → ℤ :=
  ![32, -232, -232, -304, 1128, -424, -176, -384, 80]

private def primitiveCoefficient (packet : Fin 27 → ℤ) (degree : Fin 18)
    (shift : Fin 27) : ℤ :=
  packet (⟨degree.val, by omega⟩ - shift) -
    packet (⟨18 + degree.val % 9, by omega⟩ - shift)

theorem tame_coefficients :
    (4 : ZMod 81)^21 = 37 ∧
      primitiveCoefficient layerThree 1 0 = 5896 ∧
      primitiveCoefficient layerThree 1 21 + primitiveCoefficient layerThree 1 (-21) = 1840 ∧
      primitiveCoefficient (reweight 19 controlLayerThree) 2 0 = 200 ∧
      primitiveCoefficient (reweight 19 controlLayerThree) 2 21 +
        primitiveCoefficient (reweight 19 controlLayerThree) 2 (-21) = 112 := by
  decide

theorem tame_augmentation_mod_nine (row : Fin 9 → ZMod 9) (constant : ZMod 9) :
    (∑ i, (row i + constant)) = ∑ i, row i := by
  rw [Finset.sum_add_distrib]
  simp [show (9 : ZMod 9) = 0 by decide]

theorem tame_recovers_distinct_traces :
    (∑ i : Fin 9, ((tameTargetRow i - tameTargetRow 0 : ℤ) : ZMod 9)) + 1840 = 2 * 5896 ∧
      (∑ i : Fin 9, ((tameControlRow i - tameControlRow 0 : ℤ) : ZMod 9)) + 112 = -2 * 200 ∧
      (4 * 200 : ZMod 9) ≠ 0 := by
  decide

theorem true_tame_norm_first_term :
    let normed : Fin 27 → ℤ := fun i => 2 * layerThree i - layerThree (i - 21) - layerThree (i + 21)
    (∀ j : Fin 16, jet normed j = 0) ∧ jet normed 16 = 2 := by
  decide

end BSD.CongruentSupersingular57715

#print axioms BSD.CongruentSupersingular57715.layer_two_initial_term
#print axioms BSD.CongruentSupersingular57715.layer_three_initial_term
#print axioms BSD.CongruentSupersingular57715.signed_leading_difference
#print axioms BSD.CongruentSupersingular57715.primitive_formal_parameter
#print axioms BSD.CongruentSupersingular57715.first_opposite_parity_degrees
#print axioms BSD.CongruentSupersingular57715.damping_factor
#print axioms BSD.CongruentSupersingular57715.squared_binomial_seventh_difference
#print axioms BSD.CongruentSupersingular57715.squared_binomial_initial_coefficients
#print axioms BSD.CongruentSupersingular57715.control_original_orders
#print axioms BSD.CongruentSupersingular57715.control_target_orders_and_phase
#print axioms BSD.CongruentSupersingular57715.control_shift_and_points
#print axioms BSD.CongruentSupersingular57715.tame_coefficients
#print axioms BSD.CongruentSupersingular57715.tame_augmentation_mod_nine
#print axioms BSD.CongruentSupersingular57715.tame_recovers_distinct_traces
#print axioms BSD.CongruentSupersingular57715.true_tame_norm_first_term
