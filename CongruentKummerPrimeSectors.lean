import Mathlib

namespace BSD.CongruentKummerPrimeSectors

private def signChoices (n : ℕ) : ℕ := if n = 0 then 1 else 2

private def positiveSquares : List ℕ := (List.range 40).map fun n => (n + 1)^2

private def countTernary (n a c : ℕ) : ℕ :=
  (List.range 15).foldl (fun outer z =>
    let inner := (List.range 29).foldl (fun count x =>
      let subtotal := a * x^2 + c * z^2
      count + if subtotal = n then signChoices x
              else if subtotal < n && positiveSquares.contains (n - subtotal) then
                2 * signChoices x
              else 0) 0
    outer + signChoices z * inner) 0

theorem tunnell_box {n a c x y z : ℕ} (hn : n ≤ 1649) (ha : 2 ≤ a) (hc : 8 ≤ c)
    (h : a * x^2 + y^2 + c * z^2 = n) : x < 29 ∧ y < 41 ∧ z < 15 := by
  have hx : 2 * x^2 ≤ a * x^2 := Nat.mul_le_mul_right _ ha
  have hz : 8 * z^2 ≤ c * z^2 := Nat.mul_le_mul_right _ hc
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hlarge
    nlinarith [Nat.pow_le_pow_left hlarge 2]
  · by_contra! hlarge
    nlinarith [Nat.pow_le_pow_left hlarge 2]
  · by_contra! hlarge
    nlinarith [Nat.pow_le_pow_left hlarge 2]

set_option maxRecDepth 4096 in
/-- The companion twists have nonzero Tunnell coefficients. The even
    parameters use the reduced equation at half the parameter. -/
theorem companion_tunnell_counts :
    countTernary 35 2 32 = 8 ∧ countTernary 35 2 8 = 24 ∧
    countTernary 1649 4 32 = 32 ∧ countTernary 1649 4 8 = 32 ∧
    countTernary 1 4 32 = 2 ∧ countTernary 1 4 8 = 2 := by
  decide

theorem halving_square_classes :
    (-37485 : ℤ) + 57715 = 70 * 17^2 ∧
    (-19600 : ℤ) + 57715 = 35 * 33^2 ∧
    (-56644 : ℤ) = -(238^2) ∧
    (57715 : ℕ) = 35 * 1649 ∧ 1649 * 70 = 2 * 57715 := by
  decide

private def signValue (b : Bool) : ℚ := if b then -1 else 1

private def charValue (χ g : Bool × Bool) : ℚ :=
  signValue (χ.1 && g.1) * signValue (χ.2 && g.2)

/-- Character orthogonality for the four prime sectors. -/
theorem four_character_projector (g h : Bool × Bool) :
    (∑ χ : Bool × Bool, charValue χ g * charValue χ h) / 4 =
      if g = h then 1 else 0 := by
  rcases g with ⟨g₁, g₂⟩
  rcases h with ⟨h₁, h₂⟩
  cases g₁ <;> cases g₂ <;> cases h₁ <;> cases h₂ <;>
    norm_num [Fintype.sum_prod_type, Fintype.univ_bool, charValue, signValue]

theorem projected_prime_limit (derivative : ℝ) (identitySector : Bool) :
    derivative / 4 - (if identitySector then -(1 / 2) * (-(derivative / 2)) else 0) =
      if identitySector then 0 else derivative / 4 := by
  cases identitySector <;> simp
  ring

theorem square_packet_constant (secondDerivative companionProduct : ℝ) :
    6 * (companionProduct * secondDerivative)^2 / 8 =
      (3 / 4) * companionProduct^2 * secondDerivative^2 := by
  ring

#print axioms tunnell_box
#print axioms companion_tunnell_counts
#print axioms four_character_projector
#print axioms projected_prime_limit
#print axioms square_packet_constant

end BSD.CongruentKummerPrimeSectors
