import Mathlib

namespace BSD.KummerDivisionRootNumbers

/-- A rational scalar relating a unit to its conjugate has square one. -/
theorem fixed_coset_scalar {A : Type*} [Group A] (conj : A ≃* A)
    (involutive : Function.Involutive conj) (u b : A)
    (fixed : conj b = b) (relation : conj u = u * b) :
    b * b = 1 := by
  apply mul_left_cancel (a := u)
  calc
    u * (b * b) = (u * b) * b := (mul_assoc u b b).symm
    _ = conj u * b := by rw [relation]
    _ = conj (u * b) := by rw [map_mul, fixed]
    _ = u := by rw [← relation, involutive u]
    _ = u * 1 := by rw [mul_one]

theorem odd_order_square_root_one {A : Type*} [Group A] (b : A) (k : ℕ)
    (square : b ^ 2 = 1) (oddPower : b ^ (2 * k + 1) = 1) : b = 1 := by
  calc
    b = (b ^ 2) ^ k * b := by rw [square, one_pow, one_mul]
    _ = b ^ (2 * k + 1) := by rw [pow_add, pow_mul, pow_one]
    _ = 1 := oddPower

/-- The sum of the two parts of the signature is odd for the inert prime shape. -/
theorem signature_parity (k u v : ℕ) (oddV : Odd v) :
    Odd ((((4 * k + 3) ^ 2 - 1) * u + (4 * k + 2) * v) / 2) := by
  obtain ⟨t, rfl⟩ := oddV
  have square : (4 * k + 3) ^ 2 = 8 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
  rw [square, Nat.add_sub_cancel]
  let halfWitness := 2 * (2 * k ^ 2 + 3 * k + 1) * u + 2 * k * t + k + t
  have numerator :
      8 * (2 * k ^ 2 + 3 * k + 1) * u + (4 * k + 2) * (2 * t + 1) =
        2 * (2 * halfWitness + 1) := by
    dsimp [halfWitness]
    ring
  rw [numerator]
  exact ⟨halfWitness, by omega⟩

theorem eleven_signature_parity (m n : ℕ) :
    Odd (((11 ^ 2 - 1) * 11 ^ (n + m - 2) + (11 - 1) * 11 ^ (m - 1)) / 2) := by
  exact signature_parity 2 (11 ^ (n + m - 2)) _ ((show Odd (11 : ℕ) by decide).pow)

theorem first_layer_counts :
    (11 ^ 4 - 1) / 10 = 1464 ∧
      12 + 1464 * (11 ^ 2 - 1) = 175692 ∧
      12 + 1464 = 1476 ∧
      (1476 : ℤ) - 2 * (1464 + 2) = -1456 ∧
      2 * 1464 * (11 ^ 2 - 1) = 351360 ∧
      (175692 : ℤ) - (351360 + 4) = -175672 := by
  decide

end BSD.KummerDivisionRootNumbers

#print axioms BSD.KummerDivisionRootNumbers.fixed_coset_scalar
#print axioms BSD.KummerDivisionRootNumbers.odd_order_square_root_one
#print axioms BSD.KummerDivisionRootNumbers.signature_parity
#print axioms BSD.KummerDivisionRootNumbers.eleven_signature_parity
#print axioms BSD.KummerDivisionRootNumbers.first_layer_counts
