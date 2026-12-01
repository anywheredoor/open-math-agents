import Mathlib

namespace BSD.KatzRayResonance

/-- A diagonal rotation of a pair of opposite parity cannot have such a slope again. -/
theorem no_diagonal_resonance {a b c e : ℤ}
    (ha : (a : ZMod 2) = 1) (hb : (b : ZMod 2) = 0)
    (hc : (c : ZMod 2) = 1) (he : (e : ZMod 2) = 0) :
    (a - b) * e ≠ (a + b) * c := by
  intro h
  have reduced := congrArg (fun n : ℤ => (n : ZMod 2)) h
  push_cast at reduced
  have impossible : (0 : ZMod 2) = 1 := by
    simpa only [ha, hb, hc, he, sub_zero, mul_zero, add_zero, mul_one] using reduced
  exact zero_ne_one impossible

/-- The integer scalar between two collinear primitive pairs is a unit. -/
theorem collinear_primitive_pairs {a b c e r s u v : ℤ}
    (firstPrimitive : r * a + s * b = 1)
    (secondPrimitive : u * c + v * e = 1)
    (collinear : a * e = b * c) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ c = k * a ∧ e = k * b := by
  let k := r * c + s * e
  have firstCoord : k * a = c := by
    calc
      k * a = r * (a * c) + s * (a * e) := by dsimp [k]; ring
      _ = (r * a + s * b) * c := by rw [collinear]; ring
      _ = c := by rw [firstPrimitive, one_mul]
  have secondCoord : k * b = e := by
    calc
      k * b = r * (b * c) + s * (b * e) := by dsimp [k]; ring
      _ = (r * a + s * b) * e := by rw [← collinear]; ring
      _ = e := by rw [firstPrimitive, one_mul]
  have product : k * (u * a + v * b) = 1 := by
    calc
      k * (u * a + v * b) = u * (k * a) + v * (k * b) := by ring
      _ = 1 := by rw [firstCoord, secondCoord, secondPrimitive]
  exact ⟨k, Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ product),
    firstCoord.symm, secondCoord.symm⟩

theorem norm_41_twist_checks :
    5 ^ 2 + 4 ^ 2 = (41 : ℕ) ∧ (5 + 4) % 4 = 1 ∧
      Nat.Coprime 41 (2 * 57715 * 13 * 29) ∧
      (41 ^ 2 : ZMod 5) = 1 ∧ (41 ^ 3 : ZMod 7) = -1 ∧
      (41 ^ 8 : ZMod 17) = -1 ∧ (41 ^ 48 : ZMod 97) = -1 := by
  decide

/-- The symmetric phase multiplier contributes two orders for each power. -/
theorem symmetric_phase_factor {F : Type*} [Field F] {x : F}
    (nonzero : x ≠ 0) (order : ℕ) :
    (x⁻¹ + x - 2) ^ order = (x - 1) ^ (2 * order) * (x⁻¹) ^ order := by
  have quadratic : x⁻¹ + x - 2 = (x - 1) ^ 2 * x⁻¹ := by
    field_simp
    ring
  rw [quadratic, mul_pow, pow_mul]

end BSD.KatzRayResonance

#print axioms BSD.KatzRayResonance.no_diagonal_resonance
#print axioms BSD.KatzRayResonance.collinear_primitive_pairs
#print axioms BSD.KatzRayResonance.norm_41_twist_checks
#print axioms BSD.KatzRayResonance.symmetric_phase_factor
