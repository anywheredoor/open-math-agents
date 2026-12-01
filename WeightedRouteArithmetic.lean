import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CollatzResearch

/-- For a charge from `m*t+r` to `a₂*a₃*t+c`, the binary output residue
fixes the binary source residue whenever `a₂` divides `m`. -/
theorem charge_source_modEq {a₂ a₃ P m r c t v : Nat} (positive : 0 < a₂)
    (coprime : (a₃).Coprime P) (source_divisible : a₂ ∣ m)
    (outputs : (a₂ * a₃) * t + c ≡ (a₂ * a₃) * v + c [MOD a₂ * P]) :
    m * t + r ≡ m * v + r [MOD a₂ * P] := by
  have cancel_offset := Nat.ModEq.add_right_cancel' c outputs
  rw [Nat.mul_assoc a₂ a₃ t, Nat.mul_assoc a₂ a₃ v] at cancel_offset
  have cancel_factor := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt positive) cancel_offset
  have parameters := Nat.ModEq.cancel_left_of_coprime coprime.symm cancel_factor
  obtain ⟨quotient, rfl⟩ := source_divisible
  have scales := ((parameters.mul_left quotient).mul_left' a₂).add_right r
  simpa only [Nat.mul_assoc] using scales

/-- The weights of an affine charge differ from its slope ratio times the
target weight by a term with both affine arguments in the denominator. -/
theorem affine_reciprocal_charge {m r a c t : ℚ} (source_slope : m ≠ 0)
    (source_value : m * t + r + 1 ≠ 0) (target_value : a * t + c + 1 ≠ 0) :
    1 / (m * t + r + 1) - (a / m) / (a * t + c + 1) =
      (m * (c + 1) - a * (r + 1)) / (m * (m * t + r + 1) * (a * t + c + 1)) := by
  let source := m * t + r + 1
  let target := a * t + c + 1
  change source ≠ 0 at source_value
  change target ≠ 0 at target_value
  change 1 / source - (a / m) / target =
    (m * (c + 1) - a * (r + 1)) / (m * source * target)
  have cross : m * target - a * source = m * (c + 1) - a * (r + 1) := by
    dsimp [source, target]
    ring
  rw [← cross]
  field_simp [source_slope, source_value, target_value]

end CollatzResearch

#print axioms CollatzResearch.charge_source_modEq
#print axioms CollatzResearch.affine_reciprocal_charge
