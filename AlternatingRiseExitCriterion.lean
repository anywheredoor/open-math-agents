import AlternatingRiseLifts

namespace CollatzResearch

private theorem phase_power_is_odd (periods : Nat) : (2187 : Nat) ^ periods % 2 = 1 := by
  induction periods with
  | zero => decide
  | succ periods ih => rw [pow_succ, Nat.mul_mod, ih]

/-- A continued alternating block is exactly one cofactor class modulo 32.
The same cofactor determines its endpoint. -/
theorem alternating_rise_step_iff_cofactor_class {x y periods : Nat} :
    AlternatingRiseStep x periods y ↔
      0 < periods ∧ ∃ u t, x + 17 = 2 ^ (11 * periods + 2) * u ∧
      2187 ^ periods * u = 32 * t + 11 ∧ y = 144 * t + 31 := by
  rw [alternating_rise_step_iff_exponents]
  have gain : (3 : Nat) ^ (7 * periods + 2) = 9 * 2187 ^ periods := by
    rw [pow_add, pow_mul, Nat.mul_comm]
    rfl
  constructor
  · rintro ⟨positive, ⟨v, reset⟩, u, _, entry, exit⟩
    let k := (2187 : Nat) ^ periods * u
    have scaled : 2 * (y + 17) + 3 = 9 * k := by
      rw [exit, gain, Nat.mul_assoc]
    have residue : (9 * k) % 32 = 3 := by rw [← scaled, reset]; omega
    have cofactor : k % 32 = 11 := by
      calc
        k % 32 = (25 * (9 * k)) % 32 := by rw [← Nat.mul_assoc]; omega
        _ = 11 := by rw [Nat.mul_mod, residue]
    let t := k / 32
    have complete : k = 32 * t + 11 := by dsimp [t]; omega
    exact ⟨positive, u, t, entry, complete, by omega⟩
  · rintro ⟨positive, u, t, entry, cofactor, rfl⟩
    refine ⟨positive, ⟨9 * t + 3, by omega⟩, u, ?_, entry, ?_⟩
    · have product_odd : (2187 : Nat) ^ periods * u % 2 = 1 := by rw [cofactor]; omega
      have product_mod := Nat.mul_mod (2187 ^ periods) u 2
      rw [phase_power_is_odd, Nat.one_mul, Nat.mod_mod] at product_mod
      exact product_mod.symm.trans product_odd
    · rw [gain, Nat.mul_assoc, cofactor]
      omega

theorem alternating_rise_can_continue_iff {x : Nat} :
    (∃ periods y, AlternatingRiseStep x periods y) ↔
      ∃ periods u, 0 < periods ∧ x + 17 = 2 ^ (11 * periods + 2) * u ∧
        2187 ^ periods * u % 32 = 11 := by
  constructor
  · rintro ⟨periods, y, step⟩
    obtain ⟨positive, u, t, entry, cofactor, _⟩ := alternating_rise_step_iff_cofactor_class.mp step
    exact ⟨periods, u, positive, entry, by rw [cofactor]; omega⟩
  · rintro ⟨periods, u, positive, entry, residue⟩
    let t := (2187 ^ periods * u) / 32
    refine ⟨periods, 144 * t + 31, alternating_rise_step_iff_cofactor_class.mpr
      ⟨positive, u, t, entry, ?_, rfl⟩⟩
    dsimp [t]
    omega

#print axioms alternating_rise_can_continue_iff

end CollatzResearch
