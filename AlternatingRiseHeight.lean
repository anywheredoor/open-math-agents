import AlternatingRiseArithmetic

namespace CollatzResearch

theorem alternating_rise_next_period_power_bound {past : List Nat} {x y z periods : Nat}
    (history : AlternatingRisePath x past y) (next : AlternatingRiseStep y periods z) :
    2 ^ (11 * past.sum + 3 * past.length + (11 * periods + 2)) ≤
      3 ^ (7 * past.sum + 2 * past.length) * (x + 17) := by
  obtain ⟨u, odd, entry, _⟩ := alternating_rise_step_exact_exponents next
  obtain ⟨offset, equation⟩ := alternating_rise_schedule_affine past
  have next_height : (2 : Nat) ^ (11 * periods + 2) ≤ y + 17 := by
    rw [entry]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [pow_add]
  apply (Nat.mul_le_mul_left (2 ^ (11 * past.sum + 3 * past.length)) next_height).trans
  rw [← equation history]
  exact Nat.le_add_right _ _

/-- For a bounded initial value, a large next period can only occur
after enough total prior expansion to support its binary valuation. -/
theorem alternating_rise_next_period_height_bound {past : List Nat} {x y z periods h : Nat}
    (history : AlternatingRisePath x past y) (next : AlternatingRiseStep y periods z)
    (initial : x + 17 ≤ 2 ^ h) :
    110 * periods + 20 ≤ 10 * h + past.sum + 2 * past.length := by
  let d := 11 * past.sum + 3 * past.length
  let a := 7 * past.sum + 2 * past.length
  have height : (2 : Nat) ^ (d + (11 * periods + 2)) ≤ 3 ^ a * (x + 17) :=
    alternating_rise_next_period_power_bound history next
  have binary : ((2 : Nat) ^ (d + (11 * periods + 2))) ^ 10 =
      2 ^ ((d + (11 * periods + 2)) * 10) := (pow_mul _ _ _).symm
  have ternary : ((3 : Nat) ^ a) ^ 10 ≤ 2 ^ (111 * past.sum + 32 * past.length) := by
    have exp : a * 10 = 70 * past.sum + 20 * past.length := by dsimp only [a]; omega
    rw [← pow_mul, exp, pow_add (3 : Nat) (70 * past.sum) (20 * past.length),
      pow_add (2 : Nat) (111 * past.sum) (32 * past.length),
      pow_mul (3 : Nat) 70 past.sum, pow_mul (3 : Nat) 20 past.length,
      pow_mul (2 : Nat) 111 past.sum, pow_mul (2 : Nat) 32 past.length]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have raised := Nat.pow_le_pow_left height 10
  rw [binary, mul_pow] at raised
  have upper := Nat.mul_le_mul ternary (Nat.pow_le_pow_left initial 10)
  rw [← pow_mul (2 : Nat) h 10, ← pow_add (2 : Nat)] at upper
  have exponent := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp (raised.trans upper)
  dsimp only [d] at exponent
  omega

#print axioms alternating_rise_next_period_height_bound

end CollatzResearch
