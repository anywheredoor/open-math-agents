import TernaryConeRank

namespace CollatzResearch

/-- A binary progression for a floor gives the same modulus on the
distance from its ternary remainder to a translated power of three. -/
theorem shifted_ternary_floor_exact_remainder_multiple {a d k c : Nat}
    (c_pos : 0 < c) (k_pos : 0 < k) (small : c < 2 ^ (k - 1))
    (multiple : 2 ^ k ∣ dyadicTernaryFloor a d + c) :
    k ≤ a ∧ (let z := c * 3 ^ d - (2 : Nat) ^ a % 3 ^ d
      2 ^ k ∣ z ∧ (c - 1) * 3 ^ d < z ∧ z ≤ c * 3 ^ d) := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  let Q := (3 : Nat) ^ d
  have step : (2 : Nat) ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have above : (2 : Nat) ^ k ≤ p + c := Nat.le_of_dvd (by omega) multiple
  have clock : k ≤ a := by
    by_contra! below
    have floor_bound : p ≤ 2 ^ a := Nat.div_le_self _ _
    have power_bound : (2 : Nat) ^ a ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have rm : r < Q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have distance_lower : (c - 1) * Q < c * Q - r := by
    have split : c * Q = (c - 1) * Q + Q := by
      calc
        _ = (c - 1 + 1) * Q := by rw [show c - 1 + 1 = c by omega]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have Euclid : Q * p + r = (2 : Nat) ^ a := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  have sum : Q * (p + c) = 2 ^ a + (c * Q - r) := by
    rw [Nat.mul_add, ← Euclid, Nat.mul_comm Q c]
    omega
  have divides : 2 ^ k ∣ Q * (p + c) := dvd_mul_of_dvd_right multiple _
  have power : (2 : Nat) ^ k ∣ 2 ^ a := Nat.pow_dvd_pow _ clock
  rw [sum] at divides
  exact ⟨clock, (Nat.dvd_add_iff_right power).mpr divides, distance_lower, Nat.sub_le _ _⟩

theorem shifted_ternary_floor_remainder_multiple {a d k c : Nat}
    (c_pos : 0 < c) (k_pos : 0 < k) (small : c < 2 ^ (k - 1))
    (multiple : 2 ^ k ∣ dyadicTernaryFloor a d + c) :
    k ≤ a ∧ ∃ z, 2 ^ k ∣ z ∧ (c - 1) * 3 ^ d < z ∧ z ≤ c * 3 ^ d := by
  obtain ⟨clock, bounds⟩ := shifted_ternary_floor_exact_remainder_multiple c_pos k_pos small multiple
  exact ⟨clock, c * 3 ^ d - (2 : Nat) ^ a % 3 ^ d, bounds⟩

theorem floor_below_nearby_multiple {numerator multiplier modulus distance : Nat}
    (total : multiplier * modulus = numerator + distance) (large : 5 ≤ multiplier)
    (low : 4 * modulus < distance) (high : distance ≤ 5 * modulus) :
    numerator / modulus = multiplier - 5 := by
  have below : (multiplier - 5) * modulus ≤ numerator := by
    rw [Nat.sub_mul]
    omega
  have above : numerator < (multiplier - 5 + 1) * modulus := by
    rw [show multiplier - 5 + 1 = multiplier - 4 by omega, Nat.sub_mul]
    omega
  exact Nat.div_eq_of_lt_le below above

/-- An affine translation lying more than four and at most five
whole moduli below its multiple fixes the corresponding quotient. -/
theorem translated_affine_floor_of_distance {p u w m c digit : Nat}
    (form : p + c = m * u) (large : 5 ≤ w * u)
    (low : 4 * m < w * c - digit) (high : w * c - digit ≤ 5 * m) :
    (w * p + digit) / m = w * u - 5 := by
  have total : w * p + digit + (w * c - digit) = w * u * m := by
    calc
      _ = w * (p + c) := by rw [Nat.mul_add]; omega
      _ = _ := by rw [form]; ac_rfl
  exact floor_below_nearby_multiple total.symm large low high

end CollatzResearch
