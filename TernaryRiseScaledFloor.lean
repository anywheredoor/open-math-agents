import ElevenRiseScaledPartner
import TernaryFloorResidueArithmetic

namespace CollatzResearch

private theorem nine_pow_as_three (length : Nat) : (9 : Nat) ^ length = 3 ^ (2 * length) := by
  rw [pow_mul]
  rfl

private theorem twice_length_le_shifted_floor_denominator {d length M z shift : Nat}
    (W_lt : 9 ^ length < M) (M_le : 4 * M ≤ 5 * 9 ^ length) (shift_le : shift ≤ 1)
    (multiple : M ∣ z) (low : (5 + shift - 1) * 3 ^ d < z) (high : z ≤ (5 + shift) * 3 ^ d) :
    2 * length ≤ d := by
  have q_low : 4 * 3 ^ d < z :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ 5 + shift - 1)).trans_lt low
  have q_high : z ≤ 6 * 3 ^ d :=
    high.trans (Nat.mul_le_mul_right _ (by omega : 5 + shift ≤ 6))
  have pos : 0 < z := by omega
  by_contra! not_enough
  by_cases adjacent : d + 1 = 2 * length
  · have W : 9 ^ length = 3 * 3 ^ d := by rw [nine_pow_as_three, ← adjacent, pow_succ']
    rw [W] at W_lt M_le
    have above : M < z := by omega
    have below : z < M * 2 := by omega
    obtain ⟨u, form⟩ := multiple
    have more : 1 < u := by
      by_contra! too_small
      have cap : M * u ≤ M * 1 := Nat.mul_le_mul_left _ too_small
      rw [← form, Nat.mul_one] at cap
      omega
    have cap : M * 2 ≤ M * u := Nat.mul_le_mul_left M more
    rw [← form] at cap
    omega
  · have W : 9 * 3 ^ d ≤ 9 ^ length := by
      rw [nine_pow_as_three, show 9 * 3 ^ d = 3 ^ (d + 2) by
        rw [pow_add, Nat.mul_comm]; rfl]
      exact Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) (by omega)
    have cap := Nat.le_of_dvd pos multiple
    omega

private theorem scaled_partner_floor_from_digit_bounds {a d n length c shift : Nat}
    (length_pos : 0 < length) (shift_le : shift ≤ 1)
    (adjacent : n = dyadicTernaryFloor a d + shift)
    (clock_bound : 5 + shift < 2 ^ (3 * length + c - 1))
    (lower : 9 ^ length < 2 ^ (3 * length + c)) (upper : 4 * 2 ^ (3 * length + c) ≤ 5 * 9 ^ length)
    (run : ElevenRiseRun n length) (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5)
    (digit_bounds : 2 * length ≤ d →
      let digit := (2 : Nat) ^ a % 3 ^ d / 3 ^ (d - 2 * length)
      4 * 2 ^ (3 * length + c) < 9 ^ length * (5 + shift) - digit ∧
        9 ^ length * (5 + shift) - digit ≤ 5 * 2 ^ (3 * length + c)) :
    2 * length ≤ d ∧
      0 < dyadicTernaryFloor (a - (3 * length + c)) (d - 2 * length) ∧
      elevenRiseScaledPartner c ((elevenRise^[length]) n) =
        dyadicTernaryFloor (a - (3 * length + c)) (d - 2 * length) := by
  let k := 3 * length + c
  let p := dyadicTernaryFloor a d
  let digit := (2 : Nat) ^ a % 3 ^ d / 3 ^ (d - 2 * length)
  obtain ⟨u, pos, form, partner⟩ := eleven_rise_scaled_partner_formula run integral
  have multiple : p + (5 + shift) = 2 ^ k * u := by
    rw [← form, adjacent]
    omega
  obtain ⟨clock, z, div, low, high⟩ := shifted_ternary_floor_remainder_multiple
    (a := a) (d := d) (k := k) (c := 5 + shift) (by omega) (by dsimp [k]; omega) clock_bound ⟨u, multiple⟩
  have enough := twice_length_le_shifted_floor_denominator lower upper shift_le div low high
  obtain ⟨distance_low, distance_high⟩ := digit_bounds enough
  have W_large : 9 ≤ (9 : Nat) ^ length :=
    Nat.pow_le_pow_right (by decide : 0 < (9 : Nat)) length_pos
  have expanded_large : 9 ≤ 9 ^ length * u :=
    W_large.trans (Nat.le_mul_of_pos_right _ pos)
  have raw : dyadicTernaryFloor a (d - 2 * length) = 9 ^ length * p + digit := by
    have split := dyadic_ternary_floor_split a (d - 2 * length) (2 * length)
    rwa [Nat.sub_add_cancel enough, ← nine_pow_as_three] at split
  have floor_eq : dyadicTernaryFloor (a - k) (d - 2 * length) = 9 ^ length * u - 5 := by
    rw [← dyadic_ternary_floor_prefix clock, raw]
    exact translated_affine_floor_of_distance multiple (by omega) distance_low distance_high
  exact ⟨enough, floor_eq.symm ▸ (by omega : 0 < 9 ^ length * u - 5), partner.trans floor_eq.symm⟩

/-- For any binary scaling in the stated multiplicative window, the
partner of a lowest-third floor is a positive floor at a lower ternary denominator. -/
theorem lowest_third_scaled_rise_partner_is_earlier_floor {a d length c : Nat}
    (length_pos : 0 < length)
    (clock_bound : 5 < 2 ^ (3 * length + c - 1))
    (lower : 9 ^ length < 2 ^ (3 * length + c))
    (upper : 6 * 2 ^ (3 * length + c) ≤ 7 * 9 ^ length)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (run : ElevenRiseRun (dyadicTernaryFloor a d) length)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) (dyadicTernaryFloor a d)) + 5) :
    2 * length ≤ d ∧
      0 < dyadicTernaryFloor (a - (3 * length + c)) (d - 2 * length) ∧
      elevenRiseScaledPartner c ((elevenRise^[length]) (dyadicTernaryFloor a d)) =
        dyadicTernaryFloor (a - (3 * length + c)) (d - 2 * length) := by
  apply scaled_partner_floor_from_digit_bounds (shift := 0) length_pos (by decide) (by simp)
    clock_bound lower (by omega) run integral
  intro enough
  let r := (2 : Nat) ^ a % 3 ^ d
  let D := (3 : Nat) ^ (d - 2 * length)
  let digit := r / D
  have phase_eq : 3 ^ (d - 1) = 3 ^ (2 * length - 1) * D := by
    dsimp only [D]
    rw [← pow_add, show (2 * length - 1) + (d - 2 * length) = d - 1 by omega]
  have digit_lt : digit < 3 ^ (2 * length - 1) :=
    (Nat.div_lt_iff_lt_mul (by dsimp [D]; positivity)).mpr (phase_eq ▸ phase)
  have digit_scaled : 3 * digit < 9 ^ length := by
    rw [nine_pow_as_three, show 2 * length = (2 * length - 1) + 1 by omega, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left digit_lt (by decide)
  change 4 * 2 ^ (3 * length + c) < 9 ^ length * 5 - digit ∧
    9 ^ length * 5 - digit ≤ 5 * 2 ^ (3 * length + c)
  omega

/-- The adjacent-floor case has its own multiplicative window, which
can be checked independently of the numerator and denominator. -/
theorem adjacent_scaled_rise_partner_is_earlier_floor {a d n length c : Nat}
    (length_pos : 0 < length)
    (adjacent : n = dyadicTernaryFloor a d + 1)
    (clock_bound : 6 < 2 ^ (3 * length + c - 1))
    (lower : 6 * 9 ^ length ≤ 5 * 2 ^ (3 * length + c))
    (upper : 4 * 2 ^ (3 * length + c) ≤ 5 * 9 ^ length)
    (run : ElevenRiseRun n length)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5) :
    2 * length ≤ d ∧
      0 < dyadicTernaryFloor (a - (3 * length + c)) (d - 2 * length) ∧
      elevenRiseScaledPartner c ((elevenRise^[length]) n) =
        dyadicTernaryFloor (a - (3 * length + c)) (d - 2 * length) := by
  have W_pos : 0 < (9 : Nat) ^ length := Nat.pow_pos (by decide)
  apply scaled_partner_floor_from_digit_bounds (shift := 1) length_pos (by decide) adjacent
    clock_bound (by omega) upper run integral
  intro enough
  let r := (2 : Nat) ^ a % 3 ^ d
  let D := (3 : Nat) ^ (d - 2 * length)
  let digit := r / D
  have phase : r < 3 ^ d := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have phase_eq : (9 : Nat) ^ length * D = 3 ^ d := by
    rw [nine_pow_as_three]
    dsimp only [D]
    rw [← pow_add, show 2 * length + (d - 2 * length) = d by omega]
  have digit_lt : digit < 9 ^ length :=
    (Nat.div_lt_iff_lt_mul (by dsimp [D]; positivity)).mpr (phase_eq.symm ▸ phase)
  change 4 * 2 ^ (3 * length + c) < 9 ^ length * 6 - digit ∧
    9 ^ length * 6 - digit ≤ 5 * 2 ^ (3 * length + c)
  generalize exact_digit : digit = z at digit_lt ⊢
  omega

#print axioms lowest_third_scaled_rise_partner_is_earlier_floor
#print axioms adjacent_scaled_rise_partner_is_earlier_floor

end CollatzResearch
