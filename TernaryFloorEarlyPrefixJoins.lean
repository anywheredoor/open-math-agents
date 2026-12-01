import TernaryFloorEarlyClocks

namespace CollatzResearch

/-- The short paths meet a three-bit binary prefix of the fourth
orbit value. It is a positive floor at a smaller ternary denominator. -/
theorem ternary_floor_avoids_early_three_bit_prefix_join (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {a d : Nat}
    (denom : 0 < d) (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (residue : dyadicTernaryFloor a d % 256 = 43 ∨ dyadicTernaryFloor a d % 256 = 185) :
    label (dyadicTernaryFloor a d) = true := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  change p % 256 = 43 ∨ p % 256 = 185 at residue
  have two : 2 ≤ d := by
    by_contra! small
    have positive := two_pow_ternary_remainder_positive (a := a) denom
    rw [show d - 1 = 0 by omega, pow_zero] at phase
    omega
  have size : 43 ≤ p := by rcases residue with first | second <;> omega
  have euclid : 3 ^ d * p + r = (2 : Nat) ^ a := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  have clock : 8 ≤ a := by
    have den_size : 9 ≤ (3 : Nat) ^ d := Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) two
    have above : 3 ^ d * p ≤ (2 : Nat) ^ a := by rw [← euclid]; exact Nat.le_add_right _ _
    have low : 9 * p ≤ (2 : Nat) ^ a := (Nat.mul_le_mul_right _ den_size).trans above
    by_contra! small
    have high : (2 : Nat) ^ a ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : a ≤ 7)
    omega
  have enough : 3 ≤ d := by
    by_contra! small
    have d_eq : d = 2 := by omega
    have low : r < 3 := by
      change r < 3 ^ (d - 1) at phase
      rwa [show d - 1 = 1 by omega, pow_one] at phase
    have factor : 256 ∣ (2 : Nat) ^ a := Nat.pow_dvd_pow 2 clock
    obtain ⟨u, form⟩ := factor
    rw [form, d_eq] at euclid
    change 9 * p + r = 256 * u at euclid
    rcases residue with first | second <;> omega
  let digit := r / 3 ^ (d - 3)
  have digit_cap : digit < 9 := by
    change r < 3 ^ (d - 1) at phase
    rw [show d - 1 = 2 + (d - 3) by omega, Nat.pow_add] at phase
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr phase
  have raw : dyadicTernaryFloor a (d - 3) = 27 * p + digit := by
    have split := dyadic_ternary_floor_split a (d - 3) 3
    rwa [show d - 3 + 3 = d by omega] at split
  have quotient : dyadicTernaryFloor (a - 7) (d - 3) = (27 * p + digit) / 128 := by
    rw [← dyadic_ternary_floor_prefix (by omega : 7 ≤ a), raw]
    rfl
  generalize digit_eq : digit = next_digit at digit_cap quotient
  let u := p / 256
  change label p = true
  rcases residue with first | second
  · have form : p = 256 * u + 43 := by dsimp only [u]; omega
    have floor_eq : dyadicTernaryFloor (a - 7) (d - 3) = 54 * u + 9 := by
      rw [quotient, form]
      omega
    have good := smaller (d - 3) (by omega) (a - 7) (by rw [floor_eq]; omega)
    rw [floor_eq] at good
    have source := checkedPath_sound label halve odd_step
      (word := [.odd, .odd, .half, .odd, .half, .odd, .half, .half])
      (show checkedPath (256, 43) [.odd, .odd, .half, .odd, .half, .odd, .half, .half] =
        some (81, 14) by decide) u
    have anchor := checkedPath_sound label halve odd_step
      (word := [.odd]) (show checkedPath (54, 9) [.odd] = some (81, 14) by decide) u
    rw [form]
    exact (source.trans anchor.symm).trans good
  · have form : p = 256 * u + 185 := by dsimp only [u]; omega
    have floor_eq : dyadicTernaryFloor (a - 7) (d - 3) = 54 * u + 39 := by
      rw [quotient, form]
      omega
    have good := smaller (d - 3) (by omega) (a - 7) (by rw [floor_eq]; omega)
    rw [floor_eq] at good
    have source := checkedPath_sound label halve odd_step
      (word := [.odd, .half, .odd, .odd, .half, .odd, .half, .half])
      (show checkedPath (256, 185) [.odd, .half, .odd, .odd, .half, .odd, .half, .half] =
        some (81, 59) by decide) u
    have anchor := checkedPath_sound label halve odd_step
      (word := [.odd]) (show checkedPath (54, 39) [.odd] = some (81, 59) by decide) u
    rw [form]
    exact (source.trans anchor.symm).trans good

#print axioms ternary_floor_avoids_early_three_bit_prefix_join

end CollatzResearch
