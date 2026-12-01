import TernaryFloorEarlyClocks

namespace CollatzResearch

def ternaryFloorForbidden (p : Nat) : Prop :=
  earlyTernaryFloorForbidden p ∨ p % 256 = 15 ∨ p % 512 = 79

/-- These paths use an odd inverse to reach an earlier-denominator
comparison after the second remainder digit is forced to zero. -/
theorem ternary_floor_ninth_avoids_aligned_half_classes (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {a d : Nat}
    (denom : 0 < d) (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 2))
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    ¬(dyadicTernaryFloor a d % 256 = 15 ∨ dyadicTernaryFloor a d % 512 = 79) := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  have low : r < 3 ^ (d - 2) := phase
  have pos_r : 0 < r := two_pow_ternary_remainder_positive denom
  have enough : 3 ≤ d := by
    by_contra! small
    rw [show d - 2 = 0 by omega, pow_zero] at low
    omega
  intro excluded
  change p % 256 = 15 ∨ p % 512 = 79 at excluded
  have residue : p % 64 = 15 := by rcases excluded with h | h <;> omega
  let u := p / 64
  have form : p = 64 * u + 15 := by dsimp only [u]; omega
  have pos_p : 0 < p := by rw [form]; omega
  have numerator : 5 ≤ a := by
    have den_size : 27 ≤ (3 : Nat) ^ d :=
      Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) enough
    have num_size : (3 : Nat) ^ d ≤ 2 ^ a := by
      change 1 ≤ (2 : Nat) ^ a / 3 ^ d at pos_p
      simpa only [Nat.one_mul] using
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (3 : Nat)))).mp pos_p
    by_contra! small
    have high : (2 : Nat) ^ a ≤ 16 :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : a ≤ 4)
    omega
  let digit := r / 3 ^ (d - 3)
  have cap : digit ≤ 2 := by
    rw [show d - 2 = (d - 3) + 1 by omega, Nat.pow_succ'] at low
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr low)
  have raw : dyadicTernaryFloor a (d - 3) = 27 * p + digit := by
    have eq := dyadic_ternary_floor_split a (d - 3) 3
    rwa [show d - 3 + 3 = d by omega] at eq
  have adjacent : dyadicTernaryFloor (a - 5) (d - 3) + 1 = 54 * u + 13 := by
    rw [← dyadic_ternary_floor_prefix numerator, raw, form]
    generalize hd : digit = z at cap ⊢
    omega
  have same := checkedPath_sound label halve odd_step
    (word := [.odd, .odd, .odd, .odd, .half, .half, .inverseOdd])
    (show checkedPath (64, 15) [.odd, .odd, .odd, .odd, .half, .half, .inverseOdd] =
      some (54, 13) by decide) u
  change label (64 * u + 15) = label (54 * u + 13) at same
  rw [← form, bad] at same
  have near_pos : 0 < dyadicTernaryFloor (a - 5) (d - 3) := by omega
  have good := smaller (d - 3) (by omega) (a - 5) near_pos
  have half := halve ((54 * u + 13) / 2)
  rw [show 2 * ((54 * u + 13) / 2) = dyadicTernaryFloor (a - 5) (d - 3) by omega, good] at half
  have allowed := odd_false_with_true_half_suffix label halve odd_step (by omega) same.symm half.symm
  rw [form] at excluded
  rcases excluded with h | h <;> rcases allowed with j | j | j <;> omega

#print axioms ternary_floor_ninth_avoids_aligned_half_classes

end CollatzResearch
