import SignedAffineTranslation
import PowerOffsetExit

namespace CollatzResearch

/-- A signed match with unequal clocks transports to ordinary starts after
removing the corresponding binary factors from `3^m + 7`. -/
theorem signed_quotient_meets_higher_power {m r d a b s c : Nat}
    (deep : (2 : Nat) ^ (s + b) ∣ 3 ^ m + 7)
    (room : c ≤ 3 ^ a * 2 ^ s)
    (reference : (scaledShortcut 1)^[s] (-(c : Int)) =
      (scaledShortcut 1)^[s + b] ((d : Int) - 7 * 3 ^ r))
    (slope : a + signedShortcutOddCount 1 s (-(c : Int)) =
      r + signedShortcutOddCount 1 (s + b) ((d : Int) - 7 * 3 ^ r)) :
    (shortcut^[s]) (3 ^ a * (((3 : Nat) ^ m + 7) / 2 ^ b) - c) =
      (shortcut^[s + b]) (3 ^ (m + r) + d) := by
  obtain ⟨q, source⟩ := deep
  have q_positive : 0 < q := by
    by_contra! zero
    rw [show q = 0 by omega, Nat.mul_zero] at source
    exact (Nat.succ_ne_zero (3 ^ m + 6)) source
  have split : (3 : Nat) ^ m + 7 = 2 ^ b * (2 ^ s * q) := by
    rw [source, pow_add]
    ring
  have quotient : ((3 : Nat) ^ m + 7) / 2 ^ b = 2 ^ s * q := by
    rw [split, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [quotient]
  have left_room : c ≤ (3 : Nat) ^ a * (2 ^ s * q) := by
    rw [← Nat.mul_assoc]
    exact room.trans (Nat.le_mul_of_pos_right _ q_positive)
  have left_form : (↑(3 ^ a * (2 ^ s * q) - c : Nat) : Int) =
      -(c : Int) + 2 ^ s * (3 ^ a * (q : Int)) := by
    rw [Int.natCast_sub left_room]
    push_cast
    ring
  have source_int : (3 : Int) ^ m + 7 = 2 ^ (s + b) * (q : Int) := by exact_mod_cast source
  have right_form : (↑(3 ^ (m + r) + d : Nat) : Int) =
      ((d : Int) - 7 * 3 ^ r) + 2 ^ (s + b) * (3 ^ r * (q : Int)) := by
    push_cast
    rw [pow_add]
    calc
      _ = ((d : Int) - 7 * 3 ^ r) + 3 ^ r * ((3 : Int) ^ m + 7) := by ring
      _ = _ := by rw [source_int]; ring
  have left := shortcut_affine_from_signed (t := s) left_form
  have right := shortcut_affine_from_signed (t := s + b) right_form
  apply Int.ofNat_inj.mp
  rw [left, right, reference]
  have coefficient_left : (3 : Int) ^ signedShortcutOddCount 1 s (-(c : Int)) * (3 ^ a * q) =
      3 ^ (a + signedShortcutOddCount 1 s (-(c : Int))) * q := by rw [pow_add]; ring
  have coefficient_right :
      (3 : Int) ^ signedShortcutOddCount 1 (s + b) ((d : Int) - 7 * 3 ^ r) * (3 ^ r * q) =
      3 ^ (r + signedShortcutOddCount 1 (s + b) ((d : Int) - 7 * 3 ^ r)) * q := by rw [pow_add]; ring
  rw [coefficient_left, coefficient_right, slope]

theorem higher_power_three_meets_half_minus_five {m : Nat} (deep : (2 : Nat) ^ 11 ∣ 3 ^ m + 7) :
    (shortcut^[10]) (((3 : Nat) ^ m + 7) / 2 - 5) = (shortcut^[11]) (3 ^ (m + 3) + 1) := by
  simpa only [pow_zero, Nat.one_mul, pow_one, Nat.reduceAdd] using signed_quotient_meets_higher_power
    (r := 3) (d := 1) (a := 0) (b := 1) (s := 10) (c := 5) deep (by decide) (by decide) (by decide)

theorem same_power_meets_half_minus_four {m : Nat} (deep : (2 : Nat) ^ 4 ∣ 3 ^ m + 7) :
    (shortcut^[3]) (((3 : Nat) ^ m + 7) / 2 - 4) = (shortcut^[4]) (3 ^ m + 1) := by
  simpa only [pow_zero, Nat.one_mul, pow_one, Nat.add_zero, Nat.reduceAdd] using signed_quotient_meets_higher_power
    (r := 0) (d := 1) (a := 0) (b := 1) (s := 3) (c := 4) deep (by decide) (by decide) (by decide)

theorem higher_power_four_meets_thirty_second_minus_six {m : Nat} (deep : (2 : Nat) ^ 17 ∣ 3 ^ m + 7) :
    (shortcut^[12]) (((3 : Nat) ^ m + 7) / 32 - 6) = (shortcut^[17]) (3 ^ (m + 4) + 1) := by
  simpa only [pow_zero, Nat.one_mul, Nat.reducePow, Nat.reduceAdd] using signed_quotient_meets_higher_power
    (r := 4) (d := 1) (a := 0) (b := 5) (s := 12) (c := 6) deep (by decide) (by decide) (by decide)

theorem higher_power_six_meets_shifted_binary_quotient {m : Nat} (deep : (2 : Nat) ^ 36 ∣ 3 ^ m + 7) :
    (shortcut^[24]) (((3 : Nat) ^ m + 7) / 4096 - 6) = (shortcut^[36]) (3 ^ (m + 6) + 1) := by
  simpa only [pow_zero, Nat.one_mul, Nat.reducePow, Nat.reduceAdd] using signed_quotient_meets_higher_power
    (r := 6) (d := 1) (a := 0) (b := 12) (s := 24) (c := 6) deep (by decide) (by decide) (by decide)

/-- When the binary valuation is a multiple of three, the two power
orbits are adjacent immediately after the complete signed periods. -/
theorem power_offsets_become_adjacent_after_complete_cycles {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 8 ^ (k + 1) * w) (odd : w % 2 = 1) :
    let b := ((9 : Nat) ^ (k + 1) * w - 5) / 2
    (shortcut^[3 * (k + 1) + 1]) (3 ^ m + 2) = b ∧
      (shortcut^[3 * (k + 1) + 1]) (3 ^ (m + 1) + 1) = b - 1 := by
  let a := (9 : Nat) ^ (k + 1) * w
  have w_pos : 0 < w := by omega
  have a_size : 9 ≤ a := calc
    _ ≤ (9 : Nat) ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < (9 : Nat)) (by omega : 1 ≤ k + 1)
    _ ≤ a := Nat.le_mul_of_pos_right _ w_pos
  have a_odd : a % 2 = 1 := Nat.odd_iff.mp
    ((show Odd (9 : Nat) by decide).pow.mul (Nat.odd_iff.mpr odd))
  have start : (3 : Nat) ^ m + 2 = 8 ^ (k + 1) * w - 5 := calc
    _ = (3 ^ m + 7) - 5 := (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
    _ = _ := congrArg (fun n : Nat => n - 5) factor
  have direct : (shortcut^[3 * (k + 1)]) ((3 : Nat) ^ m + 2) = a - 5 := by
    rw [start, shortcut_three_cycle_lift _ _ w_pos]
  have factor_int : (3 : Int) ^ m + 7 = 8 ^ (k + 1) * (w : Int) := by exact_mod_cast factor
  have upper : (↑(3 ^ (m + 1) + 1 : Nat) : Int) = -20 + 2 ^ 3 * (3 * (8 ^ k * (w : Int))) := by
    push_cast
    rw [pow_succ (3 : Int) m]
    calc
      _ = -20 + 3 * ((3 : Int) ^ m + 7) := by ring
      _ = _ := by rw [factor_int, pow_succ]; ring
  have after_three := shortcut_affine_from_signed (t := 3) upper
  rw [show (scaledShortcut 1)^[3] (-20) = -7 by decide,
    show signedShortcutOddCount 1 3 (-20) = 1 by decide, pow_one] at after_three
  have after_three_form : ((shortcut^[3]) ((3 : Nat) ^ (m + 1) + 1) : Int) =
      -7 + 8 ^ k * (9 * (w : Int)) := by rw [after_three]; ring
  let n := (shortcut^[3]) ((3 : Nat) ^ (m + 1) + 1)
  have carry : ((shortcut^[3 * k]) n : Int) = -7 + 9 ^ k * (9 * (w : Int)) := by
    have cast_transport : (scaledShortcut 1)^[3 * k] (n : Int) = ((shortcut^[3 * k]) n : Int) := by
      simpa only [one_mul] using iterate_scaled_nat (q := 1) (by decide) (3 * k) n
    rw [← cast_transport, show (n : Int) = -7 + 8 ^ k * (9 * (w : Int)) from after_three_form,
      scaledShortcut_three_cycle_at_seven]
  have other : (shortcut^[3 * (k + 1)]) ((3 : Nat) ^ (m + 1) + 1) = a - 7 := by
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, Function.iterate_add_apply]
    apply Int.ofNat_inj.mp
    rw [show ((shortcut^[3 * k]) n : Int) = -7 + 9 ^ k * (9 * (w : Int)) from carry,
      Int.natCast_sub (by omega : 7 ≤ a)]
    dsimp only [a]
    push_cast
    rw [pow_succ]
    ring
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', direct, other]
  refine ⟨?_, ?_⟩
  · rw [shortcut, if_pos (by omega : (a - 5) % 2 = 0)]
  · rw [shortcut, if_pos (by omega : (a - 7) % 2 = 0)]
    omega

#print axioms signed_quotient_meets_higher_power
#print axioms higher_power_three_meets_half_minus_five
#print axioms same_power_meets_half_minus_four
#print axioms higher_power_four_meets_thirty_second_minus_six
#print axioms higher_power_six_meets_shifted_binary_quotient
#print axioms power_offsets_become_adjacent_after_complete_cycles

end CollatzResearch
