import SignedAffineTranslation

namespace CollatzResearch

private theorem join_shifted_multiple_at_residue {t c r x point slope : Nat} (room : c ≤ r)
    (residue : x % 2 ^ t = r)
    (start_left : (shortcut^[t]) (729 * r - c) = point)
    (start_right : (shortcut^[t]) (r - c) = point)
    (next_left : (shortcut^[t]) ((729 * r - c) + 2 ^ t) = point + slope)
    (next_right : (shortcut^[t]) ((r - c) + 2 ^ t) = point + 729 * slope) :
    (shortcut^[t]) (729 * x - c) = (shortcut^[t]) (x - c) := by
  let z := x / 2 ^ t
  have form : x = r + 2 ^ t * z := by rw [← residue]; exact (Nat.mod_add_div _ _).symm
  obtain ⟨a, _, left⟩ := iterate_translate t (729 * r - c)
  obtain ⟨b, _, right⟩ := iterate_translate t (r - c)
  have left_slope : a = slope := by
    have at_one := left 1
    rw [Nat.mul_one, Nat.mul_one, start_left, next_left] at at_one
    omega
  have right_slope : b = 729 * slope := by
    have at_one := right 1
    rw [Nat.mul_one, Nat.mul_one, start_right, next_right] at at_one
    omega
  have left_start : 729 * x - c = (729 * r - c) + 2 ^ t * (729 * z) := by
    have sum : 729 * x = 2 ^ t * (729 * z) + 729 * r := by rw [form]; ring
    rw [sum, Nat.add_sub_assoc (by omega : c ≤ 729 * r), Nat.add_comm]
  have right_start : x - c = (r - c) + 2 ^ t * z := by
    rw [form, Nat.add_comm r, Nat.add_sub_assoc room, Nat.add_comm]
  rw [left_start, right_start, left, right, start_left, start_right, left_slope, right_slope]
  ring

private theorem follow_seven_cycles {k n : Nat} {u : Int} (start : (n : Int) = -7 + 8 ^ k * u) :
    ((shortcut^[3 * k]) n : Int) = -7 + 9 ^ k * u := by
  have cast_transport : (scaledShortcut 1)^[3 * k] (n : Int) = ((shortcut^[3 * k]) n : Int) := by
    simpa only [one_mul] using iterate_scaled_nat (q := 1) (by decide) (3 * k) n
  rw [← cast_transport, start, scaledShortcut_three_cycle_at_seven]

private theorem power_offset_cofactor_large {m a k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ a * w) : 7 ≤ (3 : Nat) ^ 101 * 9 ^ k * w := by
  have positive : 0 < w := by
    by_contra! zero
    rw [show w = 0 by omega, Nat.mul_zero] at factor
    exact (Nat.succ_ne_zero (3 ^ m + 6)) factor
  calc
    _ ≤ (3 : Nat) ^ 101 := by decide
    _ ≤ (3 : Nat) ^ 101 * 9 ^ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    _ ≤ _ := Nat.le_mul_of_pos_right _ positive

set_option maxRecDepth 5000 in
theorem power_offsets_at_aligned_seven_phase {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * w) :
    let x := (3 : Nat) ^ 101 * 9 ^ k * w
    (shortcut^[3 * k + 160]) (3 ^ m + 2) = 729 * x - 7 ∧
      (shortcut^[3 * k + 160]) (3 ^ (m + 33) + 1) = x - 7 := by
  let x := (3 : Nat) ^ 101 * 9 ^ k * w
  have x_large : 7 ≤ x := power_offset_cofactor_large factor
  have factor_int : (3 : Int) ^ m + 7 = 2 ^ (160 + 3 * k) * (w : Int) := by exact_mod_cast factor
  have split : (2 : Int) ^ (160 + 3 * k) * w = 2 ^ 160 * (8 ^ k * w) := by
    rw [pow_add, pow_mul, mul_assoc]
    rfl
  have left_start : (↑((3 : Nat) ^ m + 2) : Int) = -5 + 2 ^ 160 * (8 ^ k * w) := by
    push_cast
    change (3 : Int) ^ m + 2 = -5 + 2 ^ 160 * (8 ^ k * w)
    rw [← split, ← factor_int]
    ring
  have right_start : (↑((3 : Nat) ^ (m + 33) + 1) : Int) =
      (1 - 7 * 3 ^ 33) + 2 ^ 160 * (3 ^ 33 * (8 ^ k * w)) := by
    push_cast
    rw [pow_add]
    calc
      _ = (1 - 7 * 3 ^ 33) + 3 ^ 33 * ((3 : Int) ^ m + 7) := by ring
      _ = _ := by rw [factor_int, split]; ring
  have left_at := shortcut_affine_from_signed (t := 160) left_start
  have right_at := shortcut_affine_from_signed (t := 160) right_start
  rw [show (scaledShortcut 1)^[160] (-5) = -7 by decide,
    show signedShortcutOddCount 1 160 (-5) = 107 by decide] at left_at
  rw [show (scaledShortcut 1)^[160] (1 - 7 * 3 ^ 33) = -7 by decide,
    show signedShortcutOddCount 1 160 (1 - 7 * 3 ^ 33) = 68 by decide] at right_at
  have left_rearranged : ((shortcut^[160]) ((3 : Nat) ^ m + 2) : Int) =
      -7 + 8 ^ k * (3 ^ 107 * (w : Int)) := by rw [left_at]; ring
  have right_rearranged : ((shortcut^[160]) ((3 : Nat) ^ (m + 33) + 1) : Int) =
      -7 + 8 ^ k * (3 ^ 101 * (w : Int)) := by
    rw [right_at, show (3 : Int) ^ 101 = 3 ^ 68 * 3 ^ 33 from pow_add 3 68 33]
    ring
  have left_at_exit := follow_seven_cycles left_rearranged
  have right_at_exit := follow_seven_cycles right_rearranged
  have left_value : (shortcut^[3 * k + 160]) ((3 : Nat) ^ m + 2) = 729 * x - 7 := by
    rw [Function.iterate_add_apply]
    apply Int.ofNat_inj.mp
    rw [Int.natCast_sub (by omega : 7 ≤ 729 * x)]
    push_cast
    rw [left_at_exit, show (3 : Int) ^ 107 = 729 * 3 ^ 101 by decide]
    unfold x
    push_cast
    ring
  have right_value : (shortcut^[3 * k + 160]) ((3 : Nat) ^ (m + 33) + 1) = x - 7 := by
    rw [Function.iterate_add_apply]
    apply Int.ofNat_inj.mp
    rw [Int.natCast_sub (by omega : 7 ≤ x), right_at_exit]
    unfold x
    push_cast
    ring
  exact ⟨left_value, right_value⟩

/-- After the variable signed-cycle prefix, the indicated ordinary arms
meet in twelve more shortcuts. -/
theorem power_plus_two_meets_power_plus_one_thirty_three_above {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * w)
    (residue : (3 ^ 101 * 9 ^ k * w : Nat) % 4096 = 3993) :
    (shortcut^[12 + 3 * k + 160]) (3 ^ m + 2) =
      (shortcut^[12 + 3 * k + 160]) (3 ^ (m + 33) + 1) := by
  let x := (3 : Nat) ^ 101 * 9 ^ k * w
  obtain ⟨left_value, right_value⟩ := power_offsets_at_aligned_seven_phase factor
  have joins := join_shifted_multiple_at_residue (t := 12) (c := 7) (r := 3993) (point := 2132) (slope := 3)
    (x := x) (by decide) residue (by decide) (by decide) (by decide) (by decide)
  rw [Nat.add_assoc 12]
  calc
    _ = (shortcut^[12]) (729 * x - 7) := by rw [Function.iterate_add_apply, left_value]
    _ = (shortcut^[12]) (x - 7) := joins
    _ = _ := by rw [Function.iterate_add_apply, right_value]

private theorem shortcut_seven_to_ten {x : Nat} (size : 4 ≤ x) :
    shortcut (2 * x - 7) = 3 * x - 10 := by
  rw [shortcut, if_neg (by omega)]
  omega

theorem power_offsets_at_aligned_ten_phase {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 1) * w) :
    let x := (3 : Nat) ^ 101 * 9 ^ k * w
    (shortcut^[1 + (3 * k + 160)]) (3 ^ m + 2) = 729 * (3 * x) - 10 ∧
      (shortcut^[1 + (3 * k + 160)]) (3 ^ (m + 33) + 1) = 3 * x - 10 := by
  let x := (3 : Nat) ^ 101 * 9 ^ k * w
  have bound : 4 ≤ x := (by decide : 4 ≤ 7).trans (power_offset_cofactor_large (k := k) factor)
  have before : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * (2 * w) := by
    rw [factor, pow_succ, Nat.mul_assoc]
  obtain ⟨left_value, right_value⟩ := power_offsets_at_aligned_seven_phase (k := k) (w := 2 * w) before
  have coefficient : (3 : Nat) ^ 101 * 9 ^ k * (2 * w) = 2 * x := by dsimp only [x]; ring
  rw [coefficient] at left_value right_value
  have left_phase : (shortcut^[1 + (3 * k + 160)]) ((3 : Nat) ^ m + 2) = 729 * (3 * x) - 10 := by
    rw [Function.iterate_add_apply, Function.iterate_one, left_value,
      show 729 * (2 * x) = 2 * (729 * x) by ring, shortcut_seven_to_ten (by omega),
      show 3 * (729 * x) = 729 * (3 * x) by ring]
  have right_phase : (shortcut^[1 + (3 * k + 160)]) ((3 : Nat) ^ (m + 33) + 1) = 3 * x - 10 := by
    rw [Function.iterate_add_apply, Function.iterate_one, right_value, shortcut_seven_to_ten bound]
  exact ⟨left_phase, right_phase⟩

/-- The next signed phase gives a second adaptive comparison, with a
thirteen-shortcut common tail. -/
theorem power_plus_two_meets_higher_power_at_ten_phase {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 1) * w)
    (residue : (3 * (3 ^ 101 * 9 ^ k * w) : Nat) % 8192 = 1783) :
    (shortcut^[14 + 3 * k + 160]) (3 ^ m + 2) =
      (shortcut^[14 + 3 * k + 160]) (3 ^ (m + 33) + 1) := by
  let x := (3 : Nat) ^ 101 * 9 ^ k * w
  obtain ⟨left_phase, right_phase⟩ := power_offsets_at_aligned_ten_phase factor
  have joins := join_shifted_multiple_at_residue (t := 13) (c := 10) (r := 1783) (point := 476) (slope := 3)
    (x := 3 * x) (by decide) residue (by decide) (by decide) (by decide) (by decide)
  rw [show 14 + 3 * k + 160 = 13 + (1 + (3 * k + 160)) by omega]
  calc
    _ = (shortcut^[13]) (729 * (3 * x) - 10) := by rw [Function.iterate_add_apply, left_phase]
    _ = (shortcut^[13]) (3 * x - 10) := joins
    _ = _ := by rw [Function.iterate_add_apply, right_phase]

private theorem shortcut_seven_to_five {x : Nat} (size : 2 ≤ x) :
    (shortcut^[2]) (4 * x - 7) = 3 * x - 5 := by
  rw [Function.iterate_succ_apply, Function.iterate_one,
    show 4 * x = 2 * (2 * x) by omega, shortcut_seven_to_ten (by omega),
    shortcut, if_pos (by omega)]
  omega

theorem power_offsets_at_aligned_five_phase {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 2) * w) :
    let x := (3 : Nat) ^ 101 * 9 ^ k * w
    (shortcut^[2 + (3 * k + 160)]) (3 ^ m + 2) = 729 * (3 * x) - 5 ∧
      (shortcut^[2 + (3 * k + 160)]) (3 ^ (m + 33) + 1) = 3 * x - 5 := by
  let x := (3 : Nat) ^ 101 * 9 ^ k * w
  have bound : 2 ≤ x := (by decide : 2 ≤ 7).trans (power_offset_cofactor_large (k := k) factor)
  have before : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * (4 * w) := by
    rw [factor, pow_add, Nat.mul_assoc]
    rfl
  obtain ⟨left_value, right_value⟩ := power_offsets_at_aligned_seven_phase (k := k) (w := 4 * w) before
  have coefficient : (3 : Nat) ^ 101 * 9 ^ k * (4 * w) = 4 * x := by dsimp only [x]; ring
  rw [coefficient] at left_value right_value
  have left_phase : (shortcut^[2 + (3 * k + 160)]) ((3 : Nat) ^ m + 2) = 729 * (3 * x) - 5 := by
    rw [Function.iterate_add_apply, left_value,
      show 729 * (4 * x) = 4 * (729 * x) by ring, shortcut_seven_to_five (by omega),
      show 3 * (729 * x) = 729 * (3 * x) by ring]
  have right_phase : (shortcut^[2 + (3 * k + 160)]) ((3 : Nat) ^ (m + 33) + 1) = 3 * x - 5 := by
    rw [Function.iterate_add_apply, right_value, shortcut_seven_to_five bound]
  exact ⟨left_phase, right_phase⟩

/-- In the remaining phase the two arms meet on a fourteen-shortcut tail. -/
theorem power_plus_two_meets_higher_power_at_five_phase {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 2) * w)
    (residue : (3 * (3 ^ 101 * 9 ^ k * w) : Nat) % 16384 = 3713) :
    (shortcut^[16 + 3 * k + 160]) (3 ^ m + 2) =
      (shortcut^[16 + 3 * k + 160]) (3 ^ (m + 33) + 1) := by
  let x := (3 : Nat) ^ 101 * 9 ^ k * w
  obtain ⟨left_phase, right_phase⟩ := power_offsets_at_aligned_five_phase factor
  have joins := join_shifted_multiple_at_residue (t := 14) (c := 5) (r := 3713) (point := 1487) (slope := 9)
    (x := 3 * x) (by decide) residue (by decide) (by decide) (by decide) (by decide)
  rw [show 16 + 3 * k + 160 = 14 + (2 + (3 * k + 160)) by omega]
  calc
    _ = (shortcut^[14]) (729 * (3 * x) - 5) := by rw [Function.iterate_add_apply, left_phase]
    _ = (shortcut^[14]) (3 * x - 5) := joins
    _ = _ := by rw [Function.iterate_add_apply, right_phase]

#print axioms power_plus_two_meets_power_plus_one_thirty_three_above
#print axioms power_plus_two_meets_higher_power_at_ten_phase
#print axioms power_plus_two_meets_higher_power_at_five_phase

set_option maxRecDepth 5000 in
/-- The higher offset-one comparison comes from the original signed
cofactor with nine binary factors removed. -/
theorem higher_power_plus_one_meets_shifted_binary_prefix {m : Nat}
    (deep : (2 : Nat) ^ 160 ∣ 3 ^ m + 7) :
    let z := ((3 : Nat) ^ m + 7) / 512
    2 ≤ z ∧ 512 * z = 3 ^ m + 7 ∧
      (shortcut^[160]) (3 ^ (m + 33) + 1) = (shortcut^[151]) (z - 5) := by
  obtain ⟨q, source⟩ := deep
  have q_pos : 0 < q := by
    by_contra! zero
    rw [show q = 0 by omega, Nat.mul_zero] at source
    exact (Nat.succ_ne_zero (3 ^ m + 6)) source
  have split : (3 : Nat) ^ m + 7 = 512 * (2 ^ 151 * q) := by
    rw [source, show (2 : Nat) ^ 160 = 512 * 2 ^ 151 by decide, Nat.mul_assoc]
  have z_form : ((3 : Nat) ^ m + 7) / 512 = 2 ^ 151 * q := by
    rw [split, Nat.mul_div_cancel_left _ (by decide : 0 < 512)]
  have binary_large : 5 ≤ (2 : Nat) ^ 151 * q :=
    (by decide : 5 ≤ (2 : Nat) ^ 151).trans (Nat.le_mul_of_pos_right _ q_pos)
  have ternary_large : 7 ≤ (3 : Nat) ^ 101 * q :=
    (by decide : 7 ≤ (3 : Nat) ^ 101).trans (Nat.le_mul_of_pos_right _ q_pos)
  have pair_source : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * 0) * q := source
  have right := (power_offsets_at_aligned_seven_phase pair_source).2
  change (shortcut^[160]) ((3 : Nat) ^ (m + 33) + 1) = 3 ^ 101 * q - 7 at right
  have prefix_form : (↑(2 ^ 151 * q - 5 : Nat) : Int) = -5 + 2 ^ 151 * (q : Int) := by
    rw [Int.natCast_sub binary_large]
    push_cast
    ring
  have hit := shortcut_affine_from_signed (t := 151) prefix_form
  rw [show (scaledShortcut 1)^[151] (-5) = -7 by decide,
    show signedShortcutOddCount 1 151 (-5) = 101 by decide] at hit
  dsimp only
  rw [z_form]
  refine ⟨by omega, split.symm, ?_⟩
  apply Int.ofNat_inj.mp
  rw [right, Int.natCast_sub ternary_large, hit]
  push_cast
  ring

#print axioms higher_power_plus_one_meets_shifted_binary_prefix

end CollatzResearch
