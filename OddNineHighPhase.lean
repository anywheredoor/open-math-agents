import OddNineOffsetDescent
import PowerOneShiftedJoins

namespace CollatzResearch

private theorem nine_upper_two_shortcuts (a : Nat) :
    (shortcut^[2]) (9 * (4 * a) + 2) = 9 * (3 * a) + 2 := by
  have half : shortcut (9 * (4 * a) + 2) = 18 * a + 1 := by
    rw [shortcut, if_pos (by omega : (9 * (4 * a) + 2) % 2 = 0)]
    omega
  have odd : shortcut (18 * a + 1) = 9 * (3 * a) + 2 := by
    rw [shortcut, if_neg (by omega : (18 * a + 1) % 2 ≠ 0)]
    omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, half, odd]

theorem nine_upper_half_odd_runs (j a : Nat) :
    (shortcut^[2 * j]) (9 * ((4 : Nat) ^ j * a) + 2) = 9 * ((3 : Nat) ^ j * a) + 2 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, Function.iterate_add_apply, pow_succ' (4 : Nat), Nat.mul_assoc,
      nine_upper_two_shortcuts]
    rw [show 3 * (4 ^ j * a) = 4 ^ j * (3 * a) by ac_rfl, ih, pow_succ (3 : Nat), Nat.mul_assoc]

/-- The upper branch and a dyadic ancestor of the lower branch lead to
the two sides of a common smaller comparison. -/
theorem odd_nine_ancestral_paths (j t u : Nat) (positive : 0 < u) :
    let b := (3 : Nat) ^ j * (2 ^ t * u)
    (shortcut^[2 * j]) (9 * ((2 : Nat) ^ (2 * j + t) * u) + 2) = 9 * b + 2 ∧
      (shortcut^[j]) (9 * ((2 : Nat) ^ (j + t) * u) - 1) = 9 * b - 1 ∧
      (shortcut^[t]) (9 * b - 1) = 3 ^ (j + t + 2) * u - 1 := by
  let b := (3 : Nat) ^ j * (2 ^ t * u)
  have split : (2 : Nat) ^ (2 * j + t) * u = (4 : Nat) ^ j * (2 ^ t * u) := by
    rw [pow_add (2 : Nat) (2 * j), pow_mul, Nat.mul_assoc]
    rfl
  have z_pos := Nat.mul_pos (Nat.two_pow_pos t) positive
  constructor
  · rw [split, nine_upper_half_odd_runs]
  constructor
  · have scale : 9 * ((2 : Nat) ^ (j + t) * u) = 2 ^ j * (9 * (2 ^ t * u)) := by
      rw [pow_add (2 : Nat) j t]
      ac_rfl
    rw [scale, all_odd_stretch (Nat.mul_pos (by decide) z_pos)]
    congr 1
    change 3 ^ j * (9 * (2 ^ t * u)) = 9 * (3 ^ j * (2 ^ t * u))
    ac_rfl
  · have scale : 9 * b = (2 : Nat) ^ t * (9 * (3 ^ j * u)) := by dsimp only [b]; ac_rfl
    rw [scale, all_odd_stretch (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) positive))]
    congr 1
    rw [pow_add (3 : Nat) (j + t) 2, pow_add (3 : Nat) j t]
    change 3 ^ t * (9 * (3 ^ j * u)) = (3 ^ j * 3 ^ t * 9) * u
    ac_rfl

def oddNinePhaseOneJoinRows : List (Nat × Nat) :=
  [(8, 185), (9, 121), (9, 237), (10, 473), (10, 761), (10, 877),
    (11, 265), (11, 505), (11, 1453), (11, 1645), (11, 1753), (11, 1757)]

private theorem odd_nine_phase_one_rows_checked : ∀ row ∈ oddNinePhaseOneJoinRows,
    row.2 < 2 ^ row.1 ∧ powerOneShiftedJoinCheck 1 1 0 1 row.1 row.2 = true := by decide

theorem odd_nine_phase_one_join {T : Nat} {row : Nat × Nat}
    (listed : row ∈ oddNinePhaseOneJoinRows) (bits : T % 2 ^ row.1 = row.2) :
    (shortcut^[row.1]) (3 * T - 1) = (shortcut^[row.1]) (T - 1) := by
  obtain ⟨bound, check⟩ := odd_nine_phase_one_rows_checked _ listed
  have lifted : powerOneShiftedJoinCheck 1 1 0 1 row.1 T = true := by
    simpa only [powerOneShiftedJoinCheck, Nat.mod_eq_of_lt bound, bits] using check
  simpa only [pow_one, pow_zero, Nat.one_mul] using power_one_shifted_join_sound lifted

#print axioms odd_nine_ancestral_paths
#print axioms odd_nine_phase_one_join

end CollatzResearch
