import TerminalChargeObstruction
import SevenDigitReachability

namespace CollatzResearch

private abbrev allowedTerminalPreimage (z : Nat) (b : AffineBranch) : Prop :=
  b.1 % 18 = 0 ∧ b.1 ≤ 52488 ∧ b.2 % 2 = 0 ∧ b.2 % 3 = 1 ∧ b.2 % 9 ≠ 1 ∧
    (b.1 = 52488 → b.2 < 24 * z - 26)

private def sevenTerminalCounts (k s h : Nat) : Bool :=
  if 0 < s ∧ s + h ≤ 12 ∧ (2 : Nat) ^ (s + h) ≤ 8 * 3 ^ (s - 1) then
    let z := 81 * k + 53
    (reverseShiftBranches (19683, 9 * (z - 1)) 12 s h).all fun b =>
      decide (allowedTerminalPreimage z b → k = 16 ∨ k = 25)
  else true

private def sevenTerminalClass (k : Nat) : Bool :=
  (List.range 8).all fun s => (List.range 13).all (sevenTerminalCounts k s)

private theorem seven_terminal_table : (List.range 27).all sevenTerminalClass = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26].all
    sevenTerminalClass = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem intercept_mod_of_multiple_slope {b : AffineBranch} {d : Nat} (t : Nat) (slope : b.1 % d = 0) :
    affineValue b t % d = b.2 % d := by
  rw [affineValue, Nat.add_mod, Nat.mul_mod, slope, Nat.zero_mul]
  simp

/-- Any possible last unit charge at seven ternary digits forces one of two
classes of the normalized starting intercept. -/
theorem seven_digit_last_charge_class {z : Nat} {c : AffineBranch} (residue : z % 81 = 53)
    (positive : 0 < c.1) (sixth : c.1 % 6 = 0) (odd : c.2 % 2 = 1) (unit : c.2 % 3 ≠ 0)
    (bound : c.1 ≤ 17496) (smaller : c.2 < 8 * z - 9)
    (normal : AffineNormalizes (3 * c.1, 3 * c.2) (19683, 9 * z - 10)) :
    ∃ t, z = 2187 * t + 1349 ∨ z = 2187 * t + 2078 := by
  have normal' : AffineNormalizes (3 * c.1, 3 * c.2) (9 * 3 ^ 7, 9 * z - 10) := normal
  obtain ⟨s, h, sp, sm, budget, slopes, trace⟩ :=
    terminal_ninefold_trace (l := 7) (by omega) positive sixth odd bound normal'
  have clock : s + h ≤ 12 := by
    by_contra long
    have low : (2 : Nat) ^ 13 ≤ 2 ^ (s + h) := Nat.pow_le_pow_right (by decide) (by omega)
    have high : (3 : Nat) ^ (s - 1) ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    have gap : (2 : Nat) ^ 13 ≤ 8 * 3 ^ 6 := low.trans (budget.trans (Nat.mul_le_mul_left 8 high))
    exact (by decide : ¬ ((2 : Nat) ^ 13 ≤ 8 * 3 ^ 6)) gap
  let t := z / 2187
  let k := (z % 2187) / 81
  let B := 81 * k + 53
  have kmax : k < 27 := by dsimp only [k]; omega
  have zmod : (z % 2187) % 81 = 53 := by
    rw [Nat.mod_mod_of_dvd _ (show 81 ∣ 2187 by decide), residue]
  have form : z = 2187 * t + B := by dsimp only [t, k, B]; omega
  have Bpos : 2 ≤ B := by dsimp only [B]; omega
  have seed : affineValue (19683, 9 * (B - 1)) t = 9 * (z - 1) := by
    change 19683 * t + 9 * (B - 1) = 9 * (z - 1)
    omega
  have powers : (3 : Nat) ^ (s + 0) ∣ 19683 := by
    change (3 : Nat) ^ (s + 0) ∣ 3 ^ 9
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨b, member, value, _, _⟩ := reverse_shift_branches_complete trace seed (by omega)
    (fuel := 12) (r := 0) clock powers
  have bslope : b.1 = 3 * c.1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := s))
    exact (reverse_shift_branch_slope member).trans slopes.symm
  have modulo_two := intercept_mod_of_multiple_slope t (b := b) (d := 2) (by omega)
  have modulo_three := intercept_mod_of_multiple_slope t (b := b) (d := 3) (by omega)
  have modulo_nine := intercept_mod_of_multiple_slope t (b := b) (d := 9) (by omega)
  have guard : allowedTerminalPreimage B b := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro equal
    change b.1 * t + b.2 = 3 * c.2 + 1 at value
    rw [equal] at value
    omega
  have row : sevenTerminalClass k = true := List.all_eq_true.mp seven_terminal_table k (List.mem_range.mpr kmax)
  have rows := List.all_eq_true.mp row s (List.mem_range.mpr (by omega))
  have column := List.all_eq_true.mp rows h (List.mem_range.mpr (by omega))
  simp only [sevenTerminalCounts, if_pos (And.intro sp (And.intro clock budget))] at column
  have checked := of_decide_eq_true (List.all_eq_true.mp column b member)
  rcases checked guard with hk | hk
  · exact ⟨t, Or.inl (by dsimp only [B] at form; omega)⟩
  · exact ⟨t, Or.inr (by dsimp only [B] at form; omega)⟩

/-- The ninefold residual at seven ternary digits has no ranked unit
comparison at any admissible intercept. -/
theorem no_seven_digit_ninefold_ranked_comparison (z : Nat) (residue : z % 81 = 53) :
    ¬ HasRankedUnitComparison (17496, 8 * z - 9) (2187, z) (19683, 9 * z - 10) := by
  intro comparison
  obtain ⟨word, charges, guards, accepted⟩ := comparison
  have final := AffineNormalizes.done (branch := (19683, 9 * z - 10)) (by exact (by decide : 19683 % 2 = 1))
  rcases checked_comparison_word_ordinary_suffix accepted with ⟨path, direct⟩ | ⟨c, member, path, tail⟩
  · have start := AffineNormalizes.done (branch := (2187, z)) (by exact (by decide : 2187 % 2 = 1))
    have common := (affine_normalizes_along_path direct).mp start
    have impossible : 2187 = 19683 := congrArg Prod.fst (affine_normal_form_unique common final)
    omega
  · obtain ⟨positive, sixth, unit, bound, smaller⟩ := guards c member
    obtain ⟨t, family⟩ := seven_digit_last_charge_class residue positive sixth (by omega) (by omega)
      bound smaller ((affine_normalizes_along_path tail).mpr final)
    exact seven_digit_ninefold_avoids_two_terminal_classes t z family ⟨word, charges, guards, accepted⟩

end CollatzResearch

#print axioms CollatzResearch.seven_digit_last_charge_class
#print axioms CollatzResearch.no_seven_digit_ninefold_ranked_comparison
