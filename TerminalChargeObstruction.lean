import AffineReverseEnumeration
import CanonicalSeparatedCharge

namespace CollatzResearch

private def possibleTripleShift (b : AffineBranch) : Bool :=
  decide ((b.1 % 2 ≠ 0 ∨ b.2 % 2 = 0) ∧ (b.1 % 3 ≠ 0 ∨ b.2 % 3 = 1))

private def expectedTerminalPreimage (b : AffineBranch) : Bool :=
  decide (b = (1944, 1246) ∨ b = (324, 208))

private def checkedTerminalCounts (s h : Nat) : Bool :=
  if 0 < s ∧ (2 : Nat) ^ (s + h) ≤ 8 * 3 ^ (s - 1) then
    (reverseShiftBranches (729, 468) 10 s h).all
      (fun b => !possibleTripleShift b || expectedTerminalPreimage b)
  else true

private theorem terminal_counts_checked :
    (List.range 7).all (fun s => (List.range 5).all (checkedTerminalCounts s)) = true := by
  decide

private theorem constant_mod_of_slope {b : AffineBranch} {d : Nat} (t : Nat) (slope : b.1 % d = 0) :
    affineValue b t % d = b.2 % d := by
  rw [affineValue, Nat.add_mod, Nat.mul_mod, slope, Nat.zero_mul]
  simp

private theorem possible_triple_shift_of_value {b : AffineBranch} {t x : Nat} (value : affineValue b t = x)
    (even : x % 2 = 0) (ternary : x % 3 = 1) : possibleTripleShift b = true := by
  simp only [possibleTripleShift, decide_eq_true_eq]
  constructor
  · by_cases slope : b.1 % 2 = 0
    · exact Or.inr (by rw [← constant_mod_of_slope t slope, value]; exact even)
    · exact Or.inl slope
  · by_cases slope : b.1 % 3 = 0
    · exact Or.inr (by rw [← constant_mod_of_slope t slope, value]; exact ternary)
    · exact Or.inl slope

private theorem terminal_shift_shape {z c s h : Nat} (residue : z % 81 = 53)
    (sp : 0 < s) (smax : s ≤ 6) (hmax : h ≤ 4) (budget : (2 : Nat) ^ (s + h) ≤ 8 * 3 ^ (s - 1))
    (odd : c % 2 = 1) (unit : c % 3 ≠ 0) (smaller : c < 8 * z - 9)
    (trace : AffineShiftSteps (3 * c + 1) (9 * (z - 1)) s h) : False := by
  let t := z / 81
  have form : z = 81 * t + 53 := by dsimp only [t]; omega
  have seed : affineValue (729, 468) t = 9 * (z - 1) := by
    change 729 * t + 468 = 9 * (z - 1)
    omega
  have powers : (3 : Nat) ^ (s + 0) ∣ 729 := by
    change (3 : Nat) ^ (s + 0) ∣ 3 ^ 6
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
  obtain ⟨b, member, value, _, _⟩ := reverse_shift_branches_complete trace seed (by decide)
    (fuel := 10) (r := 0) (by omega) powers
  have counts := List.all_eq_true.mp terminal_counts_checked s (List.mem_range.mpr (by omega))
  have verified := List.all_eq_true.mp counts h (List.mem_range.mpr (by omega))
  simp only [checkedTerminalCounts, if_pos (And.intro sp budget)] at verified
  have row := List.all_eq_true.mp verified b member
  have possible := possible_triple_shift_of_value value (by omega) (by omega)
  have identified : b = (1944, 1246) ∨ b = (324, 208) := by
    simpa only [possible, Bool.not_true, Bool.false_or, expectedTerminalPreimage, decide_eq_true_eq] using row
  rcases identified with rfl | rfl
  · change 1944 * t + 1246 = 3 * c + 1 at value
    omega
  · change 324 * t + 208 = 3 * c + 1 at value
    omega

private theorem even_shift_trace_has_odd {x y s h : Nat} (trace : AffineShiftSteps x y s h)
    (even : x % 2 = 0) (nonempty : 0 < s + h) : 0 < s := by
  cases trace with
  | done => omega
  | odd => omega
  | half step _ => omega

private theorem terminal_halves_bound {i s : Nat} (sp : 0 < s) (smax : s ≤ 6)
    (budget : (2 : Nat) ^ i ≤ 8 * 3 ^ (s - 1)) : i - s ≤ 4 := by
  by_contra high
  have low : (2 : Nat) ^ (s + 5) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  have numeric : ∀ n : Fin 6, (8 : Nat) * 3 ^ n.val < 2 ^ (n.val + 6) := by decide
  have gap := numeric ⟨s - 1, by omega⟩
  have impossible : (2 : Nat) ^ (s - 1 + 6) ≤ 8 * 3 ^ (s - 1) := by
    rw [show s - 1 + 6 = s + 5 by omega]
    exact low.trans budget
  exact (Nat.not_le_of_gt gap) impossible

/-- Normalization of a tripled unit cofactor gives a trace with a slope budget. -/
theorem terminal_ninefold_trace {l z : Nat} {c : AffineBranch} (zpos : 2 ≤ z)
    (positive : 0 < c.1) (sixth : c.1 % 6 = 0) (odd : c.2 % 2 = 1) (bound : c.1 ≤ 8 * 3 ^ l)
    (normal : AffineNormalizes (3 * c.1, 3 * c.2) (9 * 3 ^ l, 9 * z - 10)) :
    ∃ s h, 0 < s ∧ s ≤ l ∧ (2 : Nat) ^ (s + h) ≤ 8 * 3 ^ (s - 1) ∧
      3 * c.1 * 3 ^ s = (9 * 3 ^ l) * 2 ^ (s + h) ∧
      AffineShiftSteps (3 * c.2 + 1) (9 * (z - 1)) s h := by
  have final_slope : (9 * 3 ^ l, 9 * z - 10).1 = 3 ^ (l + 2) := by
    change (9 : Nat) * 3 ^ l = 3 ^ (l + 2)
    rw [pow_add (3 : Nat) l 2, show (3 : Nat) ^ 2 = 9 by decide, Nat.mul_comm]
  obtain ⟨i, s, d, clock, _, total, slope, _, _⟩ := unit_slope_decomposition
    (by omega : 0 < (3 * c.1, 3 * c.2).1) (by omega : 3 ∣ (3 * c.1, 3 * c.2).1) normal final_slope
  have nine : 9 ∣ (2 : Nat) ^ i * 3 ^ d := by rw [← slope]; change 9 ∣ 3 * c.1; omega
  have enough_d : 2 ≤ d := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp
    (coprime_ternary_power_transfer (j := 2) nine)
  have triple_slope : 3 * c.1 = 2 ^ i * 3 ^ d := slope
  have factor_d : (3 : Nat) ^ d = 3 * 3 ^ (d - 1) := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have c_slope : c.1 = 2 ^ i * 3 ^ (d - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [triple_slope, factor_d, Nat.mul_left_comm]
  have i_positive : 0 < i := by
    by_contra absent
    have i0 : i = 0 := by omega
    have power_odd (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    rw [i0, pow_zero, Nat.one_mul] at c_slope
    have parity := power_odd (d - 1)
    rw [← c_slope] at parity
    omega
  have counted := affine_normalization_counted_trace normal slope (by rw [total]; exact final_slope)
  change AffineShiftSteps (3 * c.2 + 1) (9 * z - 10 + 1) s (i - s) at counted
  have sp := even_shift_trace_has_odd counted (by omega) (by omega)
  have total_d : (s - 1) + (d - 1) = l := by omega
  have scaled : (8 : Nat) * 3 ^ l = (8 * 3 ^ (s - 1)) * 3 ^ (d - 1) := by
    rw [← total_d, pow_add, Nat.mul_assoc]
  rw [c_slope, scaled] at bound
  have budget : (2 : Nat) ^ i ≤ 8 * 3 ^ (s - 1) :=
    Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide))
  have centered : 9 * z - 10 + 1 = 9 * (z - 1) := by omega
  rw [centered] at counted
  have time : s + (i - s) = i := by omega
  have join : 9 * (3 : Nat) ^ l = 3 ^ s * 3 ^ d := by
    rw [← pow_add, total]
    exact final_slope
  have slopes : 3 * c.1 * 3 ^ s = (9 * 3 ^ l) * 2 ^ (s + (i - s)) := by
    rw [triple_slope, time, join]
    calc
      (2 ^ i * 3 ^ d) * 3 ^ s = 2 ^ i * (3 ^ d * 3 ^ s) := Nat.mul_assoc ..
      _ = 2 ^ i * (3 ^ s * 3 ^ d) := congrArg (2 ^ i * ·) (Nat.mul_comm ..)
      _ = (3 ^ s * 3 ^ d) * 2 ^ i := Nat.mul_comm ..
  exact ⟨s, i - s, sp, by omega, time.symm ▸ budget, slopes, counted⟩

/-- The ninefold target at binary depth three admits no last smaller
unit charge through six ternary digits. -/
theorem no_terminal_charge_for_short_ninefold {l z : Nat} {c : AffineBranch} (precision : l ≤ 6)
    (residue : z % 81 = 53) (positive : 0 < c.1) (sixth : c.1 % 6 = 0)
    (odd : c.2 % 2 = 1) (unit : c.2 % 3 ≠ 0) (bound : c.1 ≤ 8 * 3 ^ l) (smaller : c.2 < 8 * z - 9)
    (normal : AffineNormalizes (3 * c.1, 3 * c.2) (9 * 3 ^ l, 9 * z - 10)) : False := by
  obtain ⟨s, h, sp, sl, budget, _, counted⟩ := terminal_ninefold_trace (by omega) positive sixth odd bound normal
  have hmax := terminal_halves_bound (i := s + h) sp (sl.trans precision) budget
  exact terminal_shift_shape residue sp (sl.trans precision) (by omega) budget odd unit smaller counted

/-- The terminal obstruction rules out the entire ranked continuation,
regardless of its length or the intervening branches. -/
theorem no_short_ninefold_ranked_comparison (l z : Nat) (precision : l ≤ 6) (residue : z % 81 = 53) :
    ¬ HasRankedUnitComparison (8 * 3 ^ l, 8 * z - 9) (3 ^ l, z) (9 * 3 ^ l, 9 * z - 10) := by
  intro comparison
  obtain ⟨word, charges, guards, accepted⟩ := comparison
  have three_odd (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have targetNorm := AffineNormalizes.done (branch := (9 * 3 ^ l, 9 * z - 10))
    (show (9 * 3 ^ l) % 2 = 1 by have := three_odd l; omega)
  rcases checked_comparison_word_ordinary_suffix accepted with ⟨path, direct⟩ | ⟨c, member, path, tail⟩
  · have sourceNorm := AffineNormalizes.done (branch := (3 ^ l, z)) (three_odd l)
    have shared := (affine_normalizes_along_path direct).mp sourceNorm
    have same := congrArg Prod.fst (affine_normal_form_unique shared targetNorm)
    change (3 : Nat) ^ l = 9 * 3 ^ l at same
    have p : 0 < (3 : Nat) ^ l := Nat.pow_pos (by decide)
    omega
  · obtain ⟨positive, sixth, unit, bound, smaller⟩ := guards c member
    exact no_terminal_charge_for_short_ninefold precision residue positive sixth (by omega) (by omega)
      bound smaller ((affine_normalizes_along_path tail).mpr targetNorm)

/-- At binary depth three, five and six ternary digits give precisely the
known compression families for uniform smaller-unit comparison words. -/
theorem binary_depth_three_five_or_six_iff_known (v l : Nat) (vp : 0 < v) (lower : 5 ≤ l) (upper : l ≤ 6) :
    HasSmallerUnitWord (8 * 3 ^ l, 8 * v - 1) ↔ HasKnownUnitCompression (8 * v) := by
  have earlier := six_digit_word_iff_ranked_continuation 0 v l vp (by omega) upper
  change HasSmallerUnitWord (8 * 3 ^ l, 8 * v - 1) ↔
    HasKnownUnitCompression (8 * v) ∨ HasSeparatedRankedContinuation 3 v l at earlier
  refine ⟨?_, fun proof => earlier.mpr (Or.inl proof)⟩
  intro word
  rcases earlier.mp word with known | tail
  · exact known
  · obtain ⟨r, t, fit, residue, comparison⟩ := binary_depth_three_continuation_normalized v l tail
    let z := 9 * t + 8
    have slope := congrArg Prod.fst fit
    change 8 * 3 ^ l = 72 * r at slope
    have z_slope : (3 : Nat) ^ l = 9 * r := by omega
    have left : (3 ^ l, z) = (9 * r, 9 * t + 8) := Prod.ext z_slope rfl
    have right : (9 * 3 ^ l, 9 * z - 10) = (81 * r, 81 * t + 62) := by
      apply Prod.ext
      · change 9 * (3 : Nat) ^ l = 81 * r
        omega
      · change 9 * z - 10 = 81 * t + 62
        dsimp only [z]
        omega
    have bound : (8 * 3 ^ l, 8 * z - 9) = (72 * r, 72 * t + 55) := by
      apply Prod.ext slope
      change 8 * z - 9 = 72 * t + 55
      dsimp only [z]
      omega
    apply (no_short_ninefold_ranked_comparison l z upper residue).elim
    rw [bound, left, right]
    exact comparison

end CollatzResearch

#print axioms CollatzResearch.no_terminal_charge_for_short_ninefold
#print axioms CollatzResearch.binary_depth_three_five_or_six_iff_known
