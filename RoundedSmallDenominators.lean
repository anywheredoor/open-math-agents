import RoundedGapLifts
import RoundedReturnSearch

namespace CollatzResearch

private theorem odd_clock_of_rounded_gap {a d p g : Nat} (positive : 0 < d)
    (source : (3 : Nat) ^ d * p = 2 ^ a + g) (gap : g % 3 = 1) : a % 2 = 1 := by
  have parity := rounded_ceiling_gap_mod_three positive source
  rw [gap] at parity
  split at parity <;> omega

private theorem power_one_at_end_of_odd_clock {a t p s : Nat} (clock : t ≤ a)
    (a_odd : a % 2 = 1) (t_odd : t % 2 = 1)
    (walk : (shortcut^[t]) p = 3 ^ s * 2 ^ (a - t) + 1) :
    ∃ m, (shortcut^[a]) p = 3 ^ m + 1 := by
  have parity : (a - t) % 2 = 0 := by omega
  exact ⟨s + (a - t) / 2, by simpa only [parity, Nat.add_zero] using
    rounded_positive_lift_reaches_power clock walk⟩

/-- A ceiling at denominator two or three returns at depth four, or the
whole binary clock transports it to a denominator-one power family. -/
theorem rounded_ceiling_at_two_or_three {a d p : Nat} (clock : 11 ≤ a) (denom : d = 2 ∨ d = 3)
    (anchor : DyadicTernaryRounded a d p) (two_odds : p % 4 = 3)
    (ceiling : (2 : Nat) ^ a + 3 ^ (d - 1) ≤ 3 ^ d * p) :
    roundedReturnBy 4 p = true ∨ ∃ m, (shortcut^[a]) p = 3 ^ m + 1 := by
  rcases denom with two | three
  · subst d
    let g := 9 * p - (2 : Nat) ^ a
    have lower : 3 + (2 : Nat) ^ a ≤ 9 * p := by
      have low : (2 : Nat) ^ a + 3 ≤ 9 * p := ceiling
      omega
    have upper : 9 * p < (2 : Nat) ^ a + 9 := anchor.1
    have source : 9 * p = 2 ^ a + g := by dsimp [g]; omega
    have source' : (3 : Nat) ^ 2 * p = 2 ^ a + g := source
    have gap_lower : 3 ≤ g := by dsimp [g]; omega
    have gap_upper : g < 9 := by dsimp [g]; omega
    have gap_four := rounded_ceiling_gap_mod_four (by omega : 2 ≤ a) source' two_odds
    change g % 4 = 3 at gap_four
    have gap_three := rounded_ceiling_gap_mod_three (by decide) source'
    have gap_unit : g % 3 ≠ 0 := by split at gap_three <;> omega
    have g_form : g = 7 := by omega
    rw [g_form] at source'
    have parity := odd_clock_of_rounded_gap (by decide) source' (by decide)
    have lift := rounded_gap_lift (t := 7) (r := 15) (s := 2) (c := 1)
      (by omega : 7 ≤ a) source' (by decide) (by decide) (by decide) (by decide)
    exact Or.inr (power_one_at_end_of_odd_clock (by omega) parity (by decide) lift)
  · subst d
    let g := 27 * p - (2 : Nat) ^ a
    have lower : 9 + (2 : Nat) ^ a ≤ 27 * p := by
      have low : (2 : Nat) ^ a + 9 ≤ 27 * p := ceiling
      omega
    have upper : 27 * p < (2 : Nat) ^ a + 27 := anchor.1
    have source : 27 * p = 2 ^ a + g := by dsimp [g]; omega
    have source' : (3 : Nat) ^ 3 * p = 2 ^ a + g := source
    have gap_lower : 9 ≤ g := by dsimp [g]; omega
    have gap_upper : g < 27 := by dsimp [g]; omega
    have gap_four := rounded_ceiling_gap_mod_four (by omega : 2 ≤ a) source' two_odds
    change g % 4 = 1 at gap_four
    have gap_three := rounded_ceiling_gap_mod_three (by decide) source'
    have gap_unit : g % 3 ≠ 0 := by split at gap_three <;> omega
    have possible : g = 13 ∨ g = 17 ∨ g = 25 := by omega
    rcases possible with first | second | third
    · rw [first] at source'
      have parity := odd_clock_of_rounded_gap (by decide) source' (by decide)
      have lift := rounded_gap_lift (t := 5) (r := 23) (s := 0) (c := 1)
        (by omega : 5 ≤ a) source' (by decide) (by decide) (by decide) (by decide)
      exact Or.inr (power_one_at_end_of_odd_clock (by omega) parity (by decide) lift)
    · rw [second] at source
      have residue : p % 16 = 3 := by
        have a_mod : ((2 : Nat) ^ a) % 16 = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 4 ≤ a))
        have total : 27 * p ≡ 27 * 3 [MOD 16] := by
          change (27 * p) % 16 = (27 * 3) % 16
          rw [source, Nat.add_mod, a_mod]
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16 27) total
      refine Or.inl ?_
      rw [← rounded_return_by_binary_residue, show (2 : Nat) ^ 4 = 16 by decide, residue]
      decide
    · rw [third] at source'
      have parity := odd_clock_of_rounded_gap (by decide) source' (by decide)
      have lift := rounded_gap_lift (t := 9) (r := 475) (s := 2) (c := 1)
        (by omega : 9 ≤ a) source' (by decide) (by decide) (by decide) (by decide)
      exact Or.inr (power_one_at_end_of_odd_clock (by omega) parity (by decide) lift)

#print axioms rounded_ceiling_at_two_or_three

end CollatzResearch
