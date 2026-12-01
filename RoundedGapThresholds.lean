import RoundedGapLifts

namespace CollatzResearch

/-- The three-odd, two-even prefix requires a larger ceiling gap than
the universal one-third bound. -/
theorem rounded_gap_threshold_at_twenty_three {a d p : Nat} (residue : p % 32 = 23)
    (no_return : (2 : Nat) ^ 5 * 3 ^ d ≤
      3 ^ oddSteps 5 p * (3 ^ d * p - 2 ^ a) + 3 ^ d * shortcutAffineIntercept p 5) :
    13 * (3 : Nat) ^ d ≤ 27 * (3 ^ d * p - 2 ^ a) := by
  obtain ⟨count, intercept⟩ := shortcut_residue_affine_data (t := 5) residue
  rw [count, intercept] at no_return
  change 32 * (3 : Nat) ^ d ≤ 27 * (3 ^ d * p - 2 ^ a) + 3 ^ d * 19 at no_return
  omega

/-- This denominator-five gap is ruled out by its actual offset.
The worst-case gap certificate does not return at the five-step clock. -/
theorem rounded_denominator_five_gap_not_eighty_five {a p : Nat} (clock : 5 ≤ a)
    (no_return : (2 : Nat) ^ 5 * 3 ^ 5 ≤
      3 ^ oddSteps 5 p * (3 ^ 5 * p - 2 ^ a) + 3 ^ 5 * shortcutAffineIntercept p 5) :
    3 ^ 5 * p - 2 ^ a ≠ 85 := by
  intro gap
  have source : (3 : Nat) ^ 5 * p = 2 ^ a + 85 := by omega
  have residue := rounded_gap_binary_residue (t := 5) (r := 23) clock source (by decide) (by decide)
  have threshold := rounded_gap_threshold_at_twenty_three residue no_return
  rw [gap] at threshold
  exact (by decide : ¬ (13 * (3 : Nat) ^ 5 ≤ 27 * 85)) threshold

#print axioms rounded_denominator_five_gap_not_eighty_five

end CollatzResearch
