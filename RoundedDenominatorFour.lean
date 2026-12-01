import RoundedDenominatorFourLifts
import RoundedReturnSearch

namespace CollatzResearch

private theorem clock_parity_of_four_gap {a p g : Nat}
    (source : (3 : Nat) ^ 4 * p = 2 ^ a + g) : a % 2 = (g % 3) % 2 := by
  have data := rounded_ceiling_gap_mod_three (by decide : 0 < 4) source
  rw [data]
  split <;> omega

private theorem return_at_residue {p t r : Nat}
    (residue : p % 2 ^ t = r) (returns : roundedReturnBy t r = true) :
    roundedReturnBy t p = true := by
  rw [← rounded_return_by_binary_residue, residue]
  exact returns

private theorem possible_four_gaps : ∀ g : Fin 81,
    27 ≤ g.val → g.val % 4 = 3 → g.val % 3 ≠ 0 →
    g.val = 31 ∨ g.val = 35 ∨ g.val = 43 ∨ g.val = 47 ∨ g.val = 55 ∨
      g.val = 59 ∨ g.val = 67 ∨ g.val = 71 ∨ g.val = 79 := by
  decide

/-- The denominator-four ceiling propagates to one of the two integer
offsets of the positive cycle unless it returns at a short clock. -/
theorem rounded_ceiling_at_four {a p : Nat} (clock : 16 ≤ a)
    (anchor : DyadicTernaryRounded a 4 p) (two_odds : p % 4 = 3)
    (ceiling : (2 : Nat) ^ a + 27 ≤ 81 * p) :
    (roundedReturnBy 4 p = true ∨ roundedReturnBy 6 p = true) ∨
      (∃ m, (shortcut^[a]) p = 3 ^ m + 1) ∨ (∃ m, (shortcut^[a]) p = 3 ^ m + 2) := by
  let g := 81 * p - (2 : Nat) ^ a
  have cap : 81 * p < 2 ^ a + 81 := anchor.1
  have source : (3 : Nat) ^ 4 * p = 2 ^ a + g := by
    change 81 * p = 2 ^ a + g
    dsimp [g]
    omega
  have g_lower : 27 ≤ g := by dsimp [g]; omega
  have g_upper : g < 81 := by dsimp [g]; omega
  have g_four := rounded_ceiling_gap_mod_four (by omega : 2 ≤ a) source two_odds
  change g % 4 = 3 at g_four
  have g_three := rounded_ceiling_gap_mod_three (by decide) source
  have unit : g % 3 ≠ 0 := by split at g_three <;> omega
  have possible := possible_four_gaps ⟨g, g_upper⟩ g_lower g_four unit
  change g = 31 ∨ g = 35 ∨ g = 43 ∨ g = 47 ∨ g = 55 ∨
    g = 59 ∨ g = 67 ∨ g = 71 ∨ g = 79 at possible
  clear g_lower g_upper g_four unit g_three cap
  rcases possible with gap1 | gap2 | gap3 | gap4 | gap5 | gap6 | gap7 | gap8 | gap9
  · rw [gap1] at source
    have a_parity := clock_parity_of_four_gap source
    change a % 2 = 1 at a_parity
    have enough : 10 ≤ a := by omega
    have walk := rounded_four_lift_31 enough source
    have projected := rounded_positive_lift_reaches_power enough walk
    have remainder : (a - 10) % 2 = 1 := by omega
    exact Or.inr (Or.inr ⟨_, by simpa only [remainder, Nat.add_zero] using projected⟩)
  · rw [gap2] at source
    have r := rounded_gap_binary_residue (t := 4) (r := 3) (by omega : 4 ≤ a) source (by decide) (by decide)
    exact Or.inl (Or.inl (return_at_residue r (by decide)))
  · rw [gap3] at source
    have a_parity := clock_parity_of_four_gap source
    change a % 2 = 1 at a_parity
    have enough : 7 ≤ a := by omega
    have walk := rounded_four_lift_43 enough source
    have projected := rounded_positive_lift_reaches_power enough walk
    have remainder : (a - 7) % 2 = 0 := by omega
    exact Or.inr (Or.inl ⟨_, by simpa only [remainder, Nat.add_zero] using projected⟩)
  · rw [gap4] at source
    have a_parity := clock_parity_of_four_gap source
    change a % 2 = 0 at a_parity
    have enough : 15 ≤ a := by omega
    have walk := rounded_four_lift_47 enough source
    have projected := rounded_positive_lift_reaches_power enough walk
    have remainder : (a - 15) % 2 = 1 := by omega
    exact Or.inr (Or.inr ⟨_, by simpa only [remainder, Nat.add_zero] using projected⟩)
  · rw [gap5] at source
    have a_parity := clock_parity_of_four_gap source
    change a % 2 = 1 at a_parity
    have enough : 7 ≤ a := by omega
    have walk := rounded_four_lift_55 enough source
    have projected := rounded_positive_lift_reaches_power enough walk
    have remainder : (a - 7) % 2 = 0 := by omega
    exact Or.inr (Or.inl ⟨_, by simpa only [remainder, Nat.add_zero] using projected⟩)
  · rw [gap6] at source
    have r := rounded_gap_binary_residue (t := 6) (r := 11) (by omega : 6 ≤ a) source (by decide) (by decide)
    exact Or.inl (Or.inr (return_at_residue r (by decide)))
  · rw [gap7] at source
    have r := rounded_gap_binary_residue (t := 4) (r := 3) (by omega : 4 ≤ a) source (by decide) (by decide)
    exact Or.inl (Or.inl (return_at_residue r (by decide)))
  · rw [gap8] at source
    have r := rounded_gap_binary_residue (t := 6) (r := 23) (by omega : 6 ≤ a) source (by decide) (by decide)
    exact Or.inl (Or.inr (return_at_residue r (by decide)))
  · rw [gap9] at source
    have a_parity := clock_parity_of_four_gap source
    change a % 2 = 1 at a_parity
    have enough : 17 ≤ a := by omega
    have walk := rounded_four_lift_79 enough source
    have projected := rounded_positive_lift_reaches_power enough walk
    have remainder : (a - 17) % 2 = 0 := by omega
    exact Or.inr (Or.inl ⟨_, by simpa only [remainder, Nat.add_zero] using projected⟩)

#print axioms rounded_ceiling_at_four

end CollatzResearch
