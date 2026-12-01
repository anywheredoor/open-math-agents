import DyadicMixing

namespace CollatzResearch

def shortcutHitsOne : Nat → Nat → Bool
  | 0, n => decide (n = 1)
  | t + 1, n => decide (n = 1) || shortcutHitsOne t (shortcut n)

theorem shortcutHitsOne_timed {n t : Nat} (hit : shortcutHitsOne t n = true) :
    ∃ u ≤ t, (shortcut^[u]) n = 1 := by
  induction t generalizing n with
  | zero =>
    have one : n = 1 := of_decide_eq_true hit
    exact ⟨0, Nat.le_refl _, one⟩
  | succ t ih =>
    rcases Bool.or_eq_true_iff.mp hit with first | rest
    · exact ⟨0, Nat.zero_le _, of_decide_eq_true first⟩
    · obtain ⟨u, clock, reaches⟩ := ih rest
      exact ⟨u + 1, by omega, by rw [Function.iterate_succ_apply]; exact reaches⟩

private def short_ceiling_check (d a : Nat) : Bool :=
  let p := (2 : Nat) ^ a / 3 ^ d + 1
  if a < 2 * d + 90 ∧ 500 ≤ p ∧ p % 4 = 3 ∧
      (2 : Nat) ^ a + 3 ^ (d - 1) ≤ 3 ^ d * p then
    shortcutHitsOne 448 p
  else
    true

private abbrev ShortCeilingRange (rank : Nat) :=
  ∀ tick : Fin 116, short_ceiling_check rank tick.val = true

section
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

private theorem short_ceiling_rank_four : ShortCeilingRange 4 := by decide
private theorem short_ceiling_rank_five : ShortCeilingRange 5 := by decide
private theorem short_ceiling_rank_six : ShortCeilingRange 6 := by decide
private theorem short_ceiling_rank_seven : ShortCeilingRange 7 := by decide
private theorem short_ceiling_rank_eight : ShortCeilingRange 8 := by decide
private theorem short_ceiling_rank_nine : ShortCeilingRange 9 := by decide
private theorem short_ceiling_rank_ten : ShortCeilingRange 10 := by decide
private theorem short_ceiling_rank_eleven : ShortCeilingRange 11 := by decide
private theorem short_ceiling_rank_twelve : ShortCeilingRange 12 := by decide
private theorem short_ceiling_rank_thirteen : ShortCeilingRange 13 := by decide

end

private theorem short_ceiling_grid (denominator : Fin 10) :
    ShortCeilingRange (denominator.val + 4) := by
  have ranks : denominator.val = 0 ∨ denominator.val = 1 ∨ denominator.val = 2 ∨
      denominator.val = 3 ∨ denominator.val = 4 ∨ denominator.val = 5 ∨
      denominator.val = 6 ∨ denominator.val = 7 ∨ denominator.val = 8 ∨
      denominator.val = 9 := by omega
  rcases ranks with rank | rank | rank | rank | rank | rank | rank | rank | rank | rank <;> rw [rank]
  · exact short_ceiling_rank_four
  · exact short_ceiling_rank_five
  · exact short_ceiling_rank_six
  · exact short_ceiling_rank_seven
  · exact short_ceiling_rank_eight
  · exact short_ceiling_rank_nine
  · exact short_ceiling_rank_ten
  · exact short_ceiling_rank_eleven
  · exact short_ceiling_rank_twelve
  · exact short_ceiling_rank_thirteen

theorem rounded_short_ceiling_hits_one {d a p : Nat}
    (lower_rank : 4 ≤ d) (upper_rank : d ≤ 13) (short : a < 2 * d + 90)
    (shape : p = (2 : Nat) ^ a / 3 ^ d + 1) (large : 500 ≤ p) (odd : p % 4 = 3)
    (gap : (2 : Nat) ^ a + 3 ^ (d - 1) ≤ 3 ^ d * p) :
    shortcutHitsOne 448 p = true := by
  have hit := short_ceiling_grid ⟨d - 4, by omega⟩ ⟨a, by omega⟩
  change short_ceiling_check (d - 4 + 4) a = true at hit
  rw [show d - 4 + 4 = d by omega] at hit
  unfold short_ceiling_check at hit
  rw [← shape, if_pos ⟨short, large, odd, gap⟩] at hit
  exact hit

#print axioms rounded_short_ceiling_hits_one

end CollatzResearch
