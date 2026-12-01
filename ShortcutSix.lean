import DyadicMixing

namespace CollatzResearch

private def sixShortcutRow : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (1, 27)
  | 2 => (2, 27)
  | 3 => (2, 27)
  | 4 => (1, 9)
  | 5 => (1, 9)
  | 6 => (1, 9)
  | 7 => (10, 81)
  | 8 => (2, 9)
  | 9 => (13, 81)
  | 10 => (2, 9)
  | 11 => (5, 27)
  | 12 => (2, 9)
  | 13 => (2, 9)
  | 14 => (20, 81)
  | 15 => (20, 81)
  | 16 => (1, 3)
  | 17 => (8, 27)
  | 18 => (26, 81)
  | 19 => (26, 81)
  | 20 => (1, 3)
  | 21 => (1, 3)
  | 22 => (10, 27)
  | 23 => (10, 27)
  | 24 => (4, 9)
  | 25 => (11, 27)
  | 26 => (4, 9)
  | 27 => (107, 243)
  | 28 => (13, 27)
  | 29 => (13, 27)
  | 30 => (40, 81)
  | 31 => (121, 243)
  | 32 => (2, 3)
  | 33 => (44, 81)
  | 34 => (5, 9)
  | 35 => (5, 9)
  | 36 => (17, 27)
  | 37 => (17, 27)
  | 38 => (17, 27)
  | 39 => (152, 243)
  | 40 => (2, 3)
  | 41 => (161, 243)
  | 42 => (2, 3)
  | 43 => (56, 81)
  | 44 => (20, 27)
  | 45 => (20, 27)
  | 46 => (20, 27)
  | 47 => (182, 243)
  | 48 => (8, 9)
  | 49 => (7, 9)
  | 50 => (22, 27)
  | 51 => (22, 27)
  | 52 => (8, 9)
  | 53 => (8, 9)
  | 54 => (71, 81)
  | 55 => (71, 81)
  | 56 => (26, 27)
  | 57 => (74, 81)
  | 58 => (26, 27)
  | 59 => (76, 81)
  | 60 => (80, 81)
  | 61 => (80, 81)
  | 62 => (242, 243)
  | 63 => (728, 729)
  | _ => (0, 0)

private theorem sixShortcutRow_samples : ∀ r : Fin 64,
    let row := sixShortcutRow r.val
    (shortcut^[6]) r.val = row.1 ∧
      (shortcut^[6]) (r.val + 64) = row.1 + row.2 := by decide

/-- Six ordinary shortcuts evaluated by their checked affine formula. -/
def shortcutSix (n : Nat) : Nat :=
  let row := sixShortcutRow (n % 64)
  row.1 + row.2 * (n / 64)

theorem shortcutSix_eq (n : Nat) : shortcutSix n = (shortcut^[6]) n := by
  let r := n % 64
  let q := n / 64
  have data := sixShortcutRow_samples ⟨r, Nat.mod_lt _ (by decide)⟩
  change (shortcut^[6]) r = (sixShortcutRow r).1 ∧
    (shortcut^[6]) (r + 64) = (sixShortcutRow r).1 + (sixShortcutRow r).2 at data
  obtain ⟨s, _, translate⟩ := iterate_translate 6 r
  have next : (shortcut^[6]) (r + 64) = (sixShortcutRow r).1 + s := by
    simpa only [Nat.mul_one, data.1, Nat.reducePow] using translate 1
  have slope : s = (sixShortcutRow r).2 := Nat.add_left_cancel (next.symm.trans data.2)
  have form : n = r + 64 * q := (Nat.mod_add_div _ _).symm
  have reached : (shortcut^[6]) (r + 64 * q) = (sixShortcutRow r).1 + (sixShortcutRow r).2 * q := by
    simpa only [Nat.reducePow, data.1, slope] using translate q
  rw [← form] at reached
  exact reached.symm

def shortcutSixHitsSmall : Nat → Nat → Bool
  | 0, n => decide (0 < n ∧ n < 500)
  | blocks + 1, n => decide (0 < n ∧ n < 500) || shortcutSixHitsSmall blocks (shortcutSix n)

theorem shortcutSixHitsSmall_sound {n blocks : Nat} (hit : shortcutSixHitsSmall blocks n = true) :
    ∃ t ≤ 6 * blocks, 0 < (shortcut^[t]) n ∧ (shortcut^[t]) n < 500 := by
  induction blocks generalizing n with
  | zero => exact ⟨0, by omega, of_decide_eq_true hit⟩
  | succ blocks ih =>
    rcases Bool.or_eq_true_iff.mp hit with first | later
    · exact ⟨0, by omega, of_decide_eq_true first⟩
    · obtain ⟨t, budget, inside⟩ := ih later
      rw [shortcutSix_eq, ← Function.iterate_add_apply] at inside
      exact ⟨t + 6, by omega, inside⟩

#print axioms shortcutSix_eq
#print axioms shortcutSixHitsSmall_sound

end CollatzResearch
