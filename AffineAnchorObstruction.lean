import GrowingResidueTransport

namespace CollatzResearch

private def shortcutClock (state : Nat × Nat) : Nat × Nat :=
  (shortcut state.1, state.2 + state.1 % 2)

private def inSmallCycle (state : Nat × Nat) : Prop :=
  state.1 = 1 ∨ state.1 = 2

private theorem shortcutClock_closed {state : Nat × Nat} (h : inSmallCycle state) :
    inSmallCycle (shortcutClock state) := by
  rcases h with h | h <;> simp [shortcutClock, inSmallCycle, h, shortcut]

private theorem shortcutClock_injOn_cycle {a b : Nat × Nat}
    (ha : inSmallCycle a) (hb : inSmallCycle b) (h : shortcutClock a = shortcutClock b) :
    a = b := by
  rcases a with ⟨n, c⟩
  rcases b with ⟨m, d⟩
  rcases ha with hn | hn <;> rcases hb with hm | hm <;>
    simp_all [shortcutClock, shortcut]

private theorem shortcutClock_iterate_injOn {a b : Nat × Nat}
    (ha : inSmallCycle a) (hb : inSmallCycle b) {s : Nat}
    (h : (shortcutClock^[s]) a = (shortcutClock^[s]) b) : a = b := by
  induction s generalizing a b with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h
    exact shortcutClock_injOn_cycle ha hb (ih (shortcutClock_closed ha) (shortcutClock_closed hb) h)

private theorem shortcutClock_iterate (s n o : Nat) :
    (shortcutClock^[s]) (n, o) = ((shortcut^[s]) n, o + oddSteps s n) := by
  induction s with
  | zero => simp [oddSteps]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', shortcutClock, oddSteps]
    simp [Nat.add_assoc]

private theorem shortcutClock_ne_at_all_times {a b : Nat × Nat} (deadline : Nat)
    (ha : inSmallCycle ((shortcutClock^[deadline]) a))
    (hb : inSmallCycle ((shortcutClock^[deadline]) b))
    (different : (shortcutClock^[deadline]) a ≠ (shortcutClock^[deadline]) b)
    (s : Nat) : (shortcutClock^[s]) a ≠ (shortcutClock^[s]) b := by
  intro h
  by_cases early : s ≤ deadline
  · have later := congrArg (shortcutClock^[deadline - s]) h
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel early] at later
    exact different later
  · have later : deadline ≤ s := by omega
    have split : s = (s - deadline) + deadline := (Nat.sub_add_cancel later).symm
    rw [split, Function.iterate_add_apply, Function.iterate_add_apply] at h
    exact different (shortcutClock_iterate_injOn ha hb h)

/-- If these affine iterates agree for all translations, then they agree
in both intercept and total odd count. -/
private theorem shortcut_affine_agreement_forces_clock_agreement {y a o s : Nat}
    (agreement : ∀ t : Nat,
      (shortcut^[s]) (y + 2 ^ s * (3 ^ o * t)) =
        (shortcut^[s]) (a + 2 ^ s * t)) :
    (shortcutClock^[s]) (y, o) = (shortcutClock^[s]) (a, 0) := by
  have intercept : (shortcut^[s]) y = (shortcut^[s]) a := by simpa using agreement 0
  have slopes := agreement 1
  rw [(shortcut_translate_odd_count s y (3 ^ o * 1)).2,
    (shortcut_translate_odd_count s a 1).2, intercept, Nat.add_left_cancel_iff,
    mul_one, mul_one, ← pow_add] at slopes
  have count : oddSteps s y + o = oddSteps s a :=
    Nat.pow_right_injective (by decide : 1 < (3 : Nat)) slopes
  simp [shortcutClock_iterate, intercept, Nat.add_comm o, count]

def affineAnchorWitnessOutput (row : Fin 6) : Nat :=
  ([31, 83, 233, 668, 2051, 6560] : List Nat)[row.val]!

def affineAnchorWitnessQuotient (row : Fin 6) : Nat :=
  ([10, 9, 8, 8, 8, 8] : List Nat)[row.val]!

def affineAnchorWitnessResidues (row : Fin 6) : List Nat :=
  ([[16, 20, 21], [8, 10, 12, 13], [36, 37, 38], [14, 15], [27], [63]] : List (List Nat))[row.val]!

private def eightAnchorCertificate (row : Fin 6) (offset : Fin 8) : Prop :=
  let a := (shortcutClock^[70]) (affineAnchorWitnessOutput row, row.val + 1)
  let b := (shortcutClock^[70]) (affineAnchorWitnessQuotient row - offset.val, 0)
  inSmallCycle a ∧ inSmallCycle b ∧ a ≠ b

set_option maxRecDepth 2048 in
private theorem eight_anchor_certificate (row : Fin 6) (offset : Fin 8) :
    eightAnchorCertificate row offset := by
  unfold eightAnchorCertificate inSmallCycle
  revert row offset
  decide

theorem eight_anchor_affine_obstruction (row : Fin 6) (offset : Fin 8) (s : Nat) :
    ¬ ∀ t : Nat,
      (shortcut^[s]) (affineAnchorWitnessOutput row + 2 ^ s * (3 ^ (row.val + 1) * t)) =
        (shortcut^[s]) ((affineAnchorWitnessQuotient row - offset.val) + 2 ^ s * t) := by
  obtain ⟨ha, hb, different⟩ := eight_anchor_certificate row offset
  intro agreement
  exact shortcutClock_ne_at_all_times 70 ha hb different s
    (shortcut_affine_agreement_forces_clock_agreement agreement)

private theorem affineAnchorWitnessData (row : Fin 6) (r : Fin 64) :
    r.val ∈ affineAnchorWitnessResidues row →
      oddSteps 6 r.val = row.val + 1 ∧
        (shortcut^[6]) r.val + 3 ^ (row.val + 1) * affineAnchorWitnessQuotient row =
          affineAnchorWitnessOutput row := by
  revert row r
  decide

/-- For each listed six-shortcut fibre, no depth gives an affine
identity with any of the eight backward quotient anchors. -/
theorem eight_anchor_affine_source_obstruction (row : Fin 6) (offset : Fin 8) (s : Nat)
    (r : Fin 64) (member : r.val ∈ affineAnchorWitnessResidues row) :
    ¬ ∀ t : Nat,
      (shortcut^[s + 6]) (r.val + 64 * (affineAnchorWitnessQuotient row + 2 ^ s * t)) =
        (shortcut^[s]) ((affineAnchorWitnessQuotient row - offset.val) + 2 ^ s * t) := by
  obtain ⟨count, output⟩ := affineAnchorWitnessData row r member
  intro agreement
  apply eight_anchor_affine_obstruction row offset s
  intro t
  have h := agreement t
  let q := affineAnchorWitnessQuotient row
  have translated := (shortcut_translate_odd_count 6 r.val (q + 2 ^ s * t)).2
  rw [count] at translated
  change (shortcut^[6]) (r.val + 64 * (q + 2 ^ s * t)) =
    (shortcut^[6]) r.val + 3 ^ (row.val + 1) * (q + 2 ^ s * t) at translated
  have reassemble : (shortcut^[6]) r.val + 3 ^ (row.val + 1) * (q + 2 ^ s * t) =
      affineAnchorWitnessOutput row + 2 ^ s * (3 ^ (row.val + 1) * t) := by
    rw [Nat.mul_add, ← Nat.add_assoc, show q = affineAnchorWitnessQuotient row from rfl, output]
    ac_rfl
  rw [Function.iterate_add_apply, translated, reassemble] at h
  exact h

#print axioms eight_anchor_affine_source_obstruction

end CollatzResearch
