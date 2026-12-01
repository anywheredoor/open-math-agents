import SignedAffineTranslation

namespace CollatzResearch

theorem shortcut_three_cycle_at_phase {c u : Nat} (phase : c = 5 ∨ c = 7 ∨ c = 10)
    (room : 2 ≤ u) : (shortcut^[3]) (8 * u - c) = 9 * u - c := by
  have c_bound : c ≤ 10 := by rcases phase with h | h | h <;> omega
  have ref : (scaledShortcut 1)^[3] (-(c : Int)) = -(c : Int) ∧
      signedShortcutOddCount 1 3 (-(c : Int)) = 2 := by
    rcases phase with rfl | rfl | rfl <;> decide
  have source : (↑(8 * u - c : Nat) : Int) = -(c : Int) + 2 ^ 3 * (u : Int) := by
    rw [Int.natCast_sub (by omega : c ≤ 8 * u)]
    push_cast
    ring
  have target := shortcut_affine_from_signed (t := 3) source
  rw [ref.1, ref.2] at target
  apply Int.ofNat_inj.mp
  rw [Int.natCast_sub (by omega : c ≤ 9 * u), target]
  push_cast
  ring

/-- Replacing three binary factors by two ternary factors preserves
the whole orbit label at each phase of the signed three-cycle. -/
theorem shortcut_three_cycles_at_phase {c u : Nat} (phase : c = 5 ∨ c = 7 ∨ c = 10)
    (room : 2 ≤ u) (h : Nat) : (shortcut^[3 * h]) (8 ^ h * u - c) = 9 ^ h * u - c := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    have base : u ≤ 8 ^ h * u := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right u (show 1 ≤ (8 : Nat) ^ h from Nat.pow_pos (by decide))
    rw [show 3 * (h + 1) = 3 * h + 3 by omega, Function.iterate_add_apply]
    rw [show 8 ^ (h + 1) * u = 8 * (8 ^ h * u) by rw [pow_succ]; ring,
      shortcut_three_cycle_at_phase phase (room.trans base)]
    rw [show 9 * (8 ^ h * u) = 8 ^ h * (9 * u) by ring, ih (by omega : 2 ≤ 9 * u), pow_succ]
    ring_nf

theorem label_iterate_of_stable (label : Nat → Bool) (stable : ∀ n, label (shortcut n) = label n)
    (t n : Nat) : label ((shortcut^[t]) n) = label n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', stable, ih]

private theorem true_to_false_neighbor (f : Nat → Bool) (first : f 0 = true) {length : Nat}
    (last : f length = false) : ∃ j < length, f j = true ∧ f (j + 1) = false := by
  induction length with
  | zero => rw [first] at last; contradiction
  | succ length ih =>
    cases middle : f length with
    | false =>
      obtain ⟨j, before, edge⟩ := ih middle
      exact ⟨j, before.trans (Nat.lt_succ_self _), edge⟩
    | true => exact ⟨length, Nat.lt_succ_self _, middle, last⟩

/-- Any failure between two powers of nine reduces to a single factor
of nine, after translating the common ternary factors into dyadic factors. -/
theorem shifted_failure_has_ninth_edge (label : Nat → Bool) (stable : ∀ n, label (shortcut n) = label n)
    {c w h length : Nat} (phase : c = 5 ∨ c = 7 ∨ c = 10) (room : 2 ≤ w)
    (initial : label (9 ^ h * w - c) = true) (terminal : label (9 ^ (h + length) * w - c) = false) :
    ∃ j < length, label (8 ^ (h + j) * w - c) = true ∧
      label (9 * (8 ^ (h + j) * w) - c) = false := by
  have lift (i : Nat) : label (9 ^ i * w - c) = label (8 ^ i * w - c) := by
    have eq := label_iterate_of_stable label stable (3 * i) (8 ^ i * w - c)
    rwa [shortcut_three_cycles_at_phase phase room i] at eq
  let f (j : Nat) := label (8 ^ (h + j) * w - c)
  have start : f 0 = true := (lift h).symm.trans initial
  have stop : f length = false := (lift (h + length)).symm.trans terminal
  obtain ⟨j, before, first, second⟩ := true_to_false_neighbor f start stop
  refine ⟨j, before, first, ?_⟩
  let u := (8 : Nat) ^ (h + j) * w
  have v_big : 2 ≤ u := room.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have convert := label_iterate_of_stable label stable 3 (8 * u - c)
  rw [shortcut_three_cycle_at_phase phase v_big] at convert
  have bits : (8 : Nat) ^ (h + (j + 1)) * w = 8 * u := by
    dsimp only [u]
    rw [← Nat.add_assoc, pow_succ]
    ring
  change label (8 ^ (h + (j + 1)) * w - c) = false at second
  rw [bits] at second
  exact convert.trans second

#print axioms shortcut_three_cycles_at_phase
#print axioms shifted_failure_has_ninth_edge

end CollatzResearch
