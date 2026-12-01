import EighthPrefixPhase
import AlternatingRiseLifts

namespace CollatzResearch

theorem alternating_entry_has_aligned_eighth_cofactor {x y periods : Nat}
    (step : AlternatingRiseStep x periods y) (ternary : 3 ∣ x + 5) :
    ∃ q, x + 17 = 24576 * q := by
  obtain ⟨positive, _, u, _, source, _⟩ := alternating_rise_step_iff_exponents.mp step
  have binary : 8192 ∣ x + 17 := by
    rw [source, show (8192 : Nat) = 2 ^ 13 by decide]
    exact (pow_dvd_pow 2 (by omega : 13 ≤ 11 * periods + 2)).trans (dvd_mul_right _ _)
  have ternary_shift : 3 ∣ x + 17 := by
    rw [show x + 17 = (x + 5) + 12 by omega]
    exact Nat.dvd_add ternary (by decide)
  exact (show Nat.Coprime 3 8192 by decide).mul_dvd_of_dvd_of_dvd ternary_shift binary

/-- Two aligned entries separated by one eleven-step period and one rise
give an exact affine relation between their normalized cofactors. -/
theorem one_period_aligned_eighth_cofactors {x y q r : Nat}
    (step : AlternatingRiseStep x 1 y) (entry : x + 17 = 24576 * q) (exit : y + 17 = 24576 * r) :
    19683 * q = 16384 * r + 1 := by
  obtain ⟨_, _, u, _, source, finish⟩ := alternating_rise_step_iff_exponents.mp step
  have u_form : u = 3 * q := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8192)
    change x + 17 = 8192 * u at source
    rw [← source, entry, ← Nat.mul_assoc]
  change 2 * (y + 17) + 3 = 19683 * u at finish
  rw [exit, u_form, show 19683 * (3 * q) = 3 * (19683 * q) by ac_rfl] at finish
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  calc
    _ = 2 * (24576 * r) + 3 := finish.symm
    _ = _ := by ring

private theorem one_period_cofactor_progressions {q r : Nat} (next : 19683 * q = 16384 * r + 1) :
    ∃ t, q = 6347 + 16384 * t ∧ r = 7625 + 19683 * t := by
  have aligned : 19683 * q ≡ 19683 * 6347 [MOD 16384] := by
    change (19683 * q) % 16384 = (19683 * 6347) % 16384
    rw [next, Nat.mul_add_mod_self_left]
  have residue : q % 16384 = 6347 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 19683) aligned
  let t := q / 16384
  have q_form : q = 6347 + 16384 * t := by rw [← residue]; exact (Nat.mod_add_div q 16384).symm
  refine ⟨t, q_form, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16384)
  have split : 16384 * r + 1 = 16384 * (7625 + 19683 * t) + 1 := by
    rw [← next, q_form]
    ring
  exact Nat.add_right_cancel split

/-- The eighth-prefix comparison passes through up to three aligned
one-period blocks, with a smaller comparison after the third block. -/
theorem aligned_eighth_prefix_one_period_forward {q r : Nat}
    (next : 19683 * q = 16384 * r + 1) :
    (shortcut^[14]) (q + 6) = r + 15 ∧
    (shortcut^[14]) (q + 15) = r + 29 ∧
    81 * (shortcut^[14]) (q + 29) = r + 70 := by
  obtain ⟨t, q_form, r_form⟩ := one_period_cofactor_progressions next
  have first := (shortcut_translate_odd_count 14 6353 t).2
  have second := (shortcut_translate_odd_count 14 6362 t).2
  have third := (shortcut_translate_odd_count 14 6376 t).2
  change (shortcut^[14]) (6353 + 16384 * t) = 7640 + 19683 * t at first
  change (shortcut^[14]) (6362 + 16384 * t) = 7654 + 19683 * t at second
  change (shortcut^[14]) (6376 + 16384 * t) = 95 + 243 * t at third
  rw [q_form, r_form, show 6347 + 16384 * t + 6 = 6353 + 16384 * t by omega,
    show 6347 + 16384 * t + 15 = 6362 + 16384 * t by omega,
    show 6347 + 16384 * t + 29 = 6376 + 16384 * t by omega, first, second, third]
  exact ⟨by omega, by omega, by rw [Nat.mul_add, ← Nat.mul_assoc]; omega⟩

theorem aligned_eighth_prefix_one_period_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} (good : label (q + 6) = true) :
    ∀ r, 19683 * q = 16384 * r + 1 → label (r + 15) = true ∧
      (∀ s, 19683 * r = 16384 * s + 1 → label (s + 29) = true ∧
        (∀ t, 19683 * s = 16384 * t + 1 → label ((t + 70) / 81) = true)) := by
  intro r first
  have first_walk := shortcut_iterate_label label halve odd_step 14 (q + 6)
  rw [(aligned_eighth_prefix_one_period_forward first).1] at first_walk
  have first_good := first_walk.trans good
  refine ⟨first_good, ?_⟩
  intro s second
  have second_walk := shortcut_iterate_label label halve odd_step 14 (r + 15)
  rw [(aligned_eighth_prefix_one_period_forward second).2.1] at second_walk
  have second_good := second_walk.trans first_good
  refine ⟨second_good, ?_⟩
  intro t third
  have value := (aligned_eighth_prefix_one_period_forward third).2.2
  have walk := shortcut_iterate_label label halve odd_step 14 (s + 29)
  rw [← value, Nat.mul_div_cancel_left _ (by decide : 0 < 81)]
  exact walk.trans second_good

#print axioms one_period_aligned_eighth_cofactors
#print axioms aligned_eighth_prefix_one_period_forward
#print axioms aligned_eighth_prefix_one_period_labels

end CollatzResearch
