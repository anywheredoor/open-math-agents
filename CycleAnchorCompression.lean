import DirectedTripling
import DyadicMixing

namespace CollatzResearch

private theorem two_steps_at_cycle_lift {v : Nat} (cycle : v = 1 ∨ v = 2) (w : Nat) :
    (shortcut^[2]) (v + 4 * w) = v + 3 * w := by
  rcases cycle with rfl | rfl
  · have first : shortcut (1 + 4 * w) = 2 + 6 * w := by
      simp only [shortcut, if_neg (by omega : (1 + 4 * w) % 2 ≠ 0)]; omega
    have second : shortcut (2 + 6 * w) = 1 + 3 * w := by
      simp only [shortcut, if_pos (by omega : (2 + 6 * w) % 2 = 0)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first, second]
  · have first : shortcut (2 + 4 * w) = 1 + 2 * w := by
      simp only [shortcut, if_pos (by omega : (2 + 4 * w) % 2 = 0)]; omega
    have second : shortcut (1 + 2 * w) = 2 + 3 * w := by
      simp only [shortcut, if_neg (by omega : (1 + 2 * w) % 2 ≠ 0)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first, second]

/-- Every anchor whose two arms have entered the positive cycle admits the
same two-arm factor replacement as the near-one anchor. -/
theorem failed_tripling_at_cycle_anchor (label : Nat → Bool)
    (invariant : ∀ n, label (shortcut n) = label n) (a k t : Nat)
    (first : (shortcut^[k]) a = 1 ∨ (shortcut^[k]) a = 2)
    (third : (shortcut^[k]) (3 * a) = 1 ∨ (shortcut^[k]) (3 * a) = 2) :
    FailedTripling label (a + 2 ^ k * (4 * t)) ↔ FailedTripling label (a + 2 ^ k * (3 * t)) := by
  have along (d n : Nat) : label ((shortcut^[d]) n) = label n := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', invariant, ih]
  have arm (x z : Nat) (cycle : (shortcut^[k]) x = 1 ∨ (shortcut^[k]) x = 2) :
      label (x + 2 ^ k * (4 * z)) = label (x + 2 ^ k * (3 * z)) := by
    obtain ⟨b, _, shift⟩ := iterate_translate k x
    let v := (shortcut^[k]) x
    calc
      _ = label ((shortcut^[k]) (x + 2 ^ k * (4 * z))) := (along k _).symm
      _ = label (v + 4 * (b * z)) := congrArg label (by rw [shift]; dsimp [v]; ac_rfl)
      _ = label (v + 3 * (b * z)) := by
        rw [← two_steps_at_cycle_lift cycle]
        exact (along 2 _).symm
      _ = label ((shortcut^[k]) (x + 2 ^ k * (3 * z))) := congrArg label (by rw [shift]; dsimp [v]; ac_rfl)
      _ = _ := along k _
  have one := arm a t first
  have two (d : Nat) : 3 * (a + 2 ^ k * (d * t)) = 3 * a + 2 ^ k * (d * (3 * t)) := by
    rw [Nat.mul_add]
    ac_rfl
  have triple : label (3 * (a + 2 ^ k * (4 * t))) = label (3 * (a + 2 ^ k * (3 * t))) := by
    rw [two 4, two 3]
    exact arm (3 * a) (3 * t) third
  simp only [FailedTripling, one, triple]

theorem failed_tripling_near_seven_compression (label : Nat → Bool)
    (invariant : ∀ n, label (shortcut n) = label n) (t : Nat) :
    FailedTripling label (7 + 8192 * t) ↔ FailedTripling label (7 + 6144 * t) := by
  have result := failed_tripling_at_cycle_anchor label invariant 7 11 t
    (by decide) (by decide)
  simpa only [← Nat.mul_assoc, show (2 : Nat) ^ 11 * 4 = 8192 by decide,
    show (2 : Nat) ^ 11 * 3 = 6144 by decide] using result

def CycleAnchorCovered (q : Nat) : Prop :=
  ∃ a k t, 0 < a ∧ a % 2 = 1 ∧ a % 3 ≠ 0 ∧ 0 < k ∧ 0 < t ∧
    q = a + 2 ^ k * (4 * t) ∧
    ((shortcut^[k]) a = 1 ∨ (shortcut^[k]) a = 2) ∧
    ((shortcut^[k]) (3 * a) = 1 ∨ (shortcut^[k]) (3 * a) = 2)

theorem covered_anchor_failure_has_smaller_unit (label : Nat → Bool)
    (invariant : ∀ n, label (shortcut n) = label n) {q : Nat}
    (covered : CycleAnchorCovered q) (fails : FailedTripling label q) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < q ∧ FailedTripling label p := by
  obtain ⟨a, k, t, ap, ao, unit, kp, tp, fit, first, third⟩ := covered
  let p := a + 2 ^ k * (3 * t)
  have difference : 0 < 2 ^ k * t := Nat.mul_pos (Nat.two_pow_pos k) tp
  have form : p = a + 3 * (2 ^ k * t) := by dsimp [p]; ac_rfl
  have q_form : q = a + 4 * (2 ^ k * t) := fit.trans (by ac_rfl)
  have odd_p : p % 2 = 1 := by
    cases k with
    | zero => omega
    | succ k => dsimp [p]; rw [pow_succ', Nat.mul_assoc]; omega
  have failed : FailedTripling label p :=
    (failed_tripling_at_cycle_anchor label invariant a k t first third).mp
      (by simpa only [← fit] using fails)
  exact ⟨p, by omega, odd_p, by omega, by omega, failed⟩

theorem near_seven_cycle_anchor_covered (t : Nat) (positive : 0 < t) : CycleAnchorCovered (7 + 8192 * t) := by
  refine ⟨7, 11, t, by decide, by decide, by decide, by decide, positive, ?_, by decide, by decide⟩
  rw [← Nat.mul_assoc (2 ^ 11), show (2 : Nat) ^ 11 * 4 = 8192 by decide]

end CollatzResearch

#print axioms CollatzResearch.failed_tripling_at_cycle_anchor
#print axioms CollatzResearch.failed_tripling_near_seven_compression
#print axioms CollatzResearch.covered_anchor_failure_has_smaller_unit
