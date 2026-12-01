import AlternatingRiseForward
import AlternatingRiseLifts

namespace CollatzResearch

private theorem shortcut_from_one (k : Nat) : (shortcut^[k]) 1 = 1 ∨ (shortcut^[k]) 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with first | second
    · rw [first]
      exact Or.inr (by decide)
    · rw [second]
      exact Or.inl (by decide)

private theorem shortcut_clock_lt_hit_of_value_gt_two {entry value clock hit : Nat}
    (arrives : (shortcut^[clock]) entry = value) (high : 2 < value)
    (reaches : (shortcut^[hit]) entry = 1) : clock < hit := by
  apply Nat.lt_of_not_ge
  intro passed
  have cycle : (shortcut^[clock - hit]) 1 = value := by
    calc
      _ = (shortcut^[clock - hit]) ((shortcut^[hit]) entry) := by rw [reaches]
      _ = (shortcut^[clock - hit + hit]) entry := by rw [Function.iterate_add_apply]
      _ = _ := by rw [Nat.sub_add_cancel passed]; exact arrives
  have low : (shortcut^[clock - hit]) 1 ≤ 2 := by
    rcases shortcut_from_one (clock - hit) with first | second
    · rw [first]
      decide
    · rw [second]
  rw [cycle] at low
  exact (Nat.not_lt_of_ge low) high

private theorem alternating_rise_companion_arrival {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) :
    (shortcut^[11 * schedule.sum + 3 * schedule.length + 5]) (oddThenRisePartner 3 x) =
      alternatingRiseCompanion y :=
  (Function.iterate_add_apply shortcut (11 * schedule.sum + 3 * schedule.length)
    5 (oddThenRisePartner 3 x)).trans (alternating_rise_path_companion path)

/-- Every nonempty alternating prefix is completed on the companion orbit before it reaches one. -/
theorem alternating_rise_path_companion_clock_lt_hit {x y hit : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) (nonempty : schedule ≠ [])
    (reaches : (shortcut^[hit]) (oddThenRisePartner 3 x) = 1) :
    11 * schedule.sum + 3 * schedule.length + 5 < hit :=
  shortcut_clock_lt_hit_of_value_gt_two (alternating_rise_companion_arrival path)
    (alternating_rise_companion_gt_two (alternating_rise_path_exit_reset path nonempty)) reaches

/-- The same clock bounds any final eleven-step phase and consecutive rise run. -/
theorem alternating_rise_path_and_tail_clock_lt_hit {x y hit periods v rounds : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y)
    (positive : 0 < periods) (v_pos : 0 < v) (entry : y + 17 = 2048 ^ periods * v)
    (run : ElevenRiseRun (2187 ^ periods * v - 17) rounds)
    (reaches : (shortcut^[hit]) (oddThenRisePartner 3 x) = 1) :
    11 * schedule.sum + 3 * schedule.length + (2 * rounds + 11 * periods) < hit := by
  let clock := 11 * schedule.sum + 3 * schedule.length
  let tail := 2 * rounds + 11 * periods
  let finish := (elevenRise^[rounds]) (2187 ^ periods * v - 17)
  have room : 5 ≤ tail := by dsimp [tail]; omega
  have next : (shortcut^[tail - 5]) (alternatingRiseCompanion y) =
      oddThenRisePartner (3 + rounds) finish := by
    change (shortcut^[tail - 5]) ((shortcut^[5]) (oddThenRisePartner 3 y)) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel room]
    exact alternating_rise_phase_and_run_companion positive v_pos entry run
  have arrives : (shortcut^[clock + tail]) (oddThenRisePartner 3 x) =
      oddThenRisePartner (3 + rounds) finish := by
    have add : clock + tail = tail - 5 + (clock + 5) := by omega
    calc
      _ = (shortcut^[tail - 5 + (clock + 5)]) (oddThenRisePartner 3 x) :=
        congrArg (fun t => (shortcut^[t]) (oddThenRisePartner 3 x)) add
      _ = (shortcut^[tail - 5]) (alternatingRiseCompanion y) := by
        rw [Function.iterate_add_apply shortcut (tail - 5) (clock + 5),
          alternating_rise_companion_arrival path]
      _ = _ := next
  have high : 2 < oddThenRisePartner (3 + rounds) finish := by
    rw [show 3 + rounds = (rounds + 1) + 2 by omega, odd_then_rise_partner_from_two]
    have lower := Nat.le_mul_of_pos_left (finish + 5) (Nat.two_pow_pos (rounds + 1))
    omega
  exact shortcut_clock_lt_hit_of_value_gt_two arrives high reaches

private theorem alternating_rise_terminal_of_length_bound (cap : Nat) {x : Nat}
    (bounded : ∀ schedule y, AlternatingRisePath x schedule y → schedule.length ≤ cap) :
    ∃ schedule y, AlternatingRisePath x schedule y ∧ ∀ periods z, ¬AlternatingRiseStep y periods z := by
  induction cap generalizing x with
  | zero =>
    refine ⟨[], x, .nil x, ?_⟩
    intro periods z step
    have room := bounded [periods] z (.cons step (.nil z))
    simp at room
  | succ cap ih =>
    by_cases has_step : ∃ periods z, AlternatingRiseStep x periods z
    · obtain ⟨periods, z, step⟩ := has_step
      have tail_bound : ∀ schedule y, AlternatingRisePath z schedule y → schedule.length ≤ cap := by
        intro schedule y path
        exact Nat.le_of_succ_le_succ (bounded (periods :: schedule) y (.cons step path))
      obtain ⟨schedule, y, path, terminal⟩ := ih tail_bound
      exact ⟨periods :: schedule, y, .cons step path, terminal⟩
    · exact ⟨[], x, .nil x, fun periods z step => has_step ⟨periods, z, step⟩⟩

/-- The convergent comparison forces a finite alternating path ending at a point
that admits no further alternating block. -/
theorem alternating_rise_terminal_of_companion_hit {x hit : Nat}
    (reaches : (shortcut^[hit]) (oddThenRisePartner 3 x) = 1) :
    ∃ schedule y, AlternatingRisePath x schedule y ∧ ∀ periods z, ¬AlternatingRiseStep y periods z := by
  apply alternating_rise_terminal_of_length_bound hit
  intro schedule y path
  cases schedule with
  | nil => exact Nat.zero_le hit
  | cons periods schedule =>
    have clock := alternating_rise_path_companion_clock_lt_hit path (List.cons_ne_nil _ _) reaches
    omega

end CollatzResearch
