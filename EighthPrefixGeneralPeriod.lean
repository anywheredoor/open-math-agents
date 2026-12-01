import EighthPrefixAlternating
import EighthPrefixPeriodBounds

namespace CollatzResearch

private theorem eighth_cofactor_relation {x y q r periods scale : Nat}
    (step : AlternatingRiseStep x periods y) (entry : x + 17 = 24576 * q)
    (exit : y + 17 = 3 * scale * r) :
    ∃ u, q = 2 ^ (11 * (periods - 1)) * u ∧ 3 ^ (7 * periods + 2) * u = 2 * scale * r + 1 := by
  obtain ⟨positive, _, a, _, source, finish⟩ := alternating_rise_step_iff_exponents.mp step
  let e := 11 * (periods - 1)
  have power : (2 : Nat) ^ (11 * periods + 2) = 8192 * 2 ^ e := by
    rw [show 11 * periods + 2 = 13 + e by dsimp [e]; omega, pow_add]
    rfl
  have input : 3 * q = 2 ^ e * a := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8192)
    rw [source, power, Nat.mul_assoc] at entry
    rw [← Nat.mul_assoc 8192]
    exact entry.symm
  have divides : 3 ∣ a :=
    (((show Nat.Coprime 3 2 by decide).pow_right e).dvd_of_dvd_mul_left ⟨q, input.symm⟩)
  obtain ⟨u, a_form⟩ := divides
  refine ⟨u, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [input, a_form, Nat.mul_left_comm]
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      _ = 2 * (y + 17) + 3 := by rw [finish, a_form, Nat.mul_left_comm]
      _ = _ := by rw [exit]; ring

/-- Normalized cofactors across an aligned alternating block of arbitrary period. -/
theorem aligned_eighth_cofactor_relation {x y q r periods : Nat}
    (step : AlternatingRiseStep x periods y) (entry : x + 17 = 24576 * q) (exit : y + 17 = 24576 * r) :
    ∃ u, q = 2 ^ (11 * (periods - 1)) * u ∧ 3 ^ (7 * periods + 2) * u = 16384 * r + 1 :=
  eighth_cofactor_relation (scale := 8192) step entry exit

/-- Every exit from an alternating block admits a cofactor at scale 48. -/
theorem reset_eighth_cofactor_relation {x y q periods : Nat}
    (step : AlternatingRiseStep x periods y) (entry : x + 17 = 24576 * q) :
    ∃ r u, y + 17 = 48 * r ∧ q = 2 ^ (11 * (periods - 1)) * u ∧
      3 ^ (7 * periods + 2) * u = 32 * r + 1 := by
  obtain ⟨_, reset, a, _, _, finish⟩ := alternating_rise_step_iff_exponents.mp step
  have finish_mod : ((3 : Nat) ^ (7 * periods + 2) * a) % 3 = 0 := by
    rw [show 7 * periods + 2 = (7 * periods + 1) + 1 by omega, pow_succ', Nat.mul_assoc, Nat.mul_mod_right]
  rw [← finish] at finish_mod
  have ternary : 3 ∣ y + 17 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨r, exit⟩ := (show Nat.Coprime 3 16 by decide).mul_dvd_of_dvd_of_dvd ternary reset
  obtain ⟨u, source, cross⟩ := eighth_cofactor_relation (scale := 16) step entry exit
  exact ⟨r, u, exit, source, cross⟩

private def eighthPrefixPhaseOdds (periods : Nat) : Nat :=
  (11 * (periods - 1) - 6) / 2 + 2 + (11 * (periods - 1)) % 2

private def eighthPrefixPhaseCenter (periods : Nat) : Nat :=
  1 + (11 * (periods - 1)) % 2

private theorem eighth_prefix_period_initial_walk {periods : Nat} (multiple : 2 ≤ periods) (u : Nat) :
    let e := 11 * (periods - 1)
    (shortcut^[e]) (2 ^ e * u + 6) = 3 ^ eighthPrefixPhaseOdds periods * u + eighthPrefixPhaseCenter periods := by
  let e := 11 * (periods - 1)
  let h := (e - 6) / 2
  let bit := e % 2
  have e_large : 6 ≤ e := by dsimp [e]; omega
  have length : e = 2 * h + 6 + bit := by dsimp [h, bit]; omega
  have binary : (2 : Nat) ^ e * u = 2 ^ (2 * h + 6) * (2 ^ bit * u) := by
    calc
      _ = (2 : Nat) ^ (2 * h + 6 + bit) * u := congrArg (fun n => (2 : Nat) ^ n * u) length
      _ = _ := by rw [pow_add, Nat.mul_assoc]
  change (shortcut^[e]) (2 ^ e * u + 6) = 3 ^ (h + 2 + bit) * u + (1 + bit)
  rw [binary, length, Nat.add_comm (2 * h + 6) bit, Function.iterate_add_apply,
    aligned_eighth_prefix_follows_positive_cycle]
  have bit_cases : bit = 0 ∨ bit = 1 := by dsimp [bit]; omega
  rcases bit_cases with zero | one
  · simp only [zero, Function.iterate_zero_apply, pow_zero, Nat.one_mul, Nat.add_zero]
  · simp only [one, Function.iterate_one, pow_one, pow_succ (3 : Nat) (h + 2)]
    rw [show (3 : Nat) ^ (h + 2) * (2 * u) = 2 * (3 ^ (h + 2) * u) by ac_rfl]
    have odd_shortcut (a : Nat) : shortcut (2 * a + 1) = 3 * a + 2 := by
      simp only [shortcut, if_neg (show (2 * a + 1) % 2 ≠ 0 by omega)]
      omega
    rw [odd_shortcut]
    ring

private theorem tail_odd_count_on_cofactor_progression {power u r residue m c : Nat}
    (relation : 3 ^ power * u = 16384 * r + 1) (known : 3 ^ power * residue % 16384 = 1)
    (small : residue < 16384) :
    oddSteps 14 (3 ^ m * u + c) = oddSteps 14 (3 ^ m * residue + c) := by
  have aligned : 3 ^ power * u ≡ 3 ^ power * residue [MOD 16384] := by
    change 3 ^ power * u % 16384 = 3 ^ power * residue % 16384
    rw [relation, Nat.mul_add_mod_self_left, known]
  have coprime : (16384 : Nat).Coprime (3 ^ power) := (by decide : Nat.Coprime 16384 3).pow_right _
  have mod_eq := Nat.ModEq.cancel_left_of_coprime coprime aligned
  have remainder : u % 16384 = residue := (show u % 16384 = residue % 16384 from mod_eq).trans (Nat.mod_eq_of_lt small)
  let t := u / 16384
  have u_form : u = residue + 16384 * t := by rw [← remainder]; exact (Nat.mod_add_div u 16384).symm
  have input : 3 ^ m * u + c = 3 ^ m * residue + c + 2 ^ 14 * (3 ^ m * t) := by
    rw [u_form, show (2 : Nat) ^ 14 = 16384 by decide]
    ring
  rw [input]
  exact (shortcut_translate_odd_count 14 (3 ^ m * residue + c) (3 ^ m * t)).1

private theorem eighth_prefix_phase_odds_bound {periods : Nat} (multiple : 2 ≤ periods) :
    2 * eighthPrefixPhaseOdds periods ≤ 11 * periods - 12 := by
  let e := 11 * (periods - 1)
  let h := (e - 6) / 2
  let bit := e % 2
  have e_large : 6 ≤ e := by dsimp [e]; omega
  have length : e = 2 * h + 6 + bit := by dsimp [h, bit]; omega
  have bit_small : bit < 2 := Nat.mod_lt _ (by decide)
  change 2 * (h + 2 + bit) ≤ 11 * periods - 12
  dsimp [e] at length
  omega

private theorem eighth_prefix_phase_odd_budget {periods u r : Nat} (multiple : 2 ≤ periods)
    (relation : 3 ^ (7 * periods + 2) * u = 16384 * r + 1) :
    let m := eighthPrefixPhaseOdds periods
    let c := eighthPrefixPhaseCenter periods
    m + oddSteps 14 (3 ^ m * u + c) ≤ 7 * periods + 2 := by
  by_cases large : 4 ≤ periods
  · let m := eighthPrefixPhaseOdds periods
    let c := eighthPrefixPhaseCenter periods
    change m + oddSteps 14 (3 ^ m * u + c) ≤ 7 * periods + 2
    have bounded : 2 * m ≤ 11 * periods - 12 := eighth_prefix_phase_odds_bound multiple
    have tail_bound := odd_steps_le_shortcuts 14 (3 ^ m * u + c)
    omega
  · have small : periods = 2 ∨ periods = 3 := by omega
    rcases small with rfl | rfl
    · change 5 + oddSteps 14 (3 ^ 5 * u + 2) ≤ 16
      have count := tail_odd_count_on_cofactor_progression (m := 5) (c := 2)
        relation (residue := 14529) (by decide) (by decide)
      rw [count]
      decide
    · change 10 + oddSteps 14 (3 ^ 10 * u + 1) ≤ 23
      have count := tail_odd_count_on_cofactor_progression (m := 10) (c := 1)
        relation (residue := 8547) (by decide) (by decide)
      rw [count]
      decide

/-- A multi-period aligned block transports the eighth-prefix comparison with
at most 875 added after division by a power of three. -/
theorem aligned_eighth_prefix_multiple_period_forward {periods u r : Nat} (multiple : 2 ≤ periods)
    (relation : 3 ^ (7 * periods + 2) * u = 16384 * r + 1) :
    let y := (shortcut^[11 * periods + 3]) (2 ^ (11 * (periods - 1)) * u + 6)
    ∃ d, d ≤ 7 * periods + 2 ∧ 3 * periods ≤ 2 * d + 12 ∧ r < 3 ^ d * y ∧
      3 ^ d * y ≤ r + 875 * 3 ^ d ∧
      ∀ t, (shortcut^[11 * periods + 3]) (2 ^ (11 * (periods - 1)) * (u + 16384 * t) + 6) =
        y + 3 ^ (7 * periods + 2 - d) * t := by
  let m := eighthPrefixPhaseOdds periods
  let c := eighthPrefixPhaseCenter periods
  let n := (3 : Nat) ^ m * u + c
  let j := oddSteps 14 n
  let d := 7 * periods + 2 - (m + j)
  have budget : m + j ≤ 7 * periods + 2 := eighth_prefix_phase_odd_budget multiple relation
  have ternary : d + j + m = 7 * periods + 2 := by dsimp [d]; omega
  have d_bound : 3 * periods ≤ 2 * d + 12 := by
    have m_bound : 2 * m ≤ 11 * periods - 12 := eighth_prefix_phase_odds_bound multiple
    have j_small : j ≤ 14 := odd_steps_le_shortcuts 14 n
    omega
  have center_bound : c ≤ 2 := by dsimp [c, eighthPrefixPhaseCenter]; omega
  have reindexed : 3 ^ (d + j + m) * u = 16384 * r + 1 := by rw [ternary]; exact relation
  have tail := eighth_prefix_tail_offset (allowance := 875) n (by rfl)
    (show j = oddSteps 14 n from rfl) center_bound (by decide) reindexed
  have walk : (shortcut^[11 * periods + 3]) (2 ^ (11 * (periods - 1)) * u + 6) =
      (shortcut^[14]) n := by
    rw [show 11 * periods + 3 = 14 + 11 * (periods - 1) by omega, Function.iterate_add_apply]
    have first := eighth_prefix_period_initial_walk multiple u
    exact congrArg (fun a => (shortcut^[14]) a) first
  refine ⟨d, by dsimp [d]; omega, d_bound, ?_, ?_, ?_⟩
  · rw [walk]
    exact tail.1
  · rw [walk]
    exact tail.2
  · intro t
    have shift :
        3 ^ m * (u + 16384 * t) + c = n + 2 ^ 14 * (3 ^ m * t) := by
      dsimp [n]
      ring
    have grow := (shortcut_translate_odd_count 14 n (3 ^ m * t)).2
    have power : 7 * periods + 2 - d = j + m := by omega
    rw [walk, show 11 * periods + 3 = 14 + 11 * (periods - 1) by omega,
      Function.iterate_add_apply, eighth_prefix_period_initial_walk multiple (u + 16384 * t)]
    change (shortcut^[14]) (3 ^ m * (u + 16384 * t) + c) = _
    rw [shift, grow, power, pow_add, Nat.mul_assoc]

/-- At every reset of a multi-period block, including one with no next
aligned block, the comparison is within 22 of the divided exit cofactor. -/
theorem reset_eighth_prefix_multiple_period_forward {periods u r : Nat} (multiple : 2 ≤ periods)
    (relation : 3 ^ (7 * periods + 2) * u = 32 * r + 1) :
    let y := (shortcut^[11 * (periods - 1) + 5]) (2 ^ (11 * (periods - 1)) * u + 6)
    ∃ d, d ≤ 7 * periods + 2 ∧ 3 * periods + 6 ≤ 2 * d ∧ r < 3 ^ d * y ∧
      3 ^ d * y ≤ r + 22 * 3 ^ d ∧
      ∀ t, (shortcut^[11 * (periods - 1) + 5]) (2 ^ (11 * (periods - 1)) * (u + 32 * t) + 6) =
        y + 3 ^ (7 * periods + 2 - d) * t := by
  let m := eighthPrefixPhaseOdds periods
  let c := eighthPrefixPhaseCenter periods
  let n := (3 : Nat) ^ m * u + c
  let j := oddSteps 5 n
  let d := 7 * periods + 2 - (m + j)
  have m_bound : 2 * m ≤ 11 * periods - 12 := eighth_prefix_phase_odds_bound multiple
  have j_bound : j ≤ 5 := odd_steps_le_shortcuts 5 n
  have budget : m + j ≤ 7 * periods + 2 := by omega
  have ternary : d + j + m = 7 * periods + 2 := by dsimp [d]; omega
  have d_bound : 3 * periods + 6 ≤ 2 * d := by dsimp [d]; omega
  have center_bound : c ≤ 2 := by dsimp [c, eighthPrefixPhaseCenter]; omega
  have reindexed : 3 ^ (d + j + m) * u = 2 ^ 5 * r + 1 := by rw [ternary]; exact relation
  have tail := eighth_prefix_tail_offset (allowance := 22) n (by rfl)
    (show j = oddSteps 5 n from rfl) center_bound (by decide) reindexed
  have walk : (shortcut^[11 * (periods - 1) + 5]) (2 ^ (11 * (periods - 1)) * u + 6) =
      (shortcut^[5]) n := by
    rw [Nat.add_comm (11 * (periods - 1)) 5, Function.iterate_add_apply]
    exact congrArg (fun a => (shortcut^[5]) a) (eighth_prefix_period_initial_walk multiple u)
  refine ⟨d, by dsimp [d]; omega, d_bound, ?_, ?_, ?_⟩
  · rw [walk]
    exact tail.1
  · rw [walk]
    exact tail.2
  · intro t
    have shift : 3 ^ m * (u + 32 * t) + c = n + 2 ^ 5 * (3 ^ m * t) := by
      dsimp [n]
      ring
    have grow := (shortcut_translate_odd_count 5 n (3 ^ m * t)).2
    have power : 7 * periods + 2 - d = j + m := by omega
    rw [walk, Nat.add_comm (11 * (periods - 1)) 5, Function.iterate_add_apply,
      eighth_prefix_period_initial_walk multiple (u + 32 * t)]
    change (shortcut^[5]) (3 ^ m * (u + 32 * t) + c) = _
    rw [shift, grow, power, pow_add, Nat.mul_assoc]

#print axioms aligned_eighth_cofactor_relation
#print axioms aligned_eighth_prefix_multiple_period_forward
#print axioms reset_eighth_cofactor_relation
#print axioms reset_eighth_prefix_multiple_period_forward

end CollatzResearch
