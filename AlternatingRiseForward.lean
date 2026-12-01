import AlternatingRisePartners

namespace CollatzResearch

private theorem checked_forward_move {start finish : AffineBranch} {move : OrbitMove}
    (accepted : checkedMove start move = some finish) (forward : move = .half ∨ move = .odd)
    (t : Nat) : shortcut (affineValue start t) = affineValue finish t := by
  rcases start with ⟨a, b⟩
  rcases forward with rfl | rfl
  · by_cases guard : a % 2 = 0 ∧ b % 2 = 0
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change shortcut (a * t + b) = a / 2 * t + b / 2
      have input : a * t + b = b + 2 * (a / 2 * t) := by
        rw [← Nat.mul_assoc, show 2 * (a / 2) = a by omega, Nat.add_comm]
      rw [input, shortcut_translate, if_pos guard.2]
      simp [shortcut, guard.2, Nat.add_comm]
    · simp [checkedMove, guard] at accepted
  · by_cases guard : a % 2 = 0 ∧ b % 2 = 1
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change shortcut (a * t + b) = 3 * a / 2 * t + (3 * b + 1) / 2
      have input : a * t + b = b + 2 * (a / 2 * t) := by
        rw [← Nat.mul_assoc, show 2 * (a / 2) = a by omega, Nat.add_comm]
      have odd : b % 2 ≠ 0 := by omega
      rw [input, shortcut_translate, if_neg odd, show 3 * a / 2 = 3 * (a / 2) by omega]
      simp [shortcut, odd, Nat.mul_assoc, Nat.add_comm]
    · simp [checkedMove, guard] at accepted

private theorem checked_forward_path {start finish : AffineBranch} {word : List OrbitMove}
    (accepted : checkedPath start word = some finish)
    (forward : ∀ move ∈ word, move = .half ∨ move = .odd) (t : Nat) :
    (shortcut^[word.length]) (affineValue start t) = affineValue finish t := by
  induction word generalizing start with
  | nil =>
    have eq : start = finish := by simpa only [checkedPath, Option.some.injEq] using accepted
    subst finish
    rfl
  | cons move rest ih =>
    cases edge : checkedMove start move with
    | none => simp [checkedPath, edge] at accepted
    | some next =>
      have tail : checkedPath next rest = some finish := by simpa [checkedPath, edge] using accepted
      rw [List.length_cons, Function.iterate_succ_apply,
        checked_forward_move edge (forward move (List.mem_cons_self ..)) t]
      exact ih tail (fun hop member => forward hop (List.mem_cons_of_mem _ member))

private theorem three_partner (x : Nat) : oddThenRisePartner 3 x = 2 * x + 9 := by
  rw [odd_then_rise_partner_from_two 1 x]
  change 2 * (x + 5) - 1 = 2 * x + 9
  omega

private theorem four_partner (x : Nat) : oddThenRisePartner 4 x = 4 * x + 19 := by
  rw [odd_then_rise_partner_from_two 2 x]
  change 4 * (x + 5) - 1 = 4 * x + 19
  omega

def alternatingRiseCompanion (x : Nat) : Nat := (shortcut^[5]) (oddThenRisePartner 3 x)

private theorem companion_at_reset {x v : Nat} (entry : x + 17 = 16 * v) :
    alternatingRiseCompanion x = 81 * (v - 2) + 101 ∧
      (shortcut^[6]) (oddThenRisePartner 4 x) = alternatingRiseCompanion x := by
  have three := checked_forward_path (word := [.odd, .odd, .odd, .half, .odd])
    (start := (32, 39)) (finish := (81, 101)) (by decide)
    (by simp [List.mem_cons]) (v - 2)
  have four := checked_forward_path (word := [.odd, .odd, .odd, .odd, .half, .half])
    (start := (64, 79)) (finish := (81, 101)) (by decide)
    (by simp [List.mem_cons]) (v - 2)
  have input₃ : oddThenRisePartner 3 x = affineValue (32, 39) (v - 2) := by
    simp only [three_partner, affineValue]
    omega
  have input₄ : oddThenRisePartner 4 x = affineValue (64, 79) (v - 2) := by
    simp only [four_partner, affineValue]
    omega
  have out : alternatingRiseCompanion x = 81 * (v - 2) + 101 := by
    simpa only [alternatingRiseCompanion, input₃, affineValue, List.length_cons, List.length_nil] using three
  exact ⟨out, (by simpa only [input₄, out, affineValue, List.length_cons, List.length_nil] using four)⟩

private theorem minus_twenty_five_period {u : Nat} (positive : 0 < u) :
    (shortcut^[11]) (2048 * u - 25) = 2187 * u - 25 := by
  have phase := checked_forward_path
    (word := [.odd, .odd, .odd, .half, .odd, .odd, .odd, .half, .half, .half, .odd])
    (start := (2048, 2023)) (finish := (2187, 2162)) (by decide)
    (by simp [List.mem_cons]) (u - 1)
  change (shortcut^[11]) (2048 * (u - 1) + 2023) = 2187 * (u - 1) + 2162 at phase
  rwa [show 2048 * (u - 1) + 2023 = 2048 * u - 25 by omega,
    show 2187 * (u - 1) + 2162 = 2187 * u - 25 by omega] at phase

private theorem minus_twenty_five_periods {u : Nat} (positive : 0 < u) (periods : Nat) :
    (shortcut^[11 * periods]) (2048 ^ periods * u - 25) = 2187 ^ periods * u - 25 := by
  induction periods generalizing u with
  | zero => simp
  | succ periods ih =>
    rw [show 11 * (periods + 1) = 11 * periods + 11 by omega, Function.iterate_add_apply,
      pow_succ (2048 : Nat), show 2048 ^ periods * 2048 * u = 2048 * (2048 ^ periods * u) by ac_rfl,
      minus_twenty_five_period (Nat.mul_pos (by positivity) positive),
      show 2187 * (2048 ^ periods * u) = 2048 ^ periods * (2187 * u) by ac_rfl,
      ih (Nat.mul_pos (by decide) positive), pow_succ (2187 : Nat), Nat.mul_assoc]

private theorem rise_partner_moves_forward {w j : Nat} (residue : w % 16 = 11) :
    (shortcut^[2]) (oddThenRisePartner (j + 2) w) =
      oddThenRisePartner ((j + 1) + 2) (elevenRise w) := by
  let u := (w + 5) / 8
  have input : w + 5 = 8 * u := by dsimp [u]; omega
  have output : elevenRise w + 5 = 9 * u := by dsimp [elevenRise, u]; omega
  have source : oddThenRisePartner (j + 2) w = 2 ^ 2 * (2 ^ (j + 1) * u) - 1 := by
    rw [odd_then_rise_partner_from_two, input, pow_succ]
    change 2 ^ j * (8 * u) - 1 = 4 * (2 ^ j * 2 * u) - 1
    rw [show (8 : Nat) = 4 * 2 by decide]
    congr 1
    ac_rfl
  have finish : oddThenRisePartner ((j + 1) + 2) (elevenRise w) = 3 ^ 2 * (2 ^ (j + 1) * u) - 1 := by
    rw [odd_then_rise_partner_from_two, output]
    change 2 ^ (j + 1) * (9 * u) - 1 = 9 * (2 ^ (j + 1) * u) - 1
    rw [Nat.mul_left_comm]
  have positive : 0 < (2 : Nat) ^ (j + 1) * u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  rw [source, finish, all_odd_stretch positive]

private theorem rise_run_partner_moves_forward {w j rounds : Nat} (run : ElevenRiseRun w rounds) :
    (shortcut^[2 * rounds]) (oddThenRisePartner (j + 2) w) =
      oddThenRisePartner (j + 2 + rounds) ((elevenRise^[rounds]) w) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    rw [show 2 * (rounds + 1) = 2 + 2 * rounds by omega, Function.iterate_add_apply,
      ih (fun i before => run i (by omega)), Function.iterate_succ_apply' elevenRise rounds w]
    rw [show j + 2 + rounds = (j + rounds) + 2 by omega,
      show j + 2 + (rounds + 1) = (j + rounds + 1) + 2 by omega]
    exact rise_partner_moves_forward (run rounds (Nat.lt_succ_self _))

private theorem three_partner_phase_walk {x periods v : Nat}
    (positive : 0 < periods) (v_pos : 0 < v) (entry : x + 17 = 2048 ^ periods * v) :
    (shortcut^[11 * periods]) (oddThenRisePartner 3 x) =
      oddThenRisePartner 3 (2187 ^ periods * v - 17) := by
  let w := (2187 : Nat) ^ periods * v - 17
  have w_form : w + 17 = 2187 ^ periods * v := by
    have large : (2187 : Nat) ≤ 2187 ^ periods := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2187 : Nat)) positive
    have product := Nat.le_mul_of_pos_right (2187 ^ periods) v_pos
    dsimp [w]
    omega
  have partner_form {z p : Nat} (form : z + 17 = p * v) :
      oddThenRisePartner 3 z = p * (2 * v) - 25 := by
    rw [three_partner, show p * (2 * v) = 2 * (p * v) by ac_rfl]
    omega
  change (shortcut^[11 * periods]) (oddThenRisePartner 3 x) = oddThenRisePartner 3 w
  rw [partner_form entry, partner_form w_form]
  exact minus_twenty_five_periods (by omega : 0 < 2 * v) periods

/-- Follow the comparison through an eleven-step phase and any subsequent consecutive rises. -/
theorem alternating_rise_phase_and_run_companion {x periods v rounds : Nat}
    (positive : 0 < periods) (v_pos : 0 < v) (entry : x + 17 = 2048 ^ periods * v)
    (run : ElevenRiseRun (2187 ^ periods * v - 17) rounds) :
    (shortcut^[2 * rounds + 11 * periods]) (oddThenRisePartner 3 x) =
      oddThenRisePartner (3 + rounds) ((elevenRise^[rounds]) (2187 ^ periods * v - 17)) := by
  rw [Function.iterate_add_apply, three_partner_phase_walk positive v_pos entry]
  exact rise_run_partner_moves_forward (j := 1) run

/-- The comparison is synchronized across the eleven-step periods and the three-step rise. -/
theorem alternating_rise_step_companion {x y periods : Nat} (step : AlternatingRiseStep x periods y) :
    (shortcut^[11 * periods + 3]) (alternatingRiseCompanion x) = alternatingRiseCompanion y := by
  obtain ⟨v, positive, v_pos, entry, residue, exit, r, reset⟩ := step
  let w := (2187 : Nat) ^ periods * v - 17
  have residue : w % 16 = 11 := residue
  have exit : y = elevenRise w := exit
  have walk := three_partner_phase_walk positive v_pos entry
  have join := (companion_at_reset reset).2
  rw [alternatingRiseCompanion, ← Function.iterate_add_apply,
    show 11 * periods + 3 + 5 = 6 + (2 + 11 * periods) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, walk,
    rise_partner_moves_forward (j := 1) residue, ← exit, join]

theorem alternating_rise_path_companion {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) :
    (shortcut^[11 * schedule.sum + 3 * schedule.length]) (alternatingRiseCompanion x) =
      alternatingRiseCompanion y := by
  induction path with
  | nil => rfl
  | @cons x middle y periods rest step path ih =>
    have clock : 11 * (periods :: rest).sum + 3 * (periods :: rest).length =
        (11 * rest.sum + 3 * rest.length) + (11 * periods + 3) := by
      simp only [List.sum_cons, List.length_cons, Nat.mul_add]
      omega
    rw [clock, Function.iterate_add_apply, alternating_rise_step_companion step, ih]

theorem alternating_rise_companion_gt_two {x : Nat} (reset : 16 ∣ x + 17) :
    2 < alternatingRiseCompanion x := by
  obtain ⟨v, entry⟩ := reset
  rw [(companion_at_reset entry).1]
  omega

end CollatzResearch
