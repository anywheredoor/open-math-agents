import MixedRiseCyclePartners

namespace CollatzResearch

private theorem eleven_rise_step_advances_partner (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n length : Nat} (positive : 0 < length) (residue : n % 16 = 11) :
    label (oddThenRisePartner (length + 1) (elevenRise n)) = label (oddThenRisePartner length n) := by
  let u := (n + 5) / 8
  have input : n + 5 = 8 * u := by dsimp [u]; omega
  have output : elevenRise n + 5 = 9 * u := by dsimp [elevenRise, u]; omega
  have source : oddThenRisePartner length n = 2 ^ 2 * (2 ^ (length - 1) * u) - 1 := by
    by_cases one : length = 1
    · subst length
      rw [odd_then_rise_partner_one, show 1 - 1 = 0 by decide, pow_zero, Nat.one_mul]
      change (n + 3) / 2 = 4 * u - 1
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, length = j + 2 := ⟨length - 2, by omega⟩
      rw [odd_then_rise_partner_from_two, input, show j + 2 - 1 = j + 1 by omega, pow_succ]
      change 2 ^ j * (8 * u) - 1 = 4 * (2 ^ j * 2 * u) - 1
      rw [show (8 : Nat) = 4 * 2 by decide]
      congr 1
      ac_rfl
  have finish : oddThenRisePartner (length + 1) (elevenRise n) = 3 ^ 2 * (2 ^ (length - 1) * u) - 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    change oddThenRisePartner (j + 2) (elevenRise n) = 3 ^ 2 * (2 ^ (j + 1 - 1) * u) - 1
    rw [odd_then_rise_partner_from_two, output, Nat.add_sub_cancel]
    change 2 ^ j * (9 * u) - 1 = 9 * (2 ^ j * u) - 1
    rw [Nat.mul_left_comm]
  have u_pos : 0 < u := by omega
  have factor_pos : 0 < (2 : Nat) ^ (length - 1) * u := Nat.mul_pos (Nat.two_pow_pos _) u_pos
  rw [source, finish, ← all_odd_stretch factor_pos]
  exact shortcut_iterate_label label halve odd_step 2 _

theorem eleven_rise_run_advances_partner (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n length rounds : Nat} (positive : 0 < length) (run : ElevenRiseRun n rounds) :
    label (oddThenRisePartner (length + rounds) ((elevenRise^[rounds]) n)) =
      label (oddThenRisePartner length n) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    rw [Function.iterate_succ_apply']
    exact (eleven_rise_step_advances_partner label halve odd_step (by omega : 0 < length + rounds)
      (run rounds (Nat.lt_succ_self _))).trans (ih (fun i before => run i (by omega)))

/-- One positive lift of any number of eleven-cycle periods, followed
by a rising block and the congruence that restores the comparison. -/
def AlternatingRiseStep (x periods y : Nat) : Prop :=
  ∃ v, 0 < periods ∧ 0 < v ∧ x + 17 = 2048 ^ periods * v ∧
    let w := 2187 ^ periods * v - 17
    w % 16 = 11 ∧ y = elevenRise w ∧ 16 ∣ y + 17

inductive AlternatingRisePath : Nat → List Nat → Nat → Prop where
  | nil (x : Nat) : AlternatingRisePath x [] x
  | cons {x y z periods schedule} (step : AlternatingRiseStep x periods y)
      (rest : AlternatingRisePath y schedule z) : AlternatingRisePath x (periods :: schedule) z

theorem alternating_rise_terminal_preserves_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {x periods v rounds : Nat} (positive : 0 < periods) (v_pos : 0 < v)
    (entry : x + 17 = 2048 ^ periods * v) (run : ElevenRiseRun (2187 ^ periods * v - 17) rounds) :
    let z := (elevenRise^[rounds]) (2187 ^ periods * v - 17)
    label z = label x ∧ label (oddThenRisePartner (3 + rounds) z) = label (oddThenRisePartner 3 x) := by
  have phase_entry : x + 17 = 1 * (2048 ^ periods * v) := by simpa only [Nat.one_mul] using entry
  obtain ⟨native, comparison⟩ := eleven_cycle_preserves_rise_partner label halve odd_step
    RiseCyclePhasePair.threeFromSeventeen positive v_pos phase_entry
  simp only [Nat.one_mul] at native comparison
  have native_next := (eleven_rise_run_preserves_both_labels label halve odd_step run).1
  have advanced := eleven_rise_run_advances_partner label halve odd_step (by decide : 0 < 3) run
  exact ⟨native_next.trans native, advanced.trans comparison⟩

theorem alternating_rise_step_preserves_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {x periods y : Nat} (step : AlternatingRiseStep x periods y) :
    label y = label x ∧ label (oddThenRisePartner 3 y) = label (oddThenRisePartner 3 x) := by
  obtain ⟨v, positive, v_pos, entry, residue, exit, reset⟩ := step
  let w := (2187 : Nat) ^ periods * v - 17
  have residue : w % 16 = 11 := residue
  have next : y = elevenRise w := exit
  have run : ElevenRiseRun w 1 := by
    intro i before
    have zero : i = 0 := by omega
    simpa only [zero, Function.iterate_zero_apply] using residue
  obtain ⟨native, advanced⟩ := alternating_rise_terminal_preserves_comparison label halve odd_step
    positive v_pos entry run
  obtain ⟨r, reset_eq⟩ := reset
  have restored := four_rise_partner_joins_three_at_cycle_entry label halve odd_step reset_eq
  rw [next] at restored ⊢
  exact ⟨native, restored.symm.trans advanced⟩

theorem alternating_rise_path_preserves_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {x z : Nat} {schedule : List Nat} (path : AlternatingRisePath x schedule z) :
    label z = label x ∧ label (oddThenRisePartner 3 z) = label (oddThenRisePartner 3 x) := by
  induction path with
  | nil => exact ⟨rfl, rfl⟩
  | cons step _ ih =>
    obtain ⟨native, comparison⟩ := alternating_rise_step_preserves_comparison label halve odd_step step
    exact ⟨ih.1.trans native, ih.2.trans comparison⟩

def AlternatingRiseComparisonJoiningExit (length n : Nat) : Prop :=
  RiseCyclePartnerJoiningExit length n ∨ (length = 3 ∧ n % 2048 = 1807) ∨
    ((length = 4 ∨ length = 5) ∧ n % 512 = 349)

private theorem alternating_rise_checked_join (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {length n t : Nat} {main other finish : AffineBranch} {left right : List OrbitMove}
    (native : checkedPath main left = some finish) (partner : checkedPath other right = some finish)
    (main_form : n = affineValue main t) (other_form : oddThenRisePartner length n = affineValue other t) :
    label (oddThenRisePartner length n) = label n := by
  rw [other_form, main_form]
  exact (checkedPath_sound label halve odd_step partner t).trans
    (checkedPath_sound label halve odd_step native t).symm

theorem alternating_rise_comparison_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {length n : Nat} (exit : AlternatingRiseComparisonJoiningExit length n) :
    label (oddThenRisePartner length n) = label n := by
  rcases exit with old | ⟨rfl, three⟩ | ⟨rfl | rfl, later⟩
  · exact rise_cycle_partner_joins_at_exit label halve odd_step old
  · apply alternating_rise_checked_join label halve odd_step (t := n / 2048)
      (main := (2048, 1807)) (other := (4096, 3623)) (finish := (243, 215))
      (left := [.odd, .odd, .odd, .odd, .half, .half, .half, .half, .half, .half, .odd])
      (right := [.odd, .odd, .odd, .half, .odd, .odd, .half, .half, .half, .half, .half, .half]) (by decide) (by decide)
    · change n = 2048 * (n / 2048) + 1807
      omega
    · have formula := odd_then_rise_partner_from_two 1 n
      rw [formula]
      change 2 * (n + 5) - 1 = 4096 * (n / 2048) + 3623
      omega
  · apply alternating_rise_checked_join label halve odd_step (t := n / 512)
      (main := (512, 349)) (other := (2048, 1415)) (finish := (81, 56))
      (left := [.odd, .half, .half, .odd, .odd, .half, .half, .half, .odd])
      (right := [.odd, .odd, .odd, .half, .odd, .half, .half, .half, .half, .half, .half]) (by decide) (by decide)
    · change n = 512 * (n / 512) + 349
      omega
    · have formula := odd_then_rise_partner_from_two 2 n
      rw [formula]
      change 4 * (n + 5) - 1 = 2048 * (n / 512) + 1415
      omega
  · apply alternating_rise_checked_join label halve odd_step (t := n / 512)
      (main := (512, 349)) (other := (4096, 2831)) (finish := (81, 56))
      (left := [.odd, .half, .half, .odd, .odd, .half, .half, .half, .odd])
      (right := [.odd, .odd, .odd, .odd, .half, .half, .half, .half, .half, .half, .half, .half]) (by decide) (by decide)
    · change n = 512 * (n / 512) + 349
      omega
    · have formula := odd_then_rise_partner_from_two 3 n
      rw [formula]
      change 8 * (n + 5) - 1 = 4096 * (n / 512) + 2831
      omega

#print axioms eleven_rise_run_advances_partner
#print axioms alternating_rise_path_preserves_comparison
#print axioms alternating_rise_terminal_preserves_comparison
#print axioms alternating_rise_comparison_joins_at_exit

end CollatzResearch
