import OddThenRiseExits
import OddThenRisePrefixComparisons

namespace CollatzResearch

private theorem eleven_cycle_lift_from_word (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {center v : Nat} {word : String} (small : center ≤ 2048) (positive : 0 < v)
    (certificate : checkedComparisonWord (2048, 2048 - center) word =
      some ((2187, 2187 - center), [])) :
    label (2048 * v - center) = label (2187 * v - center) := by
  have walked := ordinary_comparison_word_labels label halve odd_step certificate (v - 1)
  change label (2048 * (v - 1) + (2048 - center)) =
    label (2187 * (v - 1) + (2187 - center)) at walked
  rw [show 2048 * v - center = 2048 * (v - 1) + (2048 - center) by omega,
    show 2187 * v - center = 2187 * (v - 1) + (2187 - center) by omega]
  exact walked

def ElevenCyclePhase (center : Nat) : Prop :=
  center = 17 ∨ center = 25 ∨ center = 37 ∨ center = 41

theorem eleven_cycle_phase_label_powers (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {center v : Nat} (phase : ElevenCyclePhase center) (periods : Nat) (positive : 0 < v) :
    label (2048 ^ periods * v - center) = label (2187 ^ periods * v - center) := by
  apply centered_cycle_label_powers label (by decide) (by decide) ?_ periods positive
  intro w w_pos
  rcases phase with rfl | rfl | rfl | rfl
  · simpa only [pow_one] using negative_seventeen_cycle_powers label halve odd_step 1 w_pos
  · exact eleven_cycle_lift_from_word label halve odd_step (by decide) w_pos
      (word := "OOOHOOOHHHO") (by decide)
  · exact eleven_cycle_lift_from_word label halve odd_step (by decide) w_pos
      (word := "OOHOOOHHHOO") (by decide)
  · exact eleven_cycle_lift_from_word label halve odd_step (by decide) w_pos
      (word := "OOOHHHOOOOH") (by decide)

/-- Initial rise count, native center, comparison center, comparison scale,
and native scale for the exact switches between two signed phases. -/
inductive RiseCyclePhasePair : Nat → Nat → Nat → Nat → Nat → Prop where
  | one : RiseCyclePhasePair 1 37 17 1 2
  | two : RiseCyclePhasePair 2 41 37 1 1
  | threeFromSeventeen : RiseCyclePhasePair 3 17 25 2 1
  | threeFromTwentyFive : RiseCyclePhasePair 3 25 41 2 1

private theorem rise_cycle_phase_pair_formula {length center other a b w : Nat}
    (pair : RiseCyclePhasePair length center other a b) (large : 2048 ≤ w) :
    oddThenRisePartner length (b * w - center) = a * w - other := by
  cases pair with
  | one => rw [odd_then_rise_partner_one]; omega
  | two => rw [odd_then_rise_partner_two]; omega
  | threeFromSeventeen =>
    rw [show oddThenRisePartner 3 (1 * w - 17) = 2 * (1 * w - 17 + 5) - 1 from
      odd_then_rise_partner_from_two 1 _]
    omega
  | threeFromTwentyFive =>
    rw [show oddThenRisePartner 3 (1 * w - 25) = 2 * (1 * w - 25 + 5) - 1 from
      odd_then_rise_partner_from_two 1 _]
    omega

/-- Both labels are preserved through arbitrarily many periods. -/
theorem eleven_cycle_preserves_rise_partner (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {x length center other a b periods v : Nat}
    (pair : RiseCyclePhasePair length center other a b)
    (positive : 0 < periods) (v_pos : 0 < v)
    (entry : x + center = b * (2048 ^ periods * v)) :
    let z := b * (2187 ^ periods * v) - center
    label z = label x ∧ label (oddThenRisePartner length z) = label (oddThenRisePartner length x) := by
  have source : x = b * (2048 ^ periods * v) - center := by omega
  have a_pos : 0 < a := by cases pair <;> decide
  have b_pos : 0 < b := by cases pair <;> decide
  have native_phase : ElevenCyclePhase center := by cases pair <;> simp [ElevenCyclePhase]
  have comparison_phase : ElevenCyclePhase other := by cases pair <;> simp [ElevenCyclePhase]
  have start_bound : (2048 : Nat) ≤ 2048 ^ periods * v := by
    have power_bound : (2048 : Nat) ≤ 2048 ^ periods := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2048 : Nat)) positive
    exact power_bound.trans (Nat.le_mul_of_pos_right _ v_pos)
  have end_bound : (2048 : Nat) ≤ 2187 ^ periods * v := by
    have power_bound : (2187 : Nat) ≤ 2187 ^ periods := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2187 : Nat)) positive
    exact (by decide : 2048 ≤ (2187 : Nat)).trans (power_bound.trans (Nat.le_mul_of_pos_right _ v_pos))
  have native := eleven_cycle_phase_label_powers label halve odd_step native_phase periods (Nat.mul_pos b_pos v_pos)
  rw [Nat.mul_left_comm (2048 ^ periods) b v, Nat.mul_left_comm (2187 ^ periods) b v, ← source] at native
  have comparison := eleven_cycle_phase_label_powers label halve odd_step comparison_phase periods (Nat.mul_pos a_pos v_pos)
  rw [Nat.mul_left_comm (2048 ^ periods) a v, Nat.mul_left_comm (2187 ^ periods) a v,
    ← rise_cycle_phase_pair_formula pair start_bound, ← rise_cycle_phase_pair_formula pair end_bound,
    ← source] at comparison
  exact ⟨native.symm, comparison.symm⟩

/-- A rise run can switch to the eleven-cycle lifts at any of four phase pairs. -/
theorem rise_then_eleven_cycle_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u length center other a b periods v : Nat}
    (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (bad : label p = false) (half : label (p / 2) = true)
    (pair : RiseCyclePhasePair length center other a b)
    (run : ElevenRiseRun (pureOddThenHalf k u) length)
    (positive : 0 < periods) (v_pos : 0 < v)
    (entry : ((elevenRise^[length]) (pureOddThenHalf k u)) + center = b * (2048 ^ periods * v)) :
    let z := b * (2187 ^ periods * v) - center
    label z = false ∧ label (oddThenRisePartner length z) = true := by
  obtain ⟨native, comparison⟩ := eleven_cycle_preserves_rise_partner label halve odd_step pair positive v_pos entry
  have length_pos : 0 < length := by cases pair <;> decide
  have good := pure_odd_then_rise_comparison_true label halve odd_step form u_odd half length_pos run
  have still_bad := pure_odd_then_rise_exit_false label halve odd_step form u_odd bad run
  exact ⟨native.trans still_bad, comparison.trans good⟩

theorem four_rise_partner_joins_three_at_cycle_entry (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {x v : Nat} (entry : x + 17 = 16 * v) :
    label (oddThenRisePartner 4 x) = label (oddThenRisePartner 3 x) := by
  have left := ordinary_comparison_word_labels label halve odd_step
    (show checkedComparisonWord (64, 79) "OOOOHH" = some ((81, 101), []) by decide) (v - 2)
  have right := ordinary_comparison_word_labels label halve odd_step
    (show checkedComparisonWord (32, 39) "OOOHO" = some ((81, 101), []) by decide) (v - 2)
  have four := odd_then_rise_partner_from_two 2 x
  have three := odd_then_rise_partner_from_two 1 x
  change oddThenRisePartner 4 x = 4 * (x + 5) - 1 at four
  change oddThenRisePartner 3 x = 2 * (x + 5) - 1 at three
  rw [four, three, show 4 * (x + 5) - 1 = affineValue (64, 79) (v - 2) by
      change 4 * (x + 5) - 1 = 64 * (v - 2) + 79
      omega,
    show 2 * (x + 5) - 1 = affineValue (32, 39) (v - 2) by
      change 2 * (x + 5) - 1 = 32 * (v - 2) + 39
      omega]
  exact left.trans right.symm

/-- Four rises also reach the same comparison by first joining the
comparison associated with three rises at the eleven-cycle entry. -/
theorem four_rises_then_eleven_cycle_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u periods v : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (bad : label p = false) (half : label (p / 2) = true)
    (run : ElevenRiseRun (pureOddThenHalf k u) 4) (positive : 0 < periods) (v_pos : 0 < v)
    (entry : ((elevenRise^[4]) (pureOddThenHalf k u)) + 17 = 2048 ^ periods * v) :
    let z := 2187 ^ periods * v - 17
    label z = false ∧ label (oddThenRisePartner 3 z) = true := by
  let x := (elevenRise^[4]) (pureOddThenHalf k u)
  have first : x + 17 = 16 * (128 * (2048 ^ (periods - 1) * v)) := by
    change x + 17 = _ at entry
    rw [entry, ← Nat.mul_assoc 16 128, show 16 * 128 = 2048 by decide, ← Nat.mul_assoc,
      ← pow_succ', Nat.sub_add_cancel positive]
  have partner := four_rise_partner_joins_three_at_cycle_entry label halve odd_step first
  have good := pure_odd_then_rise_comparison_true label halve odd_step form u_odd half (by decide) run
  have still_bad := pure_odd_then_rise_exit_false label halve odd_step form u_odd bad run
  have scaled_entry : x + 17 = 1 * (2048 ^ periods * v) := by simpa only [Nat.one_mul] using entry
  obtain ⟨native, comparison⟩ := eleven_cycle_preserves_rise_partner label halve odd_step
    RiseCyclePhasePair.threeFromSeventeen positive v_pos scaled_entry
  simp only [Nat.one_mul] at native comparison
  exact ⟨native.trans still_bad, comparison.trans (partner.symm.trans good)⟩

def elevenCycleEntryTernaryExponent (center : Nat) : Nat :=
  if center = 41 then 2 else if center = 17 then 1 else 0

private theorem rise_cycle_center_entry_valuation {length center other a b x : Nat}
    (pair : RiseCyclePhasePair length center other a b) (divides : 27 ∣ x + 5) :
    let e := elevenCycleEntryTernaryExponent center
    3 ^ e ∣ x + center ∧ ¬3 ^ (e + 1) ∣ x + center := by
  obtain ⟨t, form⟩ := divides
  cases pair <;> simp [elevenCycleEntryTernaryExponent, Nat.dvd_iff_mod_eq_zero] <;> omega

/-- The offset at the new center fixes the ternary valuation at entry.
Each complete eleven-cycle then adds exactly seven ternary places. -/
theorem rise_then_eleven_cycle_terminal_ternary_divisibility
    {k u length center other a b periods v : Nat} (u_odd : u % 2 = 1)
    (pair : RiseCyclePhasePair length center other a b)
    (run : ElevenRiseRun (pureOddThenHalf k u) length)
    (positive : 0 < periods) (v_pos : 0 < v)
    (entry : ((elevenRise^[length]) (pureOddThenHalf k u)) + center = b * (2048 ^ periods * v)) :
    let z := b * (2187 ^ periods * v) - center
    let e := elevenCycleEntryTernaryExponent center
    3 ^ (7 * periods + e) ∣ z + center ∧ ¬3 ^ (7 * periods + e + 1) ∣ z + center := by
  let x := (elevenRise^[length]) (pureOddThenHalf k u)
  let z := b * (2187 ^ periods * v) - center
  let e := elevenCycleEntryTernaryExponent center
  have length_pos : 0 < length := by cases pair <;> decide
  have center_bound : center ≤ 41 := by cases pair <;> decide
  have b_pos : 0 < b := by cases pair <;> decide
  have power_dvd : (3 : Nat) ^ (2 * length + 2) ∣ x + 5 :=
    (pure_odd_then_rise_terminal_ternary_divisibility u_odd run).1
  have divides : 27 ∣ x + 5 :=
    (pow_dvd_pow 3 (by omega : 3 ≤ 2 * length + 2)).trans power_dvd
  obtain ⟨before, not_before⟩ := rise_cycle_center_entry_valuation pair divides
  have product : x + center = 2048 ^ periods * (b * v) := by
    change x + center = _ at entry
    rw [entry, Nat.mul_left_comm]
  change (3 : Nat) ^ e ∣ x + center at before
  change ¬(3 : Nat) ^ (e + 1) ∣ x + center at not_before
  rw [product] at before not_before
  have coprime : Nat.Coprime (3 ^ e) (2048 ^ periods) :=
    (((show Nat.Coprime 3 2 by decide).pow_left e).pow_right 11).pow_right periods
  have base_dvd := coprime.dvd_of_dvd_mul_left before
  have base_not : ¬(3 : Nat) ^ (e + 1) ∣ b * v :=
    fun h => not_before (Nat.dvd_mul_left_of_dvd h _)
  have lower : (2187 : Nat) ≤ 2187 ^ periods := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2187 : Nat)) positive
  have large : center ≤ (2187 : Nat) ^ periods * (b * v) := center_bound.trans ((by decide : 41 ≤ 2187).trans
    (lower.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos b_pos v_pos))))
  have final : z + center = (3 : Nat) ^ (7 * periods) * (b * v) := by
    rw [pow_mul, show (3 : Nat) ^ 7 = 2187 by decide, Nat.mul_left_comm (2187 ^ periods) b v]
    exact Nat.sub_add_cancel (by rwa [Nat.mul_left_comm b (2187 ^ periods) v])
  change (3 : Nat) ^ (7 * periods + e) ∣ z + center ∧ ¬3 ^ (7 * periods + e + 1) ∣ z + center
  constructor
  · rw [final, pow_add, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < (3 : Nat)))]
    exact base_dvd
  · rw [final, show 7 * periods + e + 1 = 7 * periods + (e + 1) by omega, pow_add,
      Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < (3 : Nat)))]
    exact base_not

def RiseCyclePartnerJoiningExit (length n : Nat) : Prop :=
  OddThenRiseJoiningExit length n ∨
    (length = 3 ∧ (n % 64 = 52 ∨ n % 128 = 4 ∨ n % 256 = 13))

private theorem three_rise_cycle_checked_join (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n t : Nat} {main other finish : AffineBranch} {left right : List OrbitMove}
    (native : checkedPath main left = some finish) (partner : checkedPath other right = some finish)
    (main_form : n = affineValue main t) (other_form : 2 * n + 9 = affineValue other t) :
    label (2 * n + 9) = label n := by
  rw [other_form, main_form]
  exact (checkedPath_sound label halve odd_step partner t).trans
    (checkedPath_sound label halve odd_step native t).symm

theorem rise_cycle_partner_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {length n : Nat} (exit : RiseCyclePartnerJoiningExit length n) :
    label (oddThenRisePartner length n) = label n := by
  rcases exit with previous | ⟨rfl, classes⟩
  · exact odd_then_rise_partner_joins_at_exit label halve odd_step previous
  have comparison : oddThenRisePartner 3 n = 2 * n + 9 := by
    have formula := odd_then_rise_partner_from_two 1 n
    change oddThenRisePartner 3 n = 2 * (n + 5) - 1 at formula
    rw [formula]
    omega
  rw [comparison]
  rcases classes with first | second | third
  · apply three_rise_cycle_checked_join label halve odd_step (t := n / 64)
      (main := (64, 52)) (other := (128, 113)) (finish := (9, 8))
      (left := [.half, .half, .odd, .half, .half, .odd])
      (right := [.odd, .half, .odd, .half, .half, .half, .half]) (by decide) (by decide)
    · change n = 64 * (n / 64) + 52
      omega
    · change 2 * n + 9 = 128 * (n / 64) + 113
      omega
  · apply three_rise_cycle_checked_join label halve odd_step (t := n / 128)
      (main := (128, 4)) (other := (256, 17)) (finish := (27, 2))
      (left := [.half, .half, .odd, .half, .odd, .half, .odd])
      (right := [.odd, .half, .odd, .half, .half, .odd, .half, .half]) (by decide) (by decide)
    · change n = 128 * (n / 128) + 4
      omega
    · change 2 * n + 9 = 256 * (n / 128) + 17
      omega
  · apply three_rise_cycle_checked_join label halve odd_step (t := n / 256)
      (main := (256, 13)) (other := (512, 35)) (finish := (27, 2))
      (left := [.odd, .half, .half, .odd, .half, .half, .half, .odd])
      (right := [.odd, .odd, .half, .half, .half, .half, .odd, .half, .half]) (by decide) (by decide)
    · change n = 256 * (n / 256) + 13
      omega
    · change 2 * n + 9 = 512 * (n / 256) + 35
      omega

#print axioms eleven_cycle_phase_label_powers
#print axioms rise_then_eleven_cycle_comparison
#print axioms four_rises_then_eleven_cycle_comparison
#print axioms rise_cycle_partner_joins_at_exit
#print axioms rise_then_eleven_cycle_terminal_ternary_divisibility

end CollatzResearch
