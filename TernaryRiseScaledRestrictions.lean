import ElevenRiseScaledExits
import TernaryRiseScaledFloor
import TernaryFloorShadow

namespace CollatzResearch

private theorem scaled_rise_exit_inconsistent_with_earlier_floor (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n d c depth length : Nat} (prefix_le : depth ≤ length)
    (run : ElevenRiseRun n length) (bad : label n = false)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5)
    (joins : label (elevenRiseScaledPartner c ((elevenRise^[length]) n)) =
      label ((elevenRise^[length]) n))
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (comparison : 2 ^ c ∣ ((elevenRise^[depth]) n) + 5 →
      ∃ b e, e < d ∧ 0 < dyadicTernaryFloor b e ∧
        elevenRiseScaledPartner c ((elevenRise^[depth]) n) = dyadicTernaryFloor b e) : False := by
  have carried := eleven_rise_scaled_partner_at_prefix label halve odd_step prefix_le run integral
  obtain ⟨b, e, below, pos, eq⟩ := comparison carried.2
  have native := (eleven_rise_run_preserves_both_labels label halve odd_step run).1.trans bad
  have same := carried.1.symm.trans (joins.trans native)
  rw [eq, smaller e below b pos] at same
  contradiction

private theorem lowest_third_rise_exit_inconsistent (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d c depth length : Nat} (prefix_le : depth ≤ length) (pos_depth : 0 < depth)
    (bit_bound : 5 < 2 ^ (3 * depth + c - 1))
    (lower : 9 ^ depth < 2 ^ (3 * depth + c)) (upper : 6 * 2 ^ (3 * depth + c) ≤ 7 * 9 ^ depth)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (run : ElevenRiseRun (dyadicTernaryFloor a d) length) (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (exit : let m := (elevenRise^[length]) (dyadicTernaryFloor a d)
      2 ^ c ∣ m + 5 ∧ label (elevenRiseScaledPartner c m) = label m) : False := by
  apply scaled_rise_exit_inconsistent_with_earlier_floor label halve odd_step
    prefix_le run bad exit.1 exit.2 smaller
  intro available
  have head : ElevenRiseRun (dyadicTernaryFloor a d) depth := fun i h => run i (h.trans_le prefix_le)
  obtain ⟨enough, pos, eq⟩ := lowest_third_scaled_rise_partner_is_earlier_floor
    pos_depth bit_bound lower upper phase head available
  exact ⟨_, _, by omega, pos, eq⟩

private theorem adjacent_rise_exit_inconsistent (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d t c depth length : Nat}
    (tick : 0 < t) (clock : t ≤ a) (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (odd_count : oddSteps t (dyadicTernaryFloor a d) ≤ d) (offset : TernaryFloorOffsetAtMostOne a d t)
    (prefix_le : depth ≤ length) (pos_depth : 0 < depth)
    (bit_bound : 6 < 2 ^ (3 * depth + c - 1))
    (lower : 6 * 9 ^ depth ≤ 5 * 2 ^ (3 * depth + c)) (upper : 4 * 2 ^ (3 * depth + c) ≤ 5 * 9 ^ depth)
    (run : ElevenRiseRun ((shortcut^[t]) (dyadicTernaryFloor a d)) length)
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (exit : let m := (elevenRise^[length]) ((shortcut^[t]) (dyadicTernaryFloor a d))
      2 ^ c ∣ m + 5 ∧ label (elevenRiseScaledPartner c m) = label m) : False := by
  let p := dyadicTernaryFloor a d
  let q := (shortcut^[t]) p
  let E := d - oddSteps t p
  have adjacent : q = dyadicTernaryFloor (a - t) E + 1 :=
    (shortcut_iterate_is_one_above_ternary_floor tick clock odd phase odd_count offset).symm
  have q_bad : label q = false := (shortcut_iterate_label label halve odd_step t p).trans bad
  apply scaled_rise_exit_inconsistent_with_earlier_floor label halve odd_step
    prefix_le run q_bad exit.1 exit.2 smaller
  intro available
  have head : ElevenRiseRun q depth := fun i h => run i (h.trans_le prefix_le)
  obtain ⟨enough, pos, eq⟩ := adjacent_scaled_rise_partner_is_earlier_floor
    pos_depth adjacent bit_bound lower upper head available
  have E_le : E ≤ d := Nat.sub_le _ _
  exact ⟨_, _, by omega, pos, eq⟩

def InitialScaledRiseJoiningExit (length endpt : Nat) : Prop :=
  (11 ≤ length ∧ ElevenRiseQuarterPartnerJoiningExit endpt) ∨
    (17 ≤ length ∧ endpt % 1024 = 643)

def AdjacentScaledRiseJoiningExit (length endpt : Nat) : Prop :=
  (10 ≤ length ∧ ElevenRiseQuarterPartnerJoiningExit endpt) ∨
    (16 ≤ length ∧ endpt % 1024 = 643)

theorem ternary_floor_avoids_scaled_rise_exits (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d length : Nat} (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (run : ElevenRiseRun (dyadicTernaryFloor a d) length) (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    ¬InitialScaledRiseJoiningExit length ((elevenRise^[length]) (dyadicTernaryFloor a d)) := by
  rintro (⟨enough, quarter⟩ | ⟨enough, eighth⟩)
  · exact lowest_third_rise_exit_inconsistent label halve odd_step (c := 2) (depth := 11)
      enough (by decide) (by norm_num) (by norm_num) (by norm_num) phase run bad smaller
      (eleven_rise_quarter_partner_joins_at_exit label halve odd_step quarter)
  · exact lowest_third_rise_exit_inconsistent label halve odd_step (c := 3) (depth := 17)
      enough (by decide) (by norm_num) (by norm_num) (by norm_num) phase run bad smaller
      (eleven_rise_eighth_partner_joins_at_exit label halve odd_step eighth)

theorem ternary_floor_adjacent_avoids_scaled_rise_exits (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d t length : Nat}
    (tick : 0 < t) (clock : t ≤ a) (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (odd_count : oddSteps t (dyadicTernaryFloor a d) ≤ d) (offset : TernaryFloorOffsetAtMostOne a d t)
    (run : ElevenRiseRun ((shortcut^[t]) (dyadicTernaryFloor a d)) length)
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    ¬AdjacentScaledRiseJoiningExit length ((elevenRise^[length]) ((shortcut^[t]) (dyadicTernaryFloor a d))) := by
  rintro (⟨enough, quarter⟩ | ⟨enough, eighth⟩)
  · exact adjacent_rise_exit_inconsistent label halve odd_step (c := 2) (depth := 10)
      tick clock odd phase odd_count offset enough (by decide) (by norm_num) (by norm_num) (by norm_num)
      run bad smaller (eleven_rise_quarter_partner_joins_at_exit label halve odd_step quarter)
  · exact adjacent_rise_exit_inconsistent label halve odd_step (c := 3) (depth := 16)
      tick clock odd phase odd_count offset enough (by decide) (by norm_num) (by norm_num) (by norm_num)
      run bad smaller (eleven_rise_eighth_partner_joins_at_exit label halve odd_step eighth)

#print axioms ternary_floor_avoids_scaled_rise_exits
#print axioms ternary_floor_adjacent_avoids_scaled_rise_exits

end CollatzResearch
