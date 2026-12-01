import ElevenRisePaths
import TernaryFloorResidueArithmetic
import TernaryFloorShadow

namespace CollatzResearch

private theorem five_rise_denominator_lower_bound {d z : Nat}
    (divides : 65536 ∣ z) (low : 4 * 3 ^ d < z) (high : z ≤ 5 * 3 ^ d) : 10 ≤ d := by
  by_contra! small
  by_cases short : d ≤ 8
  · have size : (3 : Nat) ^ d ≤ 6561 :=
      Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) short
    have big := Nat.le_of_dvd (by omega : 0 < z) divides
    omega
  · have d_eq : d = 9 := by omega
    rw [d_eq] at low high
    change 78732 < z at low
    change z ≤ 98415 at high
    obtain ⟨v, eq⟩ := divides
    omega

private theorem four_rise_denominator_lower_bound {d z : Nat}
    (divides : 8192 ∣ z) (low : 5 * 3 ^ d < z) (high : z ≤ 6 * 3 ^ d) : 8 ≤ d := by
  by_contra! small
  by_cases short : d ≤ 6
  · have size : (3 : Nat) ^ d ≤ 729 :=
      Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) short
    have big := Nat.le_of_dvd (by omega : 0 < z) divides
    omega
  · have d_eq : d = 7 := by omega
    rw [d_eq] at low high
    change 10935 < z at low
    change z ≤ 13122 at high
    obtain ⟨v, eq⟩ := divides
    omega

/-- After five rises from the lowest third, the partner is a positive
floor with ten fewer ternary denominator places. -/
theorem five_rise_partner_is_earlier_ternary_floor {a d : Nat}
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (run : ElevenRiseRun (dyadicTernaryFloor a d) 5) :
    10 ≤ d ∧ 0 < dyadicTernaryFloor (a - 16) (d - 10) ∧
      elevenRisePartner ((elevenRise^[5]) (dyadicTernaryFloor a d)) =
        dyadicTernaryFloor (a - 16) (d - 10) := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  obtain ⟨u, u_pos, expanded, partner⟩ := eleven_rise_run_partner_formula (by decide) run
  change p + 5 = 65536 * u at expanded
  change elevenRisePartner ((elevenRise^[5]) p) = 59049 * u - 5 at partner
  have multiple : (2 : Nat) ^ 16 ∣ p + 5 := ⟨u, expanded⟩
  obtain ⟨clock, z, divides, low, high⟩ :=
    shifted_ternary_floor_remainder_multiple (a := a) (d := d) (c := 5) (k := 16)
      (by decide) (by decide) (by decide) multiple
  have enough := five_rise_denominator_lower_bound divides low high
  let digit := r / 3 ^ (d - 10)
  have bound : digit < 19683 := by
    have low : r < 3 ^ (d - 1) := phase
    rw [show d - 1 = 9 + (d - 10) by omega, Nat.pow_add] at low
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr low
  have raw : dyadicTernaryFloor a (d - 10) = 59049 * p + digit := by
    have split := dyadic_ternary_floor_split a (d - 10) 10
    rwa [show d - 10 + 10 = d by omega] at split
  have final_floor : dyadicTernaryFloor (a - 16) (d - 10) = 59049 * u - 5 := by
    rw [← dyadic_ternary_floor_prefix clock, raw]
    exact translated_affine_floor_of_distance expanded (by omega) (by omega)
      ((Nat.sub_le _ _).trans (by decide : 59049 * 5 ≤ 5 * 65536))
  have pos : 0 < 59049 * u - 5 := by omega
  exact ⟨enough, final_floor.symm ▸ pos, partner.trans final_floor.symm⟩

/-- A positive offset of at most one needs only four rises before the
partner is a floor with eight fewer denominator places. -/
theorem four_rise_partner_is_earlier_ternary_floor {q a d : Nat}
    (adjacent : q = dyadicTernaryFloor a d + 1) (run : ElevenRiseRun q 4) :
    8 ≤ d ∧ 0 < dyadicTernaryFloor (a - 13) (d - 8) ∧
      elevenRisePartner ((elevenRise^[4]) q) = dyadicTernaryFloor (a - 13) (d - 8) := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  obtain ⟨u, u_pos, expanded, partner⟩ := eleven_rise_run_partner_formula (by decide) run
  change q + 5 = 8192 * u at expanded
  change elevenRisePartner ((elevenRise^[4]) q) = 6561 * u - 5 at partner
  have form : p + 6 = 8192 * u := by rw [adjacent] at expanded; exact expanded
  have multiple : (2 : Nat) ^ 13 ∣ p + 6 := ⟨u, form⟩
  obtain ⟨clock, z, divides, low, high⟩ :=
    shifted_ternary_floor_remainder_multiple (a := a) (d := d) (c := 6) (k := 13)
      (by decide) (by decide) (by decide) multiple
  have enough := four_rise_denominator_lower_bound divides low high
  let digit := r / 3 ^ (d - 8)
  have bound : digit < 6561 := by
    have low : r < (3 : Nat) ^ d := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [show d = 8 + (d - 8) by omega, Nat.pow_add] at low
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr low
  have raw : dyadicTernaryFloor a (d - 8) = 6561 * p + digit := by
    have split := dyadic_ternary_floor_split a (d - 8) 8
    rwa [show d - 8 + 8 = d by omega] at split
  have final_floor : dyadicTernaryFloor (a - 13) (d - 8) = 6561 * u - 5 := by
    rw [← dyadic_ternary_floor_prefix clock, raw]
    exact translated_affine_floor_of_distance form (by omega) (by omega)
      ((Nat.sub_le _ _).trans (by decide : 6561 * 6 ≤ 5 * 8192))
  have pos : 0 < 6561 * u - 5 := by omega
  exact ⟨enough, final_floor.symm ▸ pos, partner.trans final_floor.symm⟩

private theorem eleven_rise_prefix_partner_matches_start_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p depth length : Nat} (short : depth ≤ length) (run : ElevenRiseRun p length)
    (exit : ElevenRisePartnersJoinAtExit ((elevenRise^[length]) p)) :
    label (elevenRisePartner ((elevenRise^[depth]) p)) = label p := by
  have first : ElevenRiseRun p depth := fun i h => run i (h.trans_le short)
  have head := eleven_rise_run_preserves_both_labels label halve odd_step first
  have full := eleven_rise_run_preserves_both_labels label halve odd_step run
  have join := eleven_rise_partner_joins_at_exit label halve odd_step exit
  exact head.2.trans (full.2.symm.trans (join.trans full.1))

/-- No least-denominator witness starts with five or more alternating
rises followed by a certified coalescing exit. -/
theorem ternary_floor_avoids_long_rise_with_joining_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d length : Nat} (long : 5 ≤ length)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (run : ElevenRiseRun (dyadicTernaryFloor a d) length) :
    ¬ElevenRisePartnersJoinAtExit ((elevenRise^[length]) (dyadicTernaryFloor a d)) := by
  intro exit
  have first : ElevenRiseRun (dyadicTernaryFloor a d) 5 := fun i h => run i (h.trans_le long)
  obtain ⟨enough, pos, floor_eq⟩ := five_rise_partner_is_earlier_ternary_floor phase first
  have same := eleven_rise_prefix_partner_matches_start_at_exit label halve odd_step long run exit
  rw [floor_eq, smaller (d - 10) (by omega) (a - 16) pos, bad] at same
  contradiction

/-- The same exclusion applies after any ordinary shortcut prefix with
a positive offset at most one, where four alternating rises suffice. -/
theorem ternary_floor_offset_avoids_long_rise_with_joining_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d t length : Nat} (tick : 0 < t) (clock : t ≤ a)
    (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (odd_count : oddSteps t (dyadicTernaryFloor a d) ≤ d)
    (offset : TernaryFloorOffsetAtMostOne a d t) (long : 4 ≤ length)
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (run : ElevenRiseRun ((shortcut^[t]) (dyadicTernaryFloor a d)) length) :
    ¬ElevenRisePartnersJoinAtExit ((elevenRise^[length]) ((shortcut^[t]) (dyadicTernaryFloor a d))) := by
  intro exit
  let p := dyadicTernaryFloor a d
  let q := (shortcut^[t]) p
  let e := d - oddSteps t p
  have adjacent : q = dyadicTernaryFloor (a - t) e + 1 :=
    (shortcut_iterate_is_one_above_ternary_floor tick clock odd phase odd_count offset).symm
  have first : ElevenRiseRun q 4 := fun i h => run i (h.trans_le long)
  obtain ⟨enough, pos, floor_eq⟩ := four_rise_partner_is_earlier_ternary_floor adjacent first
  have prior : e - 8 < d := by
    have e_le : e ≤ d := Nat.sub_le _ _
    omega
  have good := smaller (e - 8) prior (a - t - 13) pos
  have same := eleven_rise_prefix_partner_matches_start_at_exit label halve odd_step long run exit
  have q_bad : label q = false := (shortcut_iterate_label label halve odd_step t p).trans bad
  rw [floor_eq, good, q_bad] at same
  contradiction

#print axioms five_rise_partner_is_earlier_ternary_floor
#print axioms four_rise_partner_is_earlier_ternary_floor
#print axioms ternary_floor_avoids_long_rise_with_joining_exit
#print axioms ternary_floor_offset_avoids_long_rise_with_joining_exit

end CollatzResearch
