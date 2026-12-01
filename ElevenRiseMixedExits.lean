import ElevenRiseMixedPartner
import AffineShiftedTernaryPartner

namespace CollatzResearch

def EarlierRisePartnerJoiningExit (length n : Nat) : Prop :=
  (19 ≤ length ∧ (n % 512 = 113 ∨ n % 512 = 321)) ∨
    (38 ≤ length ∧ n % 512 = 453) ∨ (25 ≤ length ∧ n % 1024 = 985)

private theorem mixed_partner_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p length : Nat} (run : ElevenRiseRun p length)
    (exit : EarlierRisePartnerJoiningExit length ((elevenRise^[length]) p)) :
    ∃ c j, 0 < c ∧ j + 6 * c ≤ length ∧
      let n := (elevenRise^[length]) p
      2 ^ c ∣ 8 ^ j * (n + 5) ∧ label (elevenRiseMixedPartner c j n) = label n := by
  let n := (elevenRise^[length]) p
  change EarlierRisePartnerJoiningExit length n at exit
  change ∃ c j, 0 < c ∧ j + 6 * c ≤ length ∧
    2 ^ c ∣ 8 ^ j * (n + 5) ∧ label (elevenRiseMixedPartner c j n) = label n
  have nine (long : 1 ≤ length) : 9 ∣ n + 5 :=
    (show 9 ∣ (9 : Nat) ^ length from Nat.pow_dvd_pow 9 long).trans (eleven_rise_run_ternary_divisor run)
  have eighty_one (long : 2 ≤ length) : 81 ∣ n + 5 :=
    (show 81 ∣ (9 : Nat) ^ length from Nat.pow_dvd_pow 9 long).trans (eleven_rise_run_ternary_divisor run)
  rcases exit with ⟨long, first | second⟩ | ⟨long, third⟩ | ⟨long, fourth⟩
  · refine ⟨3, 1, by decide, by omega, ⟨n + 5, rfl⟩, ?_⟩
    rw [show elevenRiseMixedPartner 3 1 n = (n + 5) / (9 * 1) - 5 from
      eleven_rise_mixed_partner_as_division 1 0 n]
    apply shifted_ternary_partner_joins_on_residue label halve odd_step (center := 5)
      (b := 0) (D := 9) (inv := 57) (root := 70) (finish := (81, 11))
      (main := [.odd, .half, .odd, .half, .half, .half, .half, .half, .half])
      (other := [.odd, .half, .odd, .half, .odd, .half, .half, .half, .odd])
      (by decide) first (nine (by omega)) <;> decide
  · refine ⟨3, 1, by decide, by omega, ⟨n + 5, rfl⟩, ?_⟩
    rw [show elevenRiseMixedPartner 3 1 n = (n + 5) / (9 * 1) - 5 from
      eleven_rise_mixed_partner_as_division 1 0 n]
    apply shifted_ternary_partner_joins_on_residue label halve odd_step (center := 5)
      (b := 0) (D := 9) (inv := 57) (root := 150) (finish := (243, 71))
      (main := [.odd, .half, .odd, .half, .odd, .half, .half, .half, .half])
      (other := [.odd, .half, .odd, .half, .half, .odd, .half, .odd, .odd])
      (by decide) second (nine (by omega)) <;> decide
  · refine ⟨6, 2, by decide, by omega, ⟨n + 5, rfl⟩, ?_⟩
    rw [show elevenRiseMixedPartner 6 2 n = (n + 5) / (81 * 1) - 5 from
      eleven_rise_mixed_partner_as_division 2 0 n]
    apply shifted_ternary_partner_joins_on_residue label halve odd_step (center := 5)
      (b := 0) (D := 81) (inv := 177) (root := 170) (finish := (729, 242))
      (main := [.odd, .half, .half, .half, .odd, .half, .half, .half, .half])
      (other := [.odd, .half, .half, .half, .odd, .odd, .odd, .odd, .odd])
      (by decide) third (eighty_one (by omega)) <;> decide
  · have even : (n + 5) % 2 = 0 := by omega
    refine ⟨4, 1, by decide, by omega, ⟨(n + 5) / 2, by omega⟩, ?_⟩
    rw [show elevenRiseMixedPartner 4 1 n = (n + 5) / (9 * 2) - 5 from
      eleven_rise_mixed_partner_as_division 1 1 n]
    apply shifted_ternary_partner_joins_on_residue label halve odd_step (center := 5)
      (b := 1) (D := 9) (inv := 569) (root := 110) (finish := (243, 26))
      (main := [.odd, .half, .odd, .odd, .half, .half, .half, .half, .half, .half])
      (other := [.half, .odd, .half, .odd, .odd, .half, .half, .odd, .odd])
      (by decide) fourth (nine (by omega)) <;> decide

theorem ternary_floor_shift_avoids_earlier_rise_partner_exits (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d p length shift : Nat} (shift_le : shift ≤ 1) (shape : p = dyadicTernaryFloor a d + shift)
    (run : ElevenRiseRun p length) (bad : label p = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    ¬EarlierRisePartnerJoiningExit length ((elevenRise^[length]) p) := by
  intro exit
  obtain ⟨c, j, scale_pos, long, integral, joins⟩ :=
    mixed_partner_joins_at_exit label halve odd_step run exit
  have good := integrally_mixed_partner_true_after_long_rise label halve odd_step
    scale_pos long shift_le shape run integral smaller
  have false_exit := (eleven_rise_run_preserves_both_labels label halve odd_step run).1.trans bad
  exact Bool.noConfusion (good.symm.trans (joins.trans false_exit))

#print axioms ternary_floor_shift_avoids_earlier_rise_partner_exits

end CollatzResearch
