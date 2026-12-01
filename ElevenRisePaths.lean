import AffineOrbitPaths
import ReverseFrontierTransfer

namespace CollatzResearch

def elevenRise (n : Nat) : Nat := (9 * n + 5) / 8

def elevenRisePartner (n : Nat) : Nat := (n - 5) / 2

def ElevenRiseRun (n length : Nat) : Prop :=
  ∀ i < length, ((elevenRise^[i]) n) % 16 = 11

private theorem eleven_rise_step_preserves_both_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (residue : n % 16 = 11) :
    label (elevenRise n) = label n ∧
      label (elevenRisePartner (elevenRise n)) = label (elevenRisePartner n) := by
  let u := n / 16
  have form : n = 16 * u + 11 := by dsimp only [u]; omega
  have rise : elevenRise n = 18 * u + 13 := by rw [elevenRise, form]; omega
  have partner : elevenRisePartner n = 8 * u + 3 := by rw [elevenRisePartner, form]; omega
  have next_partner : elevenRisePartner (elevenRise n) = 9 * u + 4 := by rw [elevenRisePartner, rise]; omega
  have native := checkedPath_sound label halve odd_step
    (word := [.odd, .odd, .half])
    (show checkedPath (16, 11) [.odd, .odd, .half] = some (18, 13) by decide) u
  have lower := checkedPath_sound label halve odd_step
    (word := [.odd, .odd, .half])
    (show checkedPath (8, 3) [.odd, .odd, .half] = some (9, 4) by decide) u
  constructor
  · rw [rise, form]
    exact native.symm
  · rw [next_partner, partner]
    exact lower.symm

/-- The two labels move through any number of alternating odd valuations
one and two. The partner is half of the start after subtracting five. -/
theorem eleven_rise_run_preserves_both_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n length : Nat} (run : ElevenRiseRun n length) :
    label ((elevenRise^[length]) n) = label n ∧
      label (elevenRisePartner ((elevenRise^[length]) n)) = label (elevenRisePartner n) := by
  induction length with
  | zero => exact ⟨rfl, rfl⟩
  | succ length ih =>
    have prev := ih (fun i h => run i (by omega))
    have next := eleven_rise_step_preserves_both_labels label halve odd_step (run length (by omega))
    rw [Function.iterate_succ_apply']
    exact ⟨next.1.trans prev.1, next.2.trans prev.2⟩

/-- If the next odd valuation is at least five, the terminal value and
its partner meet on the actual Collatz orbit. -/
theorem eleven_rise_partner_joins_at_five_halves (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (exit : n % 32 = 21) : label (elevenRisePartner n) = label n := by
  let u := n / 32
  have form : n = 32 * u + 21 := by dsimp only [u]; omega
  have partner : elevenRisePartner n = 16 * u + 8 := by rw [elevenRisePartner, form]; omega
  have native := checkedPath_sound label halve odd_step
    (word := [.odd, .half, .half, .half, .half])
    (show checkedPath (32, 21) [.odd, .half, .half, .half, .half] = some (3, 2) by decide) u
  have lower := checkedPath_sound label halve odd_step
    (word := [.half, .half, .half, .odd])
    (show checkedPath (16, 8) [.half, .half, .half, .odd] = some (3, 2) by decide) u
  rw [partner, form]
  exact lower.trans native.symm

def ElevenRisePartnersJoinAtExit (n : Nat) : Prop :=
  n % 32 = 21 ∨ n % 64 = 13 ∨ n % 128 = 93 ∨ n % 256 = 17 ∨ n % 256 = 61

/-- The first exit uses a large valuation. The other exits meet
after continuing the two ordinary paths past smaller valuations. -/
theorem eleven_rise_partner_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (exit : ElevenRisePartnersJoinAtExit n) : label (elevenRisePartner n) = label n := by
  rcases exit with large | thirteen | ninety_three | seventeen | sixty_one
  · exact eleven_rise_partner_joins_at_five_halves label halve odd_step large
  · let u := n / 64
    have form : n = 64 * u + 13 := by dsimp only [u]; omega
    have partner : elevenRisePartner n = 32 * u + 4 := by rw [elevenRisePartner, form]; omega
    have native := checkedPath_sound label halve odd_step
      (word := [.odd, .half, .half, .odd, .half, .half])
      (show checkedPath (64, 13) [.odd, .half, .half, .odd, .half, .half] = some (9, 2) by decide) u
    have lower := checkedPath_sound label halve odd_step
      (word := [.half, .half, .odd, .half, .odd])
      (show checkedPath (32, 4) [.half, .half, .odd, .half, .odd] = some (9, 2) by decide) u
    rw [partner, form]
    exact lower.trans native.symm
  · let u := n / 128
    have form : n = 128 * u + 93 := by dsimp only [u]; omega
    have partner : elevenRisePartner n = 64 * u + 44 := by rw [elevenRisePartner, form]; omega
    have native := checkedPath_sound label halve odd_step
      (word := [.odd, .half, .half, .odd, .odd, .half, .half])
      (show checkedPath (128, 93) [.odd, .half, .half, .odd, .odd, .half, .half] =
        some (27, 20) by decide) u
    have lower := checkedPath_sound label halve odd_step
      (word := [.half, .half, .odd, .odd, .half, .odd])
      (show checkedPath (64, 44) [.half, .half, .odd, .odd, .half, .odd] =
        some (27, 20) by decide) u
    rw [partner, form]
    exact lower.trans native.symm
  · let u := n / 256
    have form : n = 256 * u + 17 := by dsimp only [u]; omega
    have partner : elevenRisePartner n = 128 * u + 6 := by rw [elevenRisePartner, form]; omega
    have native := checkedPath_sound label halve odd_step
      (word := [.odd, .half, .odd, .half, .half, .odd, .half, .half])
      (show checkedPath (256, 17) [.odd, .half, .odd, .half, .half, .odd, .half, .half] =
        some (27, 2) by decide) u
    have lower := checkedPath_sound label halve odd_step
      (word := [.half, .odd, .odd, .half, .half, .half, .odd])
      (show checkedPath (128, 6) [.half, .odd, .odd, .half, .half, .half, .odd] =
        some (27, 2) by decide) u
    rw [partner, form]
    exact lower.trans native.symm
  · let u := n / 256
    have form : n = 256 * u + 61 := by dsimp only [u]; omega
    have partner : elevenRisePartner n = 128 * u + 28 := by rw [elevenRisePartner, form]; omega
    have native := checkedPath_sound label halve odd_step
      (word := [.odd, .half, .half, .odd, .odd, .odd, .half, .half])
      (show checkedPath (256, 61) [.odd, .half, .half, .odd, .odd, .odd, .half, .half] =
        some (81, 20) by decide) u
    have lower := checkedPath_sound label halve odd_step
      (word := [.half, .half, .odd, .odd, .odd, .half, .odd])
      (show checkedPath (128, 28) [.half, .half, .odd, .odd, .odd, .half, .odd] =
        some (81, 20) by decide) u
    rw [partner, form]
    exact lower.trans native.symm

theorem eleven_rise_run_divides_by_power_of_two {n length : Nat}
    (positive : 0 < length) (run : ElevenRiseRun n length) :
    (2 : Nat) ^ (3 * length + 1) ∣ n + 5 := by
  let m := (elevenRise^[length]) n
  have m_odd : m % 2 = 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have last := run i (Nat.lt_succ_self _)
    dsimp only [m]
    rw [Function.iterate_succ_apply', elevenRise]
    omega
  have multiple : 2 * ((m + 5) / 2) = m + 5 := by omega
  have scale : 8 ^ length * (m + 5) = 9 ^ length * (n + 5) :=
    repeated_eleven_mod_sixteen_transfer_scale run
  have binary : (2 : Nat) ^ (3 * length + 1) = 8 ^ length * 2 := by
    rw [pow_succ, pow_mul]
    rfl
  apply (((show Nat.Coprime 2 9 by decide).pow_left (3 * length + 1)).pow_right length).dvd_of_dvd_mul_left
  refine ⟨(m + 5) / 2, ?_⟩
  rw [← scale, binary, Nat.mul_assoc, multiple]

theorem exists_first_eleven_rise_exit (n : Nat) :
    ∃ length, ElevenRiseRun n length ∧ ((elevenRise^[length]) n) % 16 ≠ 11 := by
  classical
  have some_exit : ∃ length, ((elevenRise^[length]) n) % 16 ≠ 11 := by
    by_contra! always
    have run : ElevenRiseRun n (n + 5) := fun i _ => always i
    have divisor := eleven_rise_run_divides_by_power_of_two (by omega : 0 < n + 5) run
    have below := Nat.le_of_dvd (by omega : 0 < n + 5) divisor
    have above : n + 5 < 2 ^ (3 * (n + 5) + 1) :=
      (show n + 5 ≤ 3 * (n + 5) + 1 by omega).trans_lt Nat.lt_two_pow_self
    omega
  refine ⟨Nat.find some_exit, ?_, Nat.find_spec some_exit⟩
  intro i earlier
  exact Classical.not_not.mp (Nat.find_min some_exit earlier)

/-- Rebase the partner on the exact binary progression of the run. -/
theorem eleven_rise_run_partner_formula {n length : Nat}
    (positive : 0 < length) (run : ElevenRiseRun n length) :
    ∃ u, 0 < u ∧ n + 5 = 2 ^ (3 * length + 1) * u ∧
      elevenRisePartner ((elevenRise^[length]) n) = 9 ^ length * u - 5 := by
  let m := (elevenRise^[length]) n
  obtain ⟨u, form⟩ := eleven_rise_run_divides_by_power_of_two positive run
  have u_pos : 0 < u := by
    by_contra! zero
    rw [show u = 0 by omega, Nat.mul_zero] at form
    omega
  have scale : 8 ^ length * (m + 5) = 9 ^ length * (n + 5) :=
    repeated_eleven_mod_sixteen_transfer_scale run
  have binary : (2 : Nat) ^ (3 * length + 1) = 8 ^ length * 2 := by
    rw [pow_succ, pow_mul]
    rfl
  have moved : 8 ^ length * (m + 5) = 8 ^ length * (2 * (9 ^ length * u)) := by
    rw [scale, form, binary]
    ac_rfl
  have terminal := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < (8 : Nat))) moved
  refine ⟨u, u_pos, form, ?_⟩
  change (m - 5) / 2 = 9 ^ length * u - 5
  omega

#print axioms eleven_rise_run_preserves_both_labels
#print axioms eleven_rise_partner_joins_at_exit

end CollatzResearch
