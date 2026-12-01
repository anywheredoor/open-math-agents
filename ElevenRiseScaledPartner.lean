import ElevenRisePaths

namespace CollatzResearch

def elevenRiseScaledPartner (c n : Nat) : Nat := (n + 5) / 2 ^ c - 5

private theorem rise_binary_scaling (length c : Nat) :
    (2 : Nat) ^ (3 * length + c) = 8 ^ length * 2 ^ c := by
  rw [pow_add, pow_mul]
  rfl

/-- Every translated binary scaling of the terminal value that is
integral can be transported back through the same rise run. -/
theorem eleven_rise_scaled_partner_formula {n length c : Nat} (run : ElevenRiseRun n length)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5) :
    ∃ u, 0 < u ∧ n + 5 = 2 ^ (3 * length + c) * u ∧
      elevenRiseScaledPartner c ((elevenRise^[length]) n) = 9 ^ length * u - 5 := by
  let m := (elevenRise^[length]) n
  have scale : 8 ^ length * (m + 5) = 9 ^ length * (n + 5) :=
    repeated_eleven_mod_sixteen_transfer_scale run
  have multiple : 2 ^ (3 * length + c) ∣ 9 ^ length * (n + 5) := by
    obtain ⟨v, eq⟩ := integral
    change m + 5 = 2 ^ c * v at eq
    refine ⟨v, ?_⟩
    rw [← scale, eq, rise_binary_scaling, Nat.mul_assoc]
  have coprime : Nat.Coprime (2 ^ (3 * length + c)) (9 ^ length) :=
    ((show Nat.Coprime 2 9 by decide).pow_left (3 * length + c)).pow_right length
  obtain ⟨u, form⟩ := coprime.dvd_of_dvd_mul_left multiple
  have positive : 0 < u := by
    by_contra! zero
    rw [show u = 0 by omega, Nat.mul_zero] at form
    omega
  have moved : 8 ^ length * (m + 5) = 8 ^ length * (2 ^ c * (9 ^ length * u)) := by
    rw [scale, form, rise_binary_scaling]
    ac_rfl
  have final : m + 5 = 2 ^ c * (9 ^ length * u) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < (8 : Nat))) moved
  refine ⟨u, positive, form, ?_⟩
  change (m + 5) / 2 ^ c - 5 = _
  rw [final, Nat.mul_div_cancel_left _ (Nat.two_pow_pos c)]

private theorem eleven_rise_scaled_partner_step (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n c : Nat} (residue : n % 16 = 11) (integral : 2 ^ c ∣ elevenRise n + 5) :
    label (elevenRiseScaledPartner c (elevenRise n)) = label (elevenRiseScaledPartner c n) ∧
      2 ^ c ∣ n + 5 := by
  have run : ElevenRiseRun n 1 := by
    intro i below
    rw [show i = 0 by omega, Function.iterate_zero_apply]
    exact residue
  have end_integral : 2 ^ c ∣ ((elevenRise^[1]) n) + 5 := by simpa using integral
  obtain ⟨u, pos, form, finish⟩ := eleven_rise_scaled_partner_formula run end_integral
  have start : n + 5 = 2 ^ c * (8 * u) := by
    rw [form, rise_binary_scaling]
    change 8 * 2 ^ c * u = 2 ^ c * (8 * u)
    ac_rfl
  have first : elevenRiseScaledPartner c n = 8 * (u - 1) + 3 := by
    rw [elevenRiseScaledPartner, start, Nat.mul_div_cancel_left _ (Nat.two_pow_pos c)]
    omega
  have last : elevenRiseScaledPartner c (elevenRise n) = 9 * (u - 1) + 4 := by
    have endpoint : elevenRiseScaledPartner c (elevenRise n) = 9 * u - 5 := by
      simpa only [Function.iterate_one, pow_one] using finish
    omega
  have path := checkedPath_sound label halve odd_step (word := [.odd, .odd, .half])
    (show checkedPath (8, 3) [.odd, .odd, .half] = some (9, 4) by decide) (u - 1)
  refine ⟨?_, ⟨8 * u, start⟩⟩
  rw [first, last]
  exact path.symm

theorem eleven_rise_scaled_partner_preserves_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n c length : Nat} (run : ElevenRiseRun n length)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5) :
    label (elevenRiseScaledPartner c ((elevenRise^[length]) n)) =
      label (elevenRiseScaledPartner c n) ∧ 2 ^ c ∣ n + 5 := by
  induction length with
  | zero => exact ⟨rfl, integral⟩
  | succ length ih =>
    rw [Function.iterate_succ_apply'] at integral ⊢
    have next := eleven_rise_scaled_partner_step label halve odd_step
      (run length (by omega)) integral
    have prev := ih (fun i h => run i (by omega)) next.2
    exact ⟨next.1.trans prev.1, prev.2⟩

theorem eleven_rise_scaled_partner_at_prefix (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n c depth length : Nat} (short : depth ≤ length) (run : ElevenRiseRun n length)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5) :
    label (elevenRiseScaledPartner c ((elevenRise^[length]) n)) =
      label (elevenRiseScaledPartner c ((elevenRise^[depth]) n)) ∧
        2 ^ c ∣ ((elevenRise^[depth]) n) + 5 := by
  let q := (elevenRise^[depth]) n
  have tail : ElevenRiseRun q (length - depth) := by
    intro i below
    dsimp only [q]
    rw [← Function.iterate_add_apply]
    exact run (i + depth) (by omega)
  have reached : ((elevenRise^[length - depth]) q) = ((elevenRise^[length]) n) := by
    dsimp only [q]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel short]
  have available : 2 ^ c ∣ ((elevenRise^[length - depth]) q) + 5 := by rwa [reached]
  have transport := eleven_rise_scaled_partner_preserves_label label halve odd_step tail available
  rwa [reached] at transport

#print axioms eleven_rise_scaled_partner_at_prefix

end CollatzResearch
