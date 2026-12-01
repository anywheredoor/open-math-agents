import TernaryRiseAdaptiveFloor

namespace CollatzResearch

def elevenRiseMixedPartner (c j n : Nat) : Nat :=
  (8 ^ j * (n + 5)) / (9 ^ j * 2 ^ c) - 5

theorem eleven_rise_mixed_partner_as_division (j b n : Nat) :
    elevenRiseMixedPartner (3 * j + b) j n = (n + 5) / (9 ^ j * 2 ^ b) - 5 := by
  have binary : (2 : Nat) ^ (3 * j + b) = 8 ^ j * 2 ^ b := by
    rw [pow_add, pow_mul]
    rfl
  rw [elevenRiseMixedPartner, binary, show 9 ^ j * (8 ^ j * 2 ^ b) = 8 ^ j * (9 ^ j * 2 ^ b) by ac_rfl,
    Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < (8 : Nat)))]

theorem eleven_rise_run_ternary_divisor {n length : Nat} (run : ElevenRiseRun n length) :
    9 ^ length ∣ ((elevenRise^[length]) n) + 5 := by
  have scaled := repeated_eleven_mod_sixteen_transfer_scale run
  have product : 9 ^ length ∣ 8 ^ length * (((elevenRise^[length]) n) + 5) := ⟨n + 5, scaled⟩
  have coprime : Nat.Coprime (9 ^ length) (8 ^ length) :=
    ((show Nat.Coprime 9 8 by decide).pow_left length).pow_right length
  exact coprime.dvd_of_dvd_mul_left product

private theorem mixed_rise_partner_eq_earlier_binary_partner {n length j c : Nat}
    (within : j ≤ length) (run : ElevenRiseRun n length)
    (integral : 2 ^ c ∣ 8 ^ j * (((elevenRise^[length]) n) + 5)) :
    2 ^ c ∣ ((elevenRise^[length - j]) n) + 5 ∧
      elevenRiseMixedPartner c j ((elevenRise^[length]) n) =
        elevenRiseScaledPartner c ((elevenRise^[length - j]) n) := by
  let earlier := (elevenRise^[length - j]) n
  have end_eq : ((elevenRise^[j]) earlier) = ((elevenRise^[length]) n) := by
    dsimp only [earlier]
    rw [← Function.iterate_add_apply, Nat.add_comm j, Nat.sub_add_cancel within]
  have rest : ElevenRiseRun earlier j := by
    intro i before
    dsimp only [earlier]
    rw [← Function.iterate_add_apply]
    exact run (i + (length - j)) (by omega)
  have scale : 8 ^ j * (((elevenRise^[length]) n) + 5) = 9 ^ j * (earlier + 5) := by
    rw [← end_eq]
    exact repeated_eleven_mod_sixteen_transfer_scale rest
  have coprime : Nat.Coprime (2 ^ c) (9 ^ j) :=
    ((show Nat.Coprime 2 9 by decide).pow_left c).pow_right j
  rw [scale] at integral
  refine ⟨coprime.dvd_of_dvd_mul_left integral, ?_⟩
  change 8 ^ j * (((elevenRise^[length]) n) + 5) / (9 ^ j * 2 ^ c) - 5 =
    (earlier + 5) / 2 ^ c - 5
  rw [scale, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < (9 : Nat)))]

/-- An integral binary partner at an earlier point of a long rise run
can be read at the exit using both powers of two and powers of nine. -/
theorem integrally_mixed_partner_true_after_long_rise (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d n length j c shift : Nat} (c_pos : 0 < c) (long : j + 6 * c ≤ length)
    (shift_le : shift ≤ 1) (shape : n = dyadicTernaryFloor a d + shift)
    (run : ElevenRiseRun n length) (integral : 2 ^ c ∣ 8 ^ j * (((elevenRise^[length]) n) + 5))
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    label (elevenRiseMixedPartner c j ((elevenRise^[length]) n)) = true := by
  obtain ⟨can_scale, identity⟩ := mixed_rise_partner_eq_earlier_binary_partner (by omega) run integral
  have earlier : ElevenRiseRun n (length - j) := fun i before => run i (by omega)
  rw [identity]
  exact integrally_scaled_partner_true_after_long_rise label halve odd_step
    c_pos (by omega) shift_le shape earlier can_scale smaller

#print axioms integrally_mixed_partner_true_after_long_rise

end CollatzResearch
