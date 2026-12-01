import ElevenRiseScaledPartner

namespace CollatzResearch

private theorem scaled_partner_exit_from_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n stride r c : Nat} {main other : List OrbitMove} {finish : AffineBranch}
    (residue : n % stride = r) (div_stride : 2 ^ c ∣ stride) (div_const : 2 ^ c ∣ r + 5)
    (large : 5 ≤ (r + 5) / 2 ^ c)
    (first : checkedPath (stride, r) main = some finish)
    (second : checkedPath (stride / 2 ^ c, (r + 5) / 2 ^ c - 5) other = some finish) :
    2 ^ c ∣ n + 5 ∧ label (elevenRiseScaledPartner c n) = label n := by
  let u := n / stride
  have form : stride * u + r = n := by dsimp only [u]; rw [← residue, Nat.add_comm, Nat.mod_add_div]
  have divided : n + 5 = 2 ^ c * (stride / 2 ^ c * u + (r + 5) / 2 ^ c) := by
    rw [Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_div_cancel_left' div_stride, Nat.mul_div_cancel_left' div_const, ← Nat.add_assoc, form]
  have partner : elevenRiseScaledPartner c n = stride / 2 ^ c * u + ((r + 5) / 2 ^ c - 5) := by
    rw [elevenRiseScaledPartner, divided, Nat.mul_div_cancel_left _ (Nat.two_pow_pos c), Nat.add_sub_assoc large]
  have path := checkedPath_sound label halve odd_step first u
  have companion := checkedPath_sound label halve odd_step second u
  change label (stride * u + r) = label (affineValue finish u) at path
  change label (stride / 2 ^ c * u + ((r + 5) / 2 ^ c - 5)) = label (affineValue finish u) at companion
  rw [form] at path
  rw [← partner] at companion
  exact ⟨⟨_, divided⟩, companion.trans path.symm⟩

def ElevenRiseQuarterPartnerJoiningExit (n : Nat) : Prop :=
  n % 256 = 227 ∨ n % 512 = 35 ∨ n % 512 = 151

theorem eleven_rise_quarter_partner_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (exit : ElevenRiseQuarterPartnerJoiningExit n) :
    2 ^ 2 ∣ n + 5 ∧ label (elevenRiseScaledPartner 2 n) = label n := by
  rcases exit with a | b | c
  · apply scaled_partner_exit_from_paths label halve odd_step (c := 2)
      (main := [.odd, .odd, .half, .half, .half, .half, .half, .half])
      (other := [.odd, .half, .half, .half, .half, .odd])
      (finish := (9, 8)) a <;> decide
  · apply scaled_partner_exit_from_paths label halve odd_step (c := 2)
      (main := [.odd, .odd, .half, .half, .half, .half, .odd, .half, .half])
      (other := [.odd, .half, .half, .half, .odd, .half, .odd])
      (finish := (27, 2)) b <;> decide
  · apply scaled_partner_exit_from_paths label halve odd_step (c := 2)
      (main := [.odd, .odd, .odd, .half, .half, .half, .half, .half, .half])
      (other := [.half, .odd, .half, .odd, .half, .half, .odd])
      (finish := (27, 8)) c <;> decide

theorem eleven_rise_eighth_partner_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (exit : n % 1024 = 643) :
    2 ^ 3 ∣ n + 5 ∧ label (elevenRiseScaledPartner 3 n) = label n := by
  apply scaled_partner_exit_from_paths label halve odd_step (c := 3)
    (main := [.odd, .odd, .half, .half, .half, .odd, .half, .half, .half, .half])
    (other := [.half, .half, .odd, .odd, .half, .half, .odd])
    (finish := (27, 17)) exit <;> decide

#print axioms eleven_rise_quarter_partner_joins_at_exit
#print axioms eleven_rise_eighth_partner_joins_at_exit

end CollatzResearch
