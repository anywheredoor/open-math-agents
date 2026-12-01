import ElevenRisePaths
import PureOddRunExits

namespace CollatzResearch

def pureOddThenHalf (k u : Nat) : Nat := ((3 : Nat) ^ (k + 3) * u - 1) / 2

def oddThenRisePartner (length n : Nat) : Nat :=
  8 ^ length * (n + 5) / 2 ^ (2 * length + 2) - 1

private theorem half_partner_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_pos : 0 < u)
    (half : label (p / 2) = true) : label ((3 : Nat) ^ (k + 2) * u - 1) = true := by
  have good := pure_odd_exit_ternary_partner_from_binary_prefix label halve odd_step
    (c := 1) (by omega) u_pos form (by simpa only [pow_one] using half)
  have ternary_pos : 0 < (3 : Nat) ^ (k + 3) * u := Nat.mul_pos (Nat.pow_pos (by decide)) u_pos
  have ternary : (3 : Nat) ^ (k + 3) * u = 3 * (3 ^ (k + 2) * u) := by
    rw [show k + 3 = k + 2 + 1 by omega, pow_succ', Nat.mul_assoc]
  rw [show ((3 : Nat) ^ (k + 3) * u - 1) + 1 = 3 ^ (k + 3) * u by omega,
    ternary, pow_one, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at good
  exact good

private theorem partner_shift {k u : Nat} (u_odd : u % 2 = 1) :
    pureOddThenHalf k u + 5 = 9 * (((3 : Nat) ^ (k + 1) * u - 1) / 2 + 1) := by
  have ternary : (3 : Nat) ^ (k + 3) * u = 9 * (3 ^ (k + 1) * u) := by
    rw [show k + 3 = k + 1 + 2 by omega, pow_add, show (3 : Nat) ^ 2 = 9 by decide]
    ac_rfl
  have w_odd : ((3 : Nat) ^ (k + 1) * u) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr u_odd))
  rw [pureOddThenHalf, ternary]
  omega

/-- The convergent half determines a comparison through a pure odd run
and then through any positive number of rising `11 mod 16` blocks. -/
theorem pure_odd_then_rise_comparison_true (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u length : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (half : label (p / 2) = true) (positive : 0 < length)
    (run : ElevenRiseRun (pureOddThenHalf k u) length) :
    label (oddThenRisePartner length ((elevenRise^[length]) (pureOddThenHalf k u))) = true := by
  let r := ((3 : Nat) ^ (k + 1) * u - 1) / 2
  have link : pureOddThenHalf k u + 5 = 9 * (r + 1) := partner_shift u_odd
  have full := eleven_rise_run_divides_by_power_of_two positive run
  rw [link] at full
  have r_divides : (2 : Nat) ^ (3 * length + 1) ∣ r + 1 :=
    ((show Nat.Coprime 2 9 by decide).pow_left _).dvd_of_dvd_mul_left full
  have r_even_shift := (pow_dvd_pow 2 (by omega : 1 ≤ 3 * length + 1)).trans r_divides
  rw [pow_one, Nat.dvd_iff_mod_eq_zero] at r_even_shift
  have r_odd : r % 2 = 1 := by omega
  have w_odd : ((3 : Nat) ^ (k + 1) * u) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr u_odd))
  have binary : (3 : Nat) ^ (k + 2) * u - 1 = 2 * (2 * (3 * (r / 2) + 2)) := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ', Nat.mul_assoc]
    dsimp only [r] at r_odd ⊢
    omega
  have r_good := half_partner_label label halve odd_step form (by omega) half
  rw [binary, halve, halve, ← odd_step, show 2 * (r / 2) + 1 = r by omega] at r_good
  obtain ⟨v, v_form⟩ := (pow_dvd_pow 2 (by omega : 2 * length + 2 ≤ 3 * length + 1)).trans r_divides
  have v_pos : 0 < v := by
    by_contra! zero
    rw [show v = 0 by omega, Nat.mul_zero] at v_form
    omega
  have r_form : r = 2 ^ (2 * length + 2) * v - 1 := by omega
  have moved := (shortcut_iterate_label label halve odd_step (2 * length + 2) r).trans r_good
  rw [r_form, all_odd_stretch v_pos] at moved
  have scaled : 8 ^ length * ((elevenRise^[length]) (pureOddThenHalf k u) + 5) =
      9 ^ length * (pureOddThenHalf k u + 5) := repeated_eleven_mod_sixteen_transfer_scale run
  rw [link, v_form] at scaled
  have power_three : (3 : Nat) ^ (2 * length + 2) = 9 ^ length * 9 := by
    rw [pow_add, pow_mul]
    rfl
  have rebase : 8 ^ length * ((elevenRise^[length]) (pureOddThenHalf k u) + 5) =
      2 ^ (2 * length + 2) * (3 ^ (2 * length + 2) * v) := by
    rw [scaled, power_three]
    ac_rfl
  rw [oddThenRisePartner, rebase, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  exact moved

theorem pure_odd_then_rise_exit_false (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u length : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (bad : label p = false) (run : ElevenRiseRun (pureOddThenHalf k u) length) :
    label ((elevenRise^[length]) (pureOddThenHalf k u)) = false := by
  have orbit : (shortcut^[k + 3]) p = (3 : Nat) ^ (k + 3) * u - 1 := by
    rw [form]
    exact all_odd_stretch (by omega)
  have moved := (shortcut_iterate_label label halve odd_step (k + 3) p).trans bad
  rw [orbit] at moved
  have odd : ((3 : Nat) ^ (k + 3) * u) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr u_odd))
  have eq : 2 * pureOddThenHalf k u = (3 : Nat) ^ (k + 3) * u - 1 := by
    rw [pureOddThenHalf]
    omega
  have at_half : label (pureOddThenHalf k u) = false :=
    ((congrArg label eq).symm.trans (halve _)).symm.trans moved
  exact (eleven_rise_run_preserves_both_labels label halve odd_step run).1.trans at_half

theorem odd_then_rise_partner_one (n : Nat) : oddThenRisePartner 1 n = (n + 3) / 2 := by
  change 8 * (n + 5) / (8 * 2) - 1 = (n + 3) / 2
  rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
  omega

theorem odd_then_rise_partner_two (n : Nat) : oddThenRisePartner 2 n = n + 4 := by
  change 64 * (n + 5) / 64 - 1 = n + 4
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  omega

theorem odd_then_rise_partner_from_two (j n : Nat) :
    oddThenRisePartner (j + 2) n = 2 ^ j * (n + 5) - 1 := by
  have scale : (8 : Nat) ^ (j + 2) = 2 ^ (2 * (j + 2) + 2) * 2 ^ j := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [oddThenRisePartner, scale, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

#print axioms pure_odd_then_rise_comparison_true
#print axioms pure_odd_then_rise_exit_false

end CollatzResearch
