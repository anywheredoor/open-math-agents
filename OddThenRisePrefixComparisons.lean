import OddThenRisePartners

namespace CollatzResearch

def oddThenRisePrefixComparison (depth length n : Nat) : Nat :=
  (2 ^ (3 * length + 1) * (n + 5) - 3 ^ (2 * length + 2)) / 3 ^ (2 * length + depth) - 1

theorem pure_odd_then_rise_affine_form {k u length : Nat} (u_odd : u % 2 = 1)
    (run : ElevenRiseRun (pureOddThenHalf k u) length) :
    2 ^ (3 * length + 1) * ((elevenRise^[length]) (pureOddThenHalf k u) + 5) =
      3 ^ (2 * length + 2) + 3 ^ (2 * length + k + 3) * u := by
  have odd : ((3 : Nat) ^ (k + 3) * u) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr u_odd))
  have half_scale : 2 * (pureOddThenHalf k u + 5) = (3 : Nat) ^ (k + 3) * u + 9 := by
    rw [pureOddThenHalf]
    omega
  have rise_scale : 8 ^ length * ((elevenRise^[length]) (pureOddThenHalf k u) + 5) =
      9 ^ length * (pureOddThenHalf k u + 5) := repeated_eleven_mod_sixteen_transfer_scale run
  have binary : (2 : Nat) ^ (3 * length + 1) = 2 * 8 ^ length := by
    rw [pow_succ', pow_mul]
    rfl
  have ternary : (9 : Nat) ^ length = 3 ^ (2 * length) := by rw [pow_mul]; rfl
  rw [binary, Nat.mul_assoc, rise_scale, Nat.mul_left_comm 2, half_scale, ternary, Nat.mul_add,
    ← Nat.mul_assoc, ← pow_add, show (9 : Nat) = 3 ^ 2 by decide, ← pow_add,
    show 2 * length + (k + 3) = 2 * length + k + 3 by omega,
    Nat.add_comm]

theorem pure_odd_then_rise_terminal_ternary_divisibility {k u length : Nat} (u_odd : u % 2 = 1)
    (run : ElevenRiseRun (pureOddThenHalf k u) length) :
    let z := (elevenRise^[length]) (pureOddThenHalf k u)
    3 ^ (2 * length + 2) ∣ z + 5 ∧ ¬3 ^ (2 * length + 3) ∣ z + 5 := by
  let z := (elevenRise^[length]) (pureOddThenHalf k u)
  have scaled : 2 ^ (3 * length + 1) * (z + 5) =
      3 ^ (2 * length + 2) * (3 ^ (k + 1) * u + 1) := by
    rw [pure_odd_then_rise_affine_form u_odd run, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
      ← pow_add, show 2 * length + 2 + (k + 1) = 2 * length + k + 3 by omega, Nat.add_comm]
  have coprime := ((show Nat.Coprime 3 2 by decide).pow_left (2 * length + 2)).pow_right (3 * length + 1)
  constructor
  · apply coprime.dvd_of_dvd_mul_left
    rw [scaled]
    exact dvd_mul_right _ _
  · intro extra
    have product := Nat.dvd_mul_left_of_dvd extra (2 ^ (3 * length + 1))
    rw [scaled, show 2 * length + 3 = (2 * length + 2) + 1 by omega, pow_succ,
      Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < (3 : Nat)))] at product
    rw [pow_succ' (3 : Nat), Nat.mul_assoc, Nat.dvd_iff_mod_eq_zero] at product
    omega

/-- Read the ordinary orbit of any convergent binary prefix from the
terminal value after a pure odd run, one halving, and a rising run. -/
theorem pure_odd_then_rise_prefix_comparison_true (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u depth length : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (within : depth ≤ k + 3) (prefix_true : label (p / 2 ^ depth) = true)
    (run : ElevenRiseRun (pureOddThenHalf k u) length) :
    label (oddThenRisePrefixComparison depth length ((elevenRise^[length]) (pureOddThenHalf k u))) = true := by
  have u_pos : 0 < u := by omega
  have ternary_pos : 0 < (3 : Nat) ^ (k + 3) * u := Nat.mul_pos (Nat.pow_pos (by decide)) u_pos
  have true_at := pure_odd_exit_ternary_partner_from_binary_prefix label halve odd_step
    within u_pos form prefix_true
  rw [show ((3 : Nat) ^ (k + 3) * u - 1) + 1 = 3 ^ (k + 3) * u by omega,
    show (3 : Nat) ^ (k + 3) * u = 3 ^ depth * (3 ^ (k + 3 - depth) * u) by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le within],
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < (3 : Nat)))] at true_at
  rw [oddThenRisePrefixComparison, pure_odd_then_rise_affine_form u_odd run, Nat.add_sub_cancel_left,
    show (3 : Nat) ^ (2 * length + k + 3) * u = 3 ^ (2 * length + depth) * (3 ^ (k + 3 - depth) * u) by
      rw [← Nat.mul_assoc, ← pow_add, show 2 * length + depth + (k + 3 - depth) = 2 * length + k + 3 by omega],
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < (3 : Nat)))]
  exact true_at

#print axioms pure_odd_then_rise_terminal_ternary_divisibility
#print axioms pure_odd_then_rise_prefix_comparison_true

end CollatzResearch
