import AffineShiftedTernaryPartner
import ReverseFailureOddRun

namespace CollatzResearch

theorem div_of_one_below_multiple {m u : Nat} (m_pos : 0 < m) (u_pos : 0 < u) :
    (m * u - 1) / m = u - 1 := by
  have large : m ≤ m * u := Nat.le_mul_of_pos_right _ u_pos
  have expanded : m * u - 1 = m * (u - 1) + (m - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [expanded, Nat.mul_add_div m_pos, Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.add_zero]

/-- At the end of an initial odd run, division of the shifted exit by
a power of three reads the ordinary orbit of a binary prefix. -/
theorem pure_odd_exit_ternary_partner_from_binary_prefix (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k c u : Nat} (within : c ≤ k) (u_pos : 0 < u)
    (form : p = 2 ^ k * u - 1) (prefix_true : label (p / 2 ^ c) = true) :
    label ((((3 : Nat) ^ k * u - 1) + 1) / 3 ^ c - 1) = true := by
  have two_scale : (2 : Nat) ^ k * u = 2 ^ c * (2 ^ (k - c) * u) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le within]
  have prefix_eq : p / 2 ^ c = 2 ^ (k - c) * u - 1 := by
    rw [form, two_scale]
    exact div_of_one_below_multiple (Nat.two_pow_pos c) (Nat.mul_pos (Nat.two_pow_pos _) u_pos)
  rw [prefix_eq] at prefix_true
  have moved := (shortcut_iterate_label label halve odd_step (k - c) (2 ^ (k - c) * u - 1)).trans prefix_true
  rw [all_odd_stretch u_pos] at moved
  have ternary_pos : 0 < (3 : Nat) ^ k * u := Nat.mul_pos (Nat.pow_pos (by decide)) u_pos
  have three_scale : (3 : Nat) ^ k * u = 3 ^ c * (3 ^ (k - c) * u) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le within]
  rw [show ((3 : Nat) ^ k * u - 1) + 1 = 3 ^ k * u by omega, three_scale,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < (3 : Nat)))]
  exact moved

def EarlierPureOddPartnerJoiningExit (n : Nat) : Prop :=
  n % 256 = 42 ∨ n % 512 = 198 ∨ n % 512 = 362

private theorem pure_odd_one_ternary_place_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (integral : 3 ∣ n + 1) (exit : EarlierPureOddPartnerJoiningExit n) :
    label ((n + 1) / 3 - 1) = label n := by
  rcases exit with first | second | third
  · apply shifted_ternary_partner_joins_on_residue label halve odd_step
      (center := 1) (b := 0) (D := 3) (inv := 171) (root := 185) (finish := (27, 20))
      (main := [.half, .odd, .half, .half, .half, .half, .half, .odd])
      (other := [.half, .half, .half, .odd, .odd, .odd, .half, .half])
      (by decide) first integral <;> decide
  · apply shifted_ternary_partner_joins_on_residue label halve odd_step
      (center := 1) (b := 0) (D := 3) (inv := 171) (root := 237) (finish := (81, 38))
      (main := [.half, .odd, .odd, .half, .half, .half, .half, .half, .odd])
      (other := [.half, .half, .odd, .odd, .half, .odd, .odd, .half, .half])
      (by decide) second integral <;> decide
  · apply shifted_ternary_partner_joins_on_residue label halve odd_step
      (center := 1) (b := 0) (D := 3) (inv := 171) (root := 121) (finish := (81, 20))
      (main := [.half, .odd, .half, .half, .half, .half, .odd, .half, .odd])
      (other := [.half, .half, .half, .odd, .odd, .odd, .odd, .half, .half])
      (by decide) third integral <;> decide

/-- Three extra exit progressions have an ordinary join with the
trajectory of the known-convergent half of the original start. -/
theorem false_with_true_half_avoids_earlier_pure_odd_exits (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_pos : 0 < u)
    (bad : label p = false) (half : label (p / 2) = true) :
    ¬EarlierPureOddPartnerJoiningExit ((3 : Nat) ^ (k + 3) * u - 1) := by
  let n := (3 : Nat) ^ (k + 3) * u - 1
  intro exit
  have orbit : (shortcut^[k + 3]) p = n := by rw [form]; exact all_odd_stretch u_pos
  have n_bad : label n = false := by
    rw [← orbit]
    exact (shortcut_iterate_label label halve odd_step (k + 3) p).trans bad
  have good := pure_odd_exit_ternary_partner_from_binary_prefix label halve odd_step
    (c := 1) (by omega) u_pos form (by simpa only [pow_one] using half)
  have n_pos : 0 < (3 : Nat) ^ (k + 3) * u := Nat.mul_pos (Nat.pow_pos (by decide)) u_pos
  have shifted : n + 1 = (3 : Nat) ^ (k + 3) * u := by dsimp only [n]; omega
  have integral : 3 ∣ n + 1 := by
    rw [shifted, show k + 3 = k + 2 + 1 by omega, pow_succ', Nat.mul_assoc]
    exact dvd_mul_right _ _
  have same := pure_odd_one_ternary_place_joins_at_exit label halve odd_step integral exit
  change label ((n + 1) / 3 - 1) = true at good
  rw [same, n_bad] at good
  contradiction

#print axioms pure_odd_exit_ternary_partner_from_binary_prefix
#print axioms false_with_true_half_avoids_earlier_pure_odd_exits

end CollatzResearch
