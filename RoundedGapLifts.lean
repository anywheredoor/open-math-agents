import RoundedTernaryOrbit
import RoundedTernaryDenominatorOne

namespace CollatzResearch

/-- A ceiling gap determines the native shortcut input modulo any
power of two that fits within the numerator exponent. -/
theorem rounded_gap_binary_residue {a d p g t r : Nat} (clock : t ≤ a)
    (source : (3 : Nat) ^ d * p = 2 ^ a + g)
    (representative : (3 : Nat) ^ d * r % 2 ^ t = g % 2 ^ t) (small : r < 2 ^ t) :
    p % 2 ^ t = r := by
  have binary : (2 : Nat) ^ a % 2 ^ t = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ clock)
  have same : (3 : Nat) ^ d * p ≡ 3 ^ d * r [MOD 2 ^ t] := by
    change (3 : Nat) ^ d * p % 2 ^ t = (3 : Nat) ^ d * r % 2 ^ t
    rw [source, representative, Nat.add_mod, binary, Nat.zero_add, Nat.mod_mod]
  have coprime := (((show Nat.Coprime 2 3 by decide).pow_left t).pow_right d)
  have cancelled := Nat.ModEq.cancel_left_of_coprime coprime same
  exact (show p % 2 ^ t = r % 2 ^ t from cancelled).trans (Nat.mod_eq_of_lt small)

/-- A ceiling gap fixes the parity word while the binary exponent remains
available. Once the ternary denominator is used, the endpoint is a lift
of the stated integer offset. -/
theorem rounded_gap_lift {a d p g t r s c : Nat} (clock : t ≤ a)
    (source : (3 : Nat) ^ d * p = 2 ^ a + g)
    (representative : (3 : Nat) ^ d * r % 2 ^ t = g % 2 ^ t) (small : r < 2 ^ t)
    (odds : oddSteps t r = d + s)
    (offset : (3 : Nat) ^ s * g + shortcutAffineIntercept r t = 2 ^ t * c) :
    (shortcut^[t]) p = 3 ^ s * 2 ^ (a - t) + c := by
  have residue := rounded_gap_binary_residue clock source representative small
  obtain ⟨count, intercept⟩ := shortcut_residue_affine_data residue
  have scaled : (2 : Nat) ^ t * 2 ^ (a - t) = 2 ^ a := by
    rw [← pow_add, Nat.add_sub_of_le clock]
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
  calc
    _ = 3 ^ (d + s) * p + shortcutAffineIntercept r t := by
      rw [shortcut_affine_intercept_identity, count, odds, intercept]
    _ = 3 ^ s * (3 ^ d * p) + shortcutAffineIntercept r t := by rw [pow_add, Nat.mul_assoc, Nat.mul_left_comm]
    _ = 3 ^ s * 2 ^ a + (3 ^ s * g + shortcutAffineIntercept r t) := by rw [source, Nat.mul_add, Nat.add_assoc]
    _ = _ := by rw [offset, ← scaled]; ring

theorem rounded_ceiling_gap_mod_three {a d p g : Nat} (denom : 0 < d)
    (source : (3 : Nat) ^ d * p = 2 ^ a + g) :
    g % 3 = if a % 2 = 0 then 2 else 1 := by
  have multiple : 3 ∣ (3 : Nat) ^ d * p :=
    (Nat.pow_dvd_pow 3 (by omega : 1 ≤ d)).trans (dvd_mul_right _ _)
  have total := Nat.mod_eq_zero_of_dvd multiple
  rw [source, Nat.add_mod, two_pow_mod_three] at total
  by_cases even : a % 2 = 0 <;> simp only [even, if_true, if_false] at total ⊢ <;> omega

theorem rounded_ceiling_gap_mod_four {a d p g : Nat} (clock : 2 ≤ a)
    (source : (3 : Nat) ^ d * p = 2 ^ a + g) (odd_pair : p % 4 = 3) :
    g % 4 = (3 ^ d * 3) % 4 := by
  have binary : ((2 : Nat) ^ a) % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ clock)
  have total := congrArg (fun n => n % 4) source
  rw [Nat.add_mod, binary, Nat.zero_add, Nat.mod_mod, Nat.mul_mod (3 ^ d) p, odd_pair] at total
  rw [← total, Nat.mul_mod (3 ^ d) 3]

/-- An integer offset of one carries the rest of the binary exponent along
the positive two-cycle word. The terminal offset is one or two. -/
theorem rounded_positive_lift_reaches_power {a t p s : Nat} (clock : t ≤ a)
    (source : (shortcut^[t]) p = 3 ^ s * 2 ^ (a - t) + 1) :
    (shortcut^[a]) p = 3 ^ (s + (a - t) / 2 + (a - t) % 2) + (1 + (a - t) % 2) := by
  let e := a - t
  let m := e / 2
  let parity := e % 2
  have time : a = e + t := (Nat.sub_add_cancel clock).symm
  have e_form : e = parity + 2 * m := by dsimp [e, parity, m]; omega
  have binary : (2 : Nat) ^ e = 2 ^ (2 * m) * 2 ^ parity := by
    calc
      _ = (2 : Nat) ^ (2 * m + parity) := congrArg (fun n => (2 : Nat) ^ n) (by omega : e = 2 * m + parity)
      _ = _ := pow_add _ _ _
  change (shortcut^[a]) p = 3 ^ (s + m + parity) + (1 + parity)
  have rest : (shortcut^[a]) p = (shortcut^[e]) (3 ^ s * 2 ^ e + 1) := by
    calc
      _ = (shortcut^[e + t]) p := congrArg (fun n => (shortcut^[n]) p) time
      _ = _ := by rw [Function.iterate_add_apply, source]
  rw [rest, binary, show (3 : Nat) ^ s * (2 ^ (2 * m) * 2 ^ parity) =
      2 ^ (2 * m) * (3 ^ s * 2 ^ parity) by ac_rfl]
  rw [e_form, Function.iterate_add_apply, shortcut_positive_cycle_powers]
  have product : (3 : Nat) ^ m * (3 ^ s * 2 ^ parity) = 3 ^ (s + m) * 2 ^ parity := by
    rw [pow_add]
    ac_rfl
  rw [product]
  have bits : parity = 0 ∨ parity = 1 := by dsimp [parity]; omega
  rcases bits with even | odd
  · simp only [even, pow_zero, Nat.mul_one, Nat.add_zero, Function.iterate_zero_apply]
  · simp only [odd, pow_one, Function.iterate_one]
    let z := (3 : Nat) ^ (s + m)
    have bit : (z * 2 + 1) % 2 ≠ 0 := by omega
    change shortcut (z * 2 + 1) = 3 ^ (s + m + 1) + 2
    rw [shortcut, if_neg bit, pow_succ]
    change (3 * (z * 2 + 1) + 1) / 2 = z * 3 + 2
    omega

/-- The endpoint of a power of two plus one, with its binary exponent as the clock. -/
theorem shortcut_binary_plus_one_endpoint (a : Nat) :
    (shortcut^[a]) ((2 : Nat) ^ a + 1) = 3 ^ (a / 2 + a % 2) + (1 + a % 2) := by
  simpa using rounded_positive_lift_reaches_power (t := 0) (s := 0) (Nat.zero_le a)
    (p := (2 : Nat) ^ a + 1) (by simp)

#print axioms rounded_gap_lift
#print axioms rounded_positive_lift_reaches_power
#print axioms shortcut_binary_plus_one_endpoint

end CollatzResearch
