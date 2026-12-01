import RoundedPowerOneFiftyClock
import PowerOneCofactorRealization

namespace CollatzResearch

/-- The depth-50 comparison occurs at arbitrarily large exponents with
any prescribed further binary factor of length at least 30. -/
theorem power_one_fifty_clock_descent_family {L : Nat} (clock : 30 ≤ L) (bound : Nat) :
    ∃ m w u n, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧ (3 : Nat) ^ (m - 1) + 5 = 2 ^ 50 * w ∧
      (3 : Nat) ^ 48 * w = 2 ^ L * u + 1 ∧ 0 < n ∧ n < 3 ^ m + 1 ∧
      n + 1 = 2 ^ (L - 27) * u ∧ n % 243 = 81 ∧ (shortcut^[80]) (3 ^ m + 1) = (shortcut^[3]) n ∧
      (shortcut^[L + 50]) (3 ^ (m - 1) + 1) = u := by
  obtain ⟨m, w, beyond, even, odd, factor, close⟩ := power_one_realizes_secondary_shadow (v := 50)
    (by decide) (by omega : 3 ≤ L) 48 (max bound 2)
  have w_pos : 0 < w := by omega
  have product : 1 ≤ (3 : Nat) ^ 48 * w := Nat.mul_pos (Nat.pow_pos (by decide)) w_pos
  have cast : (((3 : Nat) ^ 48 * w - 1 : Nat) : Int) = (3 : Int) ^ 48 * w - 1 := by
    rw [Nat.cast_sub product, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← cast] at close
  have divides : (2 : Nat) ^ L ∣ (3 : Nat) ^ 48 * w - 1 := by exact_mod_cast close
  obtain ⟨u, centered⟩ := divides
  have binary : (3 : Nat) ^ 48 * w = 2 ^ L * u + 1 :=
    (Nat.sub_add_cancel product).symm.trans (congrArg (· + 1) centered)
  have paths := power_three_plus_one_fifty_clock_signed_descent ((Nat.le_max_right bound 2).trans beyond)
    w_pos clock factor binary
  exact ⟨m, w, u, 2 ^ (L - 27) * u - 1, (Nat.le_max_left bound 2).trans beyond, even, odd, factor, binary, paths⟩

#print axioms power_one_fifty_clock_descent_family

end CollatzResearch
