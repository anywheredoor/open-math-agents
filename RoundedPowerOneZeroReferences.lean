import RoundedPowerOneEarlierCenter
import PowerOneCofactorRealization

namespace CollatzResearch

structure PowerOneZeroRow where
  phase : Nat
  exponent : Nat
  clock : Nat

def powerOneZeroRows : List PowerOneZeroRow :=
  [⟨0, 2, 6⟩, ⟨0, 4, 8⟩, ⟨0, 7, 12⟩, ⟨1, 3, 8⟩, ⟨1, 7, 12⟩, ⟨0, 51, 80⟩]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem powerOneZeroRows_checked {row : PowerOneZeroRow} (member : row ∈ powerOneZeroRows) :
    PowerOneZeroReference row.phase row.exponent row.clock := by
  simp only [powerOneZeroRows, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold PowerOneZeroReference <;> decide

/-- Every checked zero reference with at least three clocks gives
arbitrarily large actual exponents in its orbit-meeting class. -/
theorem power_one_fifteen_zero_meetings_realized {k e t : Nat}
    (k_pos : 0 < k) (phase : e < 3) (precision : 3 ≤ t) (checked : PowerOneZeroReference e (k - 1) t)
    (bound : Nat) :
    let v := 3 * k + 3 + e
    ∃ m w, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧ (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧
      (shortcut^[t + v]) (3 ^ m + 1) = (shortcut^[t + v]) (3 ^ (m - 1) + 1) := by
  let v := 3 * k + 3 + e
  have valuation : 4 ≤ v := by dsimp only [v]; omega
  obtain ⟨m, w, beyond, even, odd, factor, close⟩ :=
    power_one_realizes_secondary_shadow valuation precision (3 * k + 1 + e) (max bound 2)
  have w_pos : 0 < w := by omega
  have product : 1 ≤ (3 : Nat) ^ (3 * k + 1 + e) * w := Nat.mul_pos (Nat.pow_pos (by decide)) w_pos
  have nat_cast : (((3 : Nat) ^ (3 * k + 1 + e) * w - 1 : Nat) : Int) =
      (3 : Int) ^ (3 * k + 1 + e) * w - 1 := by
    rw [Nat.cast_sub product, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← nat_cast] at close
  have divides : (2 : Nat) ^ t ∣ (3 : Nat) ^ (3 * k + 1 + e) * w - 1 := by exact_mod_cast close
  have meeting := power_three_plus_one_fifteen_meets_at_zero ((Nat.le_max_right bound 2).trans beyond)
    k_pos phase w_pos factor checked divides
  exact ⟨m, w, (Nat.le_max_left bound 2).trans beyond, even, odd, factor, meeting⟩

/-- The deep zero reference applies at first valuation 159, giving
an unbounded class of exponents whose two power orbits meet at clock 239. -/
theorem power_one_fifteen_deep_zero_meetings (bound : Nat) :
    ∃ m w, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧ (3 : Nat) ^ (m - 1) + 5 = 2 ^ 159 * w ∧
      (shortcut^[239]) (3 ^ m + 1) = (shortcut^[239]) (3 ^ (m - 1) + 1) := by
  have checked : PowerOneZeroReference 0 51 80 := powerOneZeroRows_checked
    (row := ⟨0, 51, 80⟩) (by simp [powerOneZeroRows])
  exact power_one_fifteen_zero_meetings_realized (k := 52) (e := 0) (t := 80) (by decide)
    (by decide) (by decide) checked bound

#print axioms powerOneZeroRows_checked
#print axioms power_one_fifteen_zero_meetings_realized
#print axioms power_one_fifteen_deep_zero_meetings

end CollatzResearch
