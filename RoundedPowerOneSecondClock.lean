import RoundedPowerOneEven
import PowerThreeRationalClock

namespace CollatzResearch

def powerOneSecondCenter (e : Nat) : Nat := if e = 2 then 7 else 1

def powerOneSecondOddCount (e : Nat) : Nat := if e = 1 then 1 else 2

private theorem power_one_second_reference {e : Nat} (phase : e < 3) :
    let ref := (powerOneSecondCenter e : Int) - powerOneFifteenOffset e
    powerOneFifteenOffset e ≤ 10 ∧ (scaledShortcut 1)^[4] ref = -1 ∧
      signedShortcutOddCount 1 4 ref = powerOneSecondOddCount e := by
  have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

/-- A second binary clock near the appropriate odd center transports
all three exit phases to the all-odd family about minus one. -/
theorem shifted_fifteen_candidate_at_second_clock {q w r u e : Nat} (phase : e < 3)
    (positive : 0 < u) (factor : q * w = (2 : Nat) ^ (r + 4) * u + powerOneSecondCenter e) :
    (shortcut^[r + 4]) (q * w - powerOneFifteenOffset e) = 3 ^ (r + powerOneSecondOddCount e) * u - 1 := by
  obtain ⟨offset_bound, reference, odds⟩ := power_one_second_reference phase
  have room : powerOneFifteenOffset e ≤ q * w := calc
    _ ≤ 10 := offset_bound
    _ ≤ (2 : Nat) ^ 4 := by decide
    _ ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2 ^ (r + 4) * u := Nat.le_mul_of_pos_right _ positive
    _ ≤ q * w := by rw [factor]; exact Nat.le_add_right _ _
  have factor_int : (q : Int) * w = (2 : Int) ^ (r + 4) * u + powerOneSecondCenter e := by exact_mod_cast factor
  have form : ((q * w - powerOneFifteenOffset e : Nat) : Int) =
      ((powerOneSecondCenter e : Int) - powerOneFifteenOffset e) + 2 ^ 4 * (2 ^ r * (u : Int)) := by
    rw [Nat.cast_sub room, Nat.cast_mul, factor_int, pow_add]
    ring
  have first := shortcut_affine_from_signed form
  rw [reference, odds] at first
  have normalized : ((shortcut^[4]) (q * w - powerOneFifteenOffset e) : Int) =
      (2 : Int) ^ r * ((3 : Int) ^ powerOneSecondOddCount e * (u : Int)) - 1 := by rw [first]; ring
  have next := shortcut_continues_minus_one_lift (u := (3 : Nat) ^ powerOneSecondOddCount e * u)
    (Nat.mul_pos (Nat.pow_pos (by decide)) positive) (by push_cast; exact normalized)
  rwa [← Nat.mul_assoc, ← pow_add] at next

private theorem second_clock_three_power_dominates {r : Nat} (long : 5 ≤ r) :
    (2 : Nat) ^ (r + 4) < 3 ^ (r + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le long
  have left : (2 : Nat) ^ (5 + d + 4) = 512 * 2 ^ d := by
    rw [show 5 + d + 4 = 9 + d by omega, pow_add]
    rfl
  have right : (3 : Nat) ^ (5 + d + 1) = 729 * 3 ^ d := by
    rw [show 5 + d + 1 = 6 + d by omega, pow_add]
    rfl
  rw [left, right]
  exact (Nat.mul_lt_mul_of_pos_right (by decide : 512 < 729) (Nat.two_pow_pos d)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))

/-- Following the second clock for nine or more shortcuts strictly
increases the candidate. -/
theorem shifted_fifteen_long_second_clock_grows {q w r u e : Nat} (phase : e < 3) (long : 5 ≤ r)
    (positive : 0 < u) (factor : q * w = (2 : Nat) ^ (r + 4) * u + powerOneSecondCenter e) :
    q * w - powerOneFifteenOffset e < (shortcut^[r + 4]) (q * w - powerOneFifteenOffset e) := by
  have center_lt : powerOneSecondCenter e < powerOneFifteenOffset e := by
    have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have odds : 1 ≤ powerOneSecondOddCount e := by unfold powerOneSecondOddCount; split <;> decide
  have gain := (second_clock_three_power_dominates long).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) (Nat.add_le_add_left odds r))
  have scaled := Nat.mul_lt_mul_of_pos_right gain positive
  have binary_pos := Nat.mul_pos (Nat.two_pow_pos (r + 4)) positive
  have endpoint := shifted_fifteen_candidate_at_second_clock phase positive factor
  rw [endpoint, factor]
  omega

/-- When the secondary cofactor has additional binary precision, the
first earlier arm follows the nonnegative integer reference `P*C-1`. -/
theorem shifted_fifteen_comparison_second_prefix {q P w r u e t : Nat} (P_pos : 0 < P)
    (clock : t ≤ r + 4) (factor : q * w = (2 : Nat) ^ (r + 4) * u + powerOneSecondCenter e) :
    let ref := (P : Int) * powerOneSecondCenter e - 1
    ((shortcut^[t]) (P * (q * w) - 1) : Int) =
      (scaledShortcut 1)^[t] ref + 3 ^ signedShortcutOddCount 1 t ref * (2 ^ (r + 4 - t) * (P * (u : Int))) := by
  have center_pos : 0 < powerOneSecondCenter e := by unfold powerOneSecondCenter; split <;> decide
  have q_pos : 1 ≤ q * w := by rw [factor]; exact center_pos.trans_le (Nat.le_add_left _ _)
  have room : 1 ≤ P * (q * w) := q_pos.trans (Nat.le_mul_of_pos_left _ P_pos)
  have factor_int : (q : Int) * w = (2 : Int) ^ (r + 4) * u + powerOneSecondCenter e := by exact_mod_cast factor
  have binary : (2 : Int) ^ t * 2 ^ (r + 4 - t) = 2 ^ (r + 4) := by rw [← pow_add, Nat.add_sub_of_le clock]
  have form : ((P * (q * w) - 1 : Nat) : Int) =
      ((P : Int) * powerOneSecondCenter e - 1) + 2 ^ t * (2 ^ (r + 4 - t) * (P * (u : Int))) := by
    rw [Nat.cast_sub room, Nat.cast_mul, Nat.cast_mul, Nat.cast_one, factor_int,
      ← mul_assoc ((2 : Int) ^ t) (2 ^ (r + 4 - t)), binary]
    ring
  exact shortcut_affine_from_signed form

/-- The unscaled earlier cofactor follows a positive rational reference
with numerator `C` and denominator `q` at the second clock. -/
theorem shifted_fifteen_cofactor_second_prefix {q w r u e t : Nat} (odd : q % 2 = 1)
    (clock : t ≤ r + 4) (factor : q * w = (2 : Nat) ^ (r + 4) * u + powerOneSecondCenter e) :
    let ref := (powerOneSecondCenter e : Int)
    (q : Int) * ((shortcut^[t]) w : Int) =
      (scaledShortcut (q : Int))^[t] ref +
        3 ^ signedShortcutOddCount (q : Int) t ref * (2 ^ (r + 4 - t) * (u : Int)) := by
  have q_odd : (q : Int) % 2 = 1 := by exact_mod_cast odd
  have factor_int : (q : Int) * w = (2 : Int) ^ (r + 4) * u + powerOneSecondCenter e := by exact_mod_cast factor
  have binary : (2 : Int) ^ t * 2 ^ (r + 4 - t) = 2 ^ (r + 4) := by rw [← pow_add, Nat.add_sub_of_le clock]
  have moved := scaledShortcut_affine_translate (q : Int) t (powerOneSecondCenter e : Int) (2 ^ (r + 4 - t) * (u : Int))
  rw [← mul_assoc, binary, add_comm (powerOneSecondCenter e : Int), ← factor_int, iterate_scaled_nat q_odd] at moved
  exact moved

theorem shifted_fifteen_cofactor_integer_lift {a w r u e : Nat} (a_large : 2 ≤ a)
    (enough : a * (2 * a + 1) ≤ r + 4)
    (factor : (3 : Nat) ^ a * w = 2 ^ (r + 4) * u + powerOneSecondCenter e) :
    ∃ t ≤ a * (2 * a + 1), ∃ b, 0 < b ∧ b ≤ (3 : Nat) ^ a ∧
      (shortcut^[t]) w = 2 ^ (r + 4 - t) * u + b := by
  have positive : 0 < powerOneSecondCenter e := by unfold powerOneSecondCenter; split <;> decide
  have bound : powerOneSecondCenter e ≤ 7 := by unfold powerOneSecondCenter; split <;> decide
  have small : powerOneSecondCenter e ≤ (3 : Nat) ^ a := bound.trans
    ((by decide : 7 ≤ (3 : Nat) ^ 2).trans (Nat.pow_le_pow_right (by decide) a_large))
  exact earlier_cofactor_has_integer_lift positive small enough factor

#print axioms shifted_fifteen_candidate_at_second_clock
#print axioms shifted_fifteen_long_second_clock_grows
#print axioms shifted_fifteen_comparison_second_prefix
#print axioms shifted_fifteen_cofactor_second_prefix
#print axioms shifted_fifteen_cofactor_integer_lift

end CollatzResearch
