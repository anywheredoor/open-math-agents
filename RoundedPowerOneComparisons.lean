import EighthPrefixPhase
import SignedAffineTranslation
import LateForwardDescent

namespace CollatzResearch

/-- An earlier power follows the signed rational reference with numerator
`3^j - C` while the aligned power-of-two factor remains available. -/
theorem power_three_plus_one_earlier_lift {C m j a t s w : Nat} {c : Int}
    (earlier : j ≤ m) (clock : t ≤ a) (factor : (3 : Nat) ^ m + C = 2 ^ a * w)
    (reference : (scaledShortcut ((3 : Int) ^ j))^[t] ((3 : Int) ^ j - (C : Int)) = 3 ^ j * c)
    (odds : signedShortcutOddCount ((3 : Int) ^ j) t ((3 : Int) ^ j - (C : Int)) = j + s) :
    ((shortcut^[t]) (3 ^ (m - j) + 1) : Int) = 2 ^ (a - t) * (3 ^ s * w) + c := by
  let Q := (3 : Int) ^ j
  have Q_pos : 0 < Q := by dsimp [Q]; positivity
  have source_pow : (3 : Int) ^ j * 3 ^ (m - j) = 3 ^ m := by
    rw [← pow_add, Nat.add_sub_of_le earlier]
  have source_factor : (3 : Int) ^ m + C = 2 ^ a * (w : Int) := by exact_mod_cast factor
  have binary : (2 : Int) ^ t * 2 ^ (a - t) = 2 ^ a := by
    rw [← pow_add, Nat.add_sub_of_le clock]
  have form : Q * ((3 ^ (m - j) + 1 : Nat) : Int) = (Q - C) + 2 ^ t * (2 ^ (a - t) * w) := by
    push_cast
    change (3 : Int) ^ j * (3 ^ (m - j) + 1) = (3 ^ j - C) + 2 ^ t * (2 ^ (a - t) * w)
    rw [mul_add, mul_one, source_pow, ← mul_assoc, binary, ← source_factor]
    ring
  have Q_odd : Q % 2 = 1 := by
    have power_odd (n : Nat) : (3 : Int) ^ n % 2 = 1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ, Int.mul_emod, ih]; decide
    exact power_odd j
  have moved := scaledShortcut_affine_translate Q t (Q - C) (2 ^ (a - t) * (w : Int))
  rw [← form, iterate_scaled_nat Q_odd] at moved
  change Q * ((shortcut^[t]) (3 ^ (m - j) + 1) : Int) =
    (scaledShortcut Q)^[t] (Q - C) + 3 ^ signedShortcutOddCount Q t (Q - C) * (2 ^ (a - t) * w) at moved
  change (scaledShortcut Q)^[t] (Q - C) = Q * c at reference
  change signedShortcutOddCount Q t (Q - C) = j + s at odds
  rw [reference, odds, pow_add] at moved
  have right : Q * c + (3 : Int) ^ j * 3 ^ s * (2 ^ (a - t) * w) =
      Q * (2 ^ (a - t) * (3 ^ s * w) + c) := by dsimp only [Q]; ring
  rw [right] at moved
  exact mul_left_cancel₀ (ne_of_gt Q_pos) moved

theorem power_three_plus_one_earlier_by_two_lift {m a w : Nat}
    (earlier : 2 ≤ m) (clock : 5 ≤ a) (factor : (3 : Nat) ^ m + 5 = 2 ^ a * w) :
    (shortcut^[5]) (3 ^ (m - 2) + 1) = 2 ^ (a - 5) * w + 1 := by
  have lifted := power_three_plus_one_earlier_lift (s := 0) (c := 1) earlier clock factor (by decide) (by decide)
  rw [pow_zero, one_mul] at lifted
  exact_mod_cast lifted

theorem power_three_plus_one_earlier_by_three_lift {m a w : Nat}
    (earlier : 3 ≤ m) (clock : 7 ≤ a) (factor : (3 : Nat) ^ m + 5 = 2 ^ a * w) :
    (shortcut^[7]) (3 ^ (m - 3) + 1) = 2 ^ (a - 7) * w + 1 := by
  have lifted := power_three_plus_one_earlier_lift (s := 0) (c := 1) earlier clock factor (by decide) (by decide)
  rw [pow_zero, one_mul] at lifted
  exact_mod_cast lifted

/-- Two preceding exponents supply adjacent positive ternary scales at
the end of an odd binary clock. -/
theorem power_three_plus_one_earlier_odd_clock {m r w : Nat} (earlier : 3 ≤ m)
    (factor : (3 : Nat) ^ m + 5 = 2 ^ (2 * r + 7) * w) :
    (shortcut^[2 * r + 7]) (3 ^ (m - 2) + 1) = 3 ^ (r + 1) * w + 1 ∧
    (shortcut^[2 * r + 7]) (3 ^ (m - 3) + 1) = 3 ^ r * w + 1 := by
  have second := power_three_plus_one_earlier_by_two_lift (by omega : 2 ≤ m) (by omega) factor
  have third := power_three_plus_one_earlier_by_three_lift earlier (by omega) factor
  refine ⟨?_, ?_⟩
  · rw [show 2 * r + 7 = 2 * (r + 1) + 5 by omega, Function.iterate_add_apply, second,
      show 2 * r + 7 - 5 = 2 * (r + 1) by omega, shortcut_positive_cycle_powers]
  · rw [Function.iterate_add_apply, third, show 2 * r + 7 - 7 = 2 * r by omega,
      shortcut_positive_cycle_powers]

/-- An even binary clock follows the same earlier arms to adjacent
ternary scales with terminal offset two. -/
theorem power_three_plus_one_earlier_even_clock {m r w : Nat} (earlier : 3 ≤ m)
    (factor : (3 : Nat) ^ m + 5 = 2 ^ (2 * r + 8) * w) :
    (shortcut^[2 * r + 8]) (3 ^ (m - 2) + 1) = 3 ^ (r + 2) * w + 2 ∧
    (shortcut^[2 * r + 8]) (3 ^ (m - 3) + 1) = 3 ^ (r + 1) * w + 2 := by
  have binary : (2 : Nat) ^ (2 * r + 8) * w = 2 ^ (2 * r + 7) * (2 * w) := by
    rw [show 2 * r + 8 = 2 * r + 7 + 1 by omega, pow_succ, Nat.mul_assoc]
  obtain ⟨second, third⟩ := power_three_plus_one_earlier_odd_clock earlier (factor.trans binary)
  have step (j : Nat) : shortcut (3 ^ j * (2 * w) + 1) = 3 ^ (j + 1) * w + 2 := by
    rw [pow_succ']
    have form : (3 : Nat) ^ j * (2 * w) = 2 * (3 ^ j * w) := by ac_rfl
    rw [form, Nat.mul_assoc]
    simp only [shortcut, if_neg (by omega : (2 * (3 ^ j * w) + 1) % 2 ≠ 0)]
    omega
  have last (n : Nat) : (shortcut^[2 * r + 8]) n = shortcut ((shortcut^[2 * r + 7]) n) := by
    rw [show 2 * r + 8 = 2 * r + 7 + 1 by omega, Function.iterate_succ_apply']
  exact ⟨(last _).trans ((congrArg shortcut second).trans (step (r + 1))),
    (last _).trans ((congrArg shortcut third).trans (step r))⟩

theorem shortcut_continues_minus_one_lift {n t r u : Nat} (positive : 0 < u)
    (seen : ((shortcut^[t]) n : Int) = (2 : Int) ^ r * u - 1) :
    (shortcut^[r + t]) n = 3 ^ r * u - 1 := by
  have raised : ((shortcut^[t]) n : Int) + 1 = (2 : Int) ^ r * u := by omega
  have seen_nat : (shortcut^[t]) n + 1 = (2 : Nat) ^ r * u := by exact_mod_cast raised
  rw [Function.iterate_add_apply, show (shortcut^[t]) n = 2 ^ r * u - 1 by omega]
  exact all_odd_stretch positive

structure PowerOneCenteredRow where
  center : Nat
  exponentGap : Nat
  clock : Nat
  extraOdds : Nat

/-- The two signed references reach minus one at specified clocks, and
these odd counts make their endpoint scales differ by exactly three. -/
def PowerOneCenteredRow.Checked (row : PowerOneCenteredRow) : Prop :=
  0 < row.exponentGap ∧ 2 ≤ row.clock ∧
    (scaledShortcut 1)^[row.clock] (1 - (row.center : Int)) = -1 ∧
    signedShortcutOddCount 1 row.clock (1 - (row.center : Int)) = row.extraOdds + 1 ∧
    (scaledShortcut ((3 : Int) ^ row.exponentGap))^[row.clock - 2]
      ((3 : Int) ^ row.exponentGap - (row.center : Int)) = -(3 : Int) ^ row.exponentGap ∧
    signedShortcutOddCount ((3 : Int) ^ row.exponentGap) (row.clock - 2)
      ((3 : Int) ^ row.exponentGap - (row.center : Int)) = row.exponentGap + row.extraOdds

/-- Verified signed reference paths for five centers, allowing either
one or two preceding exponents. -/
def powerOneCenteredRows : List PowerOneCenteredRow :=
  [⟨13, 1, 5, 0⟩, ⟨23, 1, 6, 0⟩, ⟨31, 1, 8, 1⟩, ⟨87, 2, 8, 0⟩, ⟨119, 2, 10, 1⟩]

theorem powerOneCenteredRows_checked {row : PowerOneCenteredRow} (member : row ∈ powerOneCenteredRows) :
    row.Checked := by
  simp only [powerOneCenteredRows, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> unfold PowerOneCenteredRow.Checked <;> decide

/-- A dyadic factor at a checked center exposes adjacent ternary scales
on the original power orbit and an earlier power orbit. -/
theorem power_three_plus_one_centered_clock {row : PowerOneCenteredRow} {m r w : Nat}
    (checked : row.Checked) (earlier : row.exponentGap ≤ m) (w_pos : 0 < w)
    (factor : (3 : Nat) ^ m + row.center = 2 ^ (r + row.clock) * w) :
    (shortcut^[r + row.clock]) (3 ^ m + 1) = 3 ^ (r + row.extraOdds + 1) * w - 1 ∧
    (shortcut^[r + row.clock]) (3 ^ (m - row.exponentGap) + 1) = 3 ^ (r + row.extraOdds + 2) * w - 1 := by
  obtain ⟨_, base_clock, native_ref, native_odds, previous_ref, previous_odds⟩ := checked
  have native := power_three_plus_one_earlier_lift (j := 0) (t := row.clock)
    (s := row.extraOdds + 1) (c := -1) (Nat.zero_le m) (by omega) factor
    (by simpa only [pow_zero, one_mul] using native_ref)
    (by simpa only [pow_zero, Nat.zero_add] using native_odds)
  rw [Nat.sub_zero m, show r + row.clock - row.clock = r by omega] at native
  have earlier_ref : (scaledShortcut ((3 : Int) ^ row.exponentGap))^[row.clock - 2]
      ((3 : Int) ^ row.exponentGap - (row.center : Int)) = 3 ^ row.exponentGap * (-1 : Int) := by
    simpa only [mul_neg, mul_one] using previous_ref
  have previous := power_three_plus_one_earlier_lift (j := row.exponentGap) (t := row.clock - 2)
    (s := row.extraOdds) (c := -1) earlier (by omega) factor earlier_ref previous_odds
  rw [show r + row.clock - (row.clock - 2) = r + 2 by omega] at previous
  have left := shortcut_continues_minus_one_lift (u := (3 : Nat) ^ (row.extraOdds + 1) * w)
    (Nat.mul_pos (Nat.pow_pos (by decide)) w_pos) (by push_cast; exact native)
  have right := shortcut_continues_minus_one_lift (u := (3 : Nat) ^ row.extraOdds * w)
    (Nat.mul_pos (Nat.pow_pos (by decide)) w_pos) (by push_cast; exact previous)
  rw [← Nat.mul_assoc, ← pow_add, show r + (row.extraOdds + 1) = r + row.extraOdds + 1 by omega] at left
  rw [show r + 2 + (row.clock - 2) = r + row.clock by omega, ← Nat.mul_assoc, ← pow_add,
    show r + 2 + row.extraOdds = r + row.extraOdds + 2 by omega] at right
  exact ⟨left, right⟩

/-- When the lower centered scale is three modulo four, the two arms
from a checked center meet after two more shortcuts. -/
theorem power_three_plus_one_centered_join {row : PowerOneCenteredRow} {m r w : Nat}
    (checked : row.Checked) (earlier : row.exponentGap ≤ m) (w_pos : 0 < w)
    (factor : (3 : Nat) ^ m + row.center = 2 ^ (r + row.clock) * w)
    (crest : (3 ^ (r + row.extraOdds + 1) * w) % 4 = 3) :
    (shortcut^[2 + (r + row.clock)]) (3 ^ m + 1) =
      (shortcut^[2 + (r + row.clock)]) (3 ^ (m - row.exponentGap) + 1) := by
  obtain ⟨native, previous⟩ := power_three_plus_one_centered_clock checked earlier w_pos factor
  let z := (3 : Nat) ^ (r + row.extraOdds + 1) * w
  have larger : (3 : Nat) ^ (r + row.extraOdds + 2) * w = 3 * z := by
    dsimp only [z]
    rw [show r + row.extraOdds + 2 = (r + row.extraOdds + 1) + 1 by omega, pow_succ', Nat.mul_assoc]
  have form : z = 4 * (z / 4) + 3 := by change z % 4 = 3 at crest; omega
  simp only [Function.iterate_add_apply shortcut 2 (r + row.clock), native, previous, larger]
  rw [show 3 ^ (r + row.extraOdds + 1) * w = z from rfl, form]
  let q := z / 4
  change (shortcut^[2]) (4 * q + 3 - 1) = (shortcut^[2]) (3 * (4 * q + 3) - 1)
  have low_one : shortcut (4 * q + 2) = 2 * q + 1 := by
    simp only [shortcut, if_pos (by omega : (4 * q + 2) % 2 = 0)]; omega
  have low_two : shortcut (2 * q + 1) = 3 * q + 2 := by
    simp only [shortcut, if_neg (by omega : (2 * q + 1) % 2 ≠ 0)]; omega
  have high_one : shortcut (12 * q + 8) = 6 * q + 4 := by
    simp only [shortcut, if_pos (by omega : (12 * q + 8) % 2 = 0)]; omega
  have high_two : shortcut (6 * q + 4) = 3 * q + 2 := by
    simp only [shortcut, if_pos (by omega : (6 * q + 4) % 2 = 0)]; omega
  rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega, show 3 * (4 * q + 3) - 1 = 12 * q + 8 by omega]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, low_one, low_two, high_one, high_two]

/-- The next depth of the `+13` comparison gives a new full exponent class. -/
theorem power_three_plus_one_joins_previous_at_twenty_one {m : Nat} (residue : m % 64 = 21) :
    (shortcut^[8]) (3 ^ m + 1) = (shortcut^[8]) (3 ^ (m - 1) + 1) := by
  have exponent : 21 + 64 * (m / 64) = m := by rw [← residue]; exact Nat.mod_add_div m 64
  have cycle : ((3 : Nat) ^ 64) % 256 = 1 := by decide
  have seed : ((3 : Nat) ^ 21) % 256 = 179 := by decide
  have power_mod : ((3 : Nat) ^ m) % 256 = 179 := calc
    _ = (3 ^ 21 * ((3 : Nat) ^ 64) ^ (m / 64)) % 256 := by rw [← pow_mul, ← pow_add, exponent]
    _ = _ := by rw [Nat.mul_mod, seed, Nat.pow_mod ((3 : Nat) ^ 64) (m / 64) 256, cycle, one_pow]; decide
  have plus_mod : (((3 : Nat) ^ m + 13) % 256) = 192 := by rw [Nat.add_mod, power_mod]
  have divides : 64 ∣ (3 : Nat) ^ m + 13 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256), plus_mod]
  obtain ⟨w, factor⟩ := divides
  have w_mod : w % 4 = 3 := by
    have seen : (64 * w) % 256 = 192 := by rw [← factor, plus_mod]
    omega
  let row : PowerOneCenteredRow := ⟨13, 1, 5, 0⟩
  have checked : row.Checked := powerOneCenteredRows_checked (by simp [row, powerOneCenteredRows])
  exact power_three_plus_one_centered_join (row := row) (r := 1) checked
    (by change 1 ≤ m; omega) (by omega) factor (by change (9 * w) % 4 = 3; omega)

#print axioms power_three_plus_one_earlier_lift
#print axioms power_three_plus_one_earlier_odd_clock
#print axioms power_three_plus_one_earlier_even_clock
#print axioms powerOneCenteredRows_checked
#print axioms power_three_plus_one_centered_join
#print axioms power_three_plus_one_joins_previous_at_twenty_one

end CollatzResearch
