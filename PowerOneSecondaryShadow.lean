import ScaledShortcut
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem scaled_iterate_negative_one {a : Int} (negative : a < 0) (i : Nat) :
    (scaledShortcut 1)^[i] a < 0 := by
  induction i with
  | zero => exact negative
  | succ i ih =>
    rw [Function.iterate_succ_apply', scaledShortcut]
    split <;> omega

private theorem scaled_iterate_nonnegative {q a : Int} (q_pos : 0 < q) (nonnegative : 0 ≤ a) (i : Nat) :
    0 ≤ (scaledShortcut q)^[i] a := by
  induction i with
  | zero => exact nonnegative
  | succ i ih =>
    rw [Function.iterate_succ_apply', scaledShortcut]
    split <;> omega

/-- A negative integer reference and a nonnegative rational reference
remain separated while their signed gap fits in the remaining low bits. -/
theorem opposite_sign_shadows_do_not_meet {q a b A B : Int} {x y i j l : Nat}
    (q_pos : 0 < q) (q_odd : q % 2 = 1) (A_pos : 1 ≤ A) (q_le : q ≤ B)
    (negative : a < 0) (nonnegative : 0 ≤ b) (left_bound : -A ≤ a) (right_bound : b ≤ B)
    (left : (2 : Int) ^ (i + l) ∣ (x : Int) - a)
    (right : (2 : Int) ^ (j + l) ∣ q * (y : Int) - b)
    (precision : q * ((2 : Int) ^ i * A) + 2 ^ j * B < 2 ^ l) :
    (shortcut^[i]) x ≠ (shortcut^[j]) y := by
  have B_pos : 0 < B := q_pos.trans_le q_le
  let s := (scaledShortcut 1)^[i] a
  let t := (scaledShortcut q)^[j] b
  have s_neg : q * s < 0 := Int.mul_neg_of_pos_of_neg q_pos (scaled_iterate_negative_one negative i)
  have t_nonneg : 0 ≤ t := scaled_iterate_nonnegative q_pos nonnegative j
  have s_bound := (scaled_iterate_bounds (by decide : (0 : Int) < 1) A_pos left_bound (by omega : a ≤ A) i).1
  change -((2 : Int) ^ i * A) ≤ s at s_bound
  have s_scaled := Int.mul_le_mul_of_nonneg_left s_bound q_pos.le
  rw [Int.mul_neg] at s_scaled
  have t_bound := (scaled_iterate_bounds q_pos q_le (by omega : -B ≤ b) right_bound j).2
  change t ≤ (2 : Int) ^ j * B at t_bound
  intro meet
  have low_left := scaled_shadow (q := 1) (by decide) (by simpa only [one_mul] using left)
  have transport : (scaledShortcut 1)^[i] (x : Int) = ((shortcut^[i]) x : Int) := by
    simpa only [one_mul] using iterate_scaled_nat (q := 1) (by decide) i x
  rw [transport] at low_left
  have lifted : (2 : Int) ^ l ∣ q * (((shortcut^[i]) x : Int) - s) := dvd_mul_of_dvd_right low_left q
  rw [mul_sub, meet] at lifted
  have low_right := scaled_shadow q_odd right
  rw [iterate_scaled_nat q_odd] at low_right
  have gap := Int.dvd_sub lifted low_right
  have divides : (2 : Int) ^ l ∣ t - q * s := by
    let yj := q * ((shortcut^[j]) y : Int)
    change (2 : Int) ^ l ∣ (yj - q * s) - (yj - t) at gap
    rwa [show (yj - q * s) - (yj - t) = t - q * s by ring] at gap
  have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ t - q * s) (by omega) divides
  omega

/-- In the secondary class `q*w ≡ 1`, neither the unscaled cofactor
nor a higher ternary scale minus one can join the negative offset in
bounded clocks with sufficient residue precision. -/
theorem power_one_secondary_shadow_separates {q P c w i j l : Nat}
    (q_odd : q % 2 = 1) (P_pos : 0 < P) (center : 2 ≤ c) (room : c ≤ q * w)
    (close : (2 : Int) ^ (max i j + l) ∣ (q : Int) * w - 1)
    (higher_precision : (2 : Int) ^ i * c + 2 ^ j * (P : Int) < 2 ^ l)
    (cofactor_precision : (q : Int) * (2 ^ i * c) + 2 ^ j * (q : Int) < 2 ^ l) :
    (shortcut^[i]) (q * w - c) ≠ (shortcut^[j]) (P * (q * w) - 1) ∧
    (shortcut^[i]) (q * w - c) ≠ (shortcut^[j]) w := by
  have c_lower : (2 : Int) ≤ c := by exact_mod_cast center
  have P_lower : (1 : Int) ≤ P := by exact_mod_cast P_pos
  have q_pos : (0 : Int) < q := by exact_mod_cast (show 0 < q by omega)
  have q_odd_int : (q : Int) % 2 = 1 := by exact_mod_cast q_odd
  have left : (2 : Int) ^ (i + l) ∣ ((q * w - c : Nat) : Int) - (1 - (c : Int)) := by
    rw [Nat.cast_sub room, Nat.cast_mul]
    have gap : (q : Int) * w - c - (1 - c) = (q : Int) * w - 1 := by omega
    rw [gap]
    exact (pow_dvd_pow 2 (Nat.add_le_add_right (Nat.le_max_left i j) l)).trans close
  have close_j : (2 : Int) ^ (j + l) ∣ (q : Int) * w - 1 :=
    (pow_dvd_pow 2 (Nat.add_le_add_right (Nat.le_max_right i j) l)).trans close
  have high_room : 1 ≤ P * (q * w) :=
    (by omega : 1 ≤ q * w).trans (Nat.le_mul_of_pos_left _ P_pos)
  have high : (2 : Int) ^ (j + l) ∣ (1 : Int) * ((P * (q * w) - 1 : Nat) : Int) - ((P : Int) - 1) := by
    rw [one_mul, Nat.cast_sub high_room, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
    have gap : (P : Int) * ((q : Int) * w) - 1 - (P - 1) = P * ((q : Int) * w - 1) := by ring
    rw [gap]
    exact dvd_mul_of_dvd_right close_j _
  constructor
  · apply opposite_sign_shadows_do_not_meet (q := 1) (a := 1 - (c : Int)) (b := (P : Int) - 1)
      (A := (c : Int)) (B := (P : Int)) (l := l) (by decide) (by decide) (by omega)
      P_lower (by omega) (by omega) (by omega) (by omega) left high
    simpa only [one_mul] using higher_precision
  · exact opposite_sign_shadows_do_not_meet q_pos q_odd_int (by omega) (le_refl (q : Int))
      (by omega : 1 - (c : Int) < 0) (by decide : 0 ≤ (1 : Int)) (by omega) (by omega)
      left close_j cofactor_precision

#print axioms opposite_sign_shadows_do_not_meet
#print axioms power_one_secondary_shadow_separates

end CollatzResearch
