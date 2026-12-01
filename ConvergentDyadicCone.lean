import DyadicConeRatios
import LateForwardDescent
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem ternary_power_divides_two_power_add_one (k : Nat) :
    (3 : Nat) ^ (k + 1) ∣ 2 ^ ((3 : Nat) ^ k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let x := 2 ^ ((3 : Nat) ^ k)
    change (3 : Nat) ^ (k + 1) ∣ x + 1 at ih
    have extra : (3 : Nat) ^ (k + 2) ∣ 3 * x * (x + 1) := by
      obtain ⟨w, form⟩ := ih
      refine ⟨x * w, ?_⟩
      rw [form, show (3 : Nat) ^ (k + 2) = 3 * 3 ^ (k + 1) by rw [pow_succ']]
      ac_rfl
    have cube : (3 : Nat) ^ (k + 2) ∣ (x + 1) ^ 3 := by
      have more : (3 : Nat) ^ (k + 2) ∣ (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_mul]
        exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
      exact more.trans (pow_dvd_pow_of_dvd ih 3)
    have sum : x ^ 3 + 1 + 3 * x * (x + 1) = (x + 1) ^ 3 := by ring
    rw [← sum] at cube
    have result := (Nat.dvd_add_iff_left extra).mpr cube
    change (3 : Nat) ^ (k + 2) ∣ 2 ^ (3 ^ (k + 1)) + 1
    rw [Nat.pow_succ 3 k, pow_mul]
    exact result

private theorem odd_power_add_one_divisible {d x : Nat} (x_pos : 0 < x)
    (base : d ∣ x + 1) (t : Nat) : d ∣ x ^ (2 * t + 1) + 1 := by
  have square : d ∣ x ^ 2 - 1 := by
    have factor : x ^ 2 - 1 = (x + 1) * (x - 1) := by
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero x_pos.ne'
      rw [show y.succ - 1 = y by omega]
      have form : y.succ ^ 2 = (y.succ + 1) * y + 1 := by rw [Nat.succ_eq_add_one]; ring
      omega
    rw [factor]
    exact dvd_mul_of_dvd_left base _
  induction t with
  | zero => simpa using base
  | succ t ih =>
    have raised : d ∣ x ^ 2 * (x ^ (2 * t + 1) + 1) := dvd_mul_of_dvd_right ih _
    have x_ge : 1 ≤ x ^ 2 := Nat.pow_pos x_pos
    have eq : x ^ (2 * t.succ + 1) + 1 = x ^ 2 * (x ^ (2 * t + 1) + 1) - (x ^ 2 - 1) := by
      rw [show 2 * t.succ + 1 = 2 + (2 * t + 1) by omega, pow_add, Nat.mul_add, Nat.mul_one]
      omega
    rw [eq]
    exact Nat.dvd_sub raised square

/-- Every positive finite binary prefix has a positive extension
that reaches a power of two by a block of odd shortcuts. -/
theorem odd_shortcut_witness_in_dyadic_cone {n : Nat} (positive : 0 < n) :
    ∃ v L k A : Nat, 0 < v ∧ v / 2 ^ L = n ∧ (shortcut^[k]) v = 2 ^ A := by
  obtain ⟨a, K, k_pos, near_low, near_high⟩ := dyadic_ternary_ratio_between n positive
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k_pos.ne'
  let d := 3 ^ k.succ
  let H := a + d
  let A := 3 ^ k * (2 * H + 1)
  let L := A + k.succ - a
  have low : n * d < 2 ^ a := by
    have product := (lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ k.succ)).mp near_low
    dsimp [d]
    exact_mod_cast product
  have high : 2 ^ a < (n + 1) * d := by
    have product := (div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ k.succ)).mp near_high
    dsimp [d]
    exact_mod_cast product
  have A_large : H ≤ A := by
    have grow : 2 * H + 1 ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 3))
    omega
  have L_large : d ≤ L := by dsimp [H] at A_large; dsimp [L]; omega
  have exponent : L + a = A + k.succ :=
    Nat.sub_add_cancel ((Nat.le_add_right a d).trans (A_large.trans (Nat.le_add_right _ _)))
  have d_le_scale : d ≤ 2 ^ L := L_large.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have smaller_scale : (2 : Nat) ^ k.succ ≤ d := Nat.pow_le_pow_left (by decide) _
  have div : d ∣ 2 ^ A + 1 := by
    dsimp [A, d]
    rw [pow_mul]
    exact odd_power_add_one_divisible (Nat.two_pow_pos _) (ternary_power_divides_two_power_add_one k) H
  obtain ⟨w, full⟩ := div
  have w_pos : 0 < w := by
    by_contra! zero
    have pos : 0 < 2 ^ A + 1 := Nat.succ_pos _
    rw [full, show w = 0 by omega, Nat.mul_zero] at pos
    exact (Nat.lt_irrefl 0) pos
  let v := 2 ^ k.succ * w - 1
  have v_succ : v + 1 = 2 ^ k.succ * w := by
    have prod_pos := Nat.mul_pos (Nat.two_pow_pos k.succ) w_pos
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt prod_pos)
  have scaled : d * (v + 1) = 2 ^ a * 2 ^ L + 2 ^ k.succ := by
    calc
      _ = 2 ^ k.succ * (d * w) := by rw [v_succ]; ac_rfl
      _ = 2 ^ k.succ * (2 ^ A + 1) := by rw [← full]
      _ = _ := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add, ← Nat.pow_add,
          show k.succ + A = a + L by omega]
  have lower : n * 2 ^ L ≤ v := by
    have comparison : d * (n * 2 ^ L + 1) ≤ d * (v + 1) := by
      calc
        _ = (n * d) * 2 ^ L + d := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
        _ ≤ (n * d + 1) * 2 ^ L := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left d_le_scale _
        _ ≤ 2 ^ a * 2 ^ L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt low)
        _ ≤ d * (v + 1) := by rw [scaled]; exact Nat.le_add_right _ _
    have canceled := Nat.le_of_mul_le_mul_left comparison (Nat.pow_pos (by decide : 0 < 3))
    omega
  have upper : v < (n + 1) * 2 ^ L := by
    have comparison : d * (v + 1) ≤ d * ((n + 1) * 2 ^ L) := by
      calc
        _ = 2 ^ a * 2 ^ L + 2 ^ k.succ := scaled
        _ ≤ (2 ^ a + 1) * 2 ^ L := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left (smaller_scale.trans d_le_scale) _
        _ ≤ ((n + 1) * d) * 2 ^ L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt high)
        _ = _ := by ac_rfl
    have canceled := Nat.le_of_mul_le_mul_left comparison (Nat.pow_pos (by decide : 0 < 3))
    omega
  have pos : 0 < v := (Nat.mul_pos positive (Nat.two_pow_pos L)).trans_le lower
  have leading : v / 2 ^ L = n := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)).mpr upper))
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).mpr lower)
  have end_value : (shortcut^[k.succ]) v = 2 ^ A := by
    change (shortcut^[k.succ]) (2 ^ k.succ * w - 1) = 2 ^ A
    rw [all_odd_stretch w_pos]
    change d * w - 1 = 2 ^ A
    rw [← full]
    exact Nat.add_sub_cancel _ _
  exact ⟨v, L, k.succ, A, pos, leading, end_value⟩

#print axioms odd_shortcut_witness_in_dyadic_cone

end CollatzResearch
