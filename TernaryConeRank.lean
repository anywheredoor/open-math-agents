import DyadicConeRatios
import TriplingPrefixTransfer

namespace CollatzResearch

def dyadicTernaryFloor (a d : Nat) : Nat := 2 ^ a / 3 ^ d

private theorem dyadic_ternary_floor_represents {n : Nat} (positive : 0 < n) :
    ∃ a d, dyadicTernaryFloor a d = n := by
  obtain ⟨a, d, _, low, high⟩ := dyadic_ternary_ratio_between n positive
  have pos : (0 : ℚ) < (3 : ℚ) ^ d := by positivity
  have lower : n * 3 ^ d < 2 ^ a := by
    exact_mod_cast (lt_div_iff₀ pos).mp low
  have upper : 2 ^ a < (n + 1) * 3 ^ d := by
    exact_mod_cast (div_lt_iff₀ pos).mp high
  exact ⟨a, d, Nat.div_eq_of_lt_le (by omega) upper⟩

theorem dyadic_ternary_floor_prefix {a d j : Nat} (clock : j ≤ a) :
    dyadicTernaryFloor a d / 2 ^ j = dyadicTernaryFloor (a - j) d := by
  have power : (2 : Nat) ^ a = 2 ^ j * 2 ^ (a - j) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le clock]
  unfold dyadicTernaryFloor
  rw [Nat.div_div_eq_div_mul, power, Nat.mul_comm (3 ^ d) (2 ^ j),
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos j)]

/-- Removing ternary places exposes the next digits of the remainder. -/
theorem dyadic_ternary_floor_split (a c h : Nat) :
    dyadicTernaryFloor a c =
      3 ^ h * dyadicTernaryFloor a (c + h) + (2 : Nat) ^ a % 3 ^ (c + h) / 3 ^ c := by
  have division : (2 : Nat) ^ a =
      3 ^ (c + h) * dyadicTernaryFloor a (c + h) + (2 : Nat) ^ a % 3 ^ (c + h) := by
    rw [Nat.add_comm]
    exact (Nat.mod_add_div _ _).symm
  unfold dyadicTernaryFloor at *
  conv_lhs => rw [division]
  rw [Nat.pow_add 3 c h, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide))]

/-- A least ternary denominator with a nonconvergent binary prefix
forces its first such prefix into the lowest third of the remainder range.
The triple and every positive prefix of the triple then come from a
strictly smaller denominator. -/
theorem ternary_cone_minimum_reverse (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (bad : ∃ n, 0 < n ∧ label n = false) :
    ∃ a c,
      let p := dyadicTernaryFloor a (c + 1)
      0 < p ∧ p % 2 = 1 ∧ label p = false ∧
      (2 : Nat) ^ a % 3 ^ (c + 1) < 3 ^ c ∧
      (∀ j, 0 < j → 0 < p / 2 ^ j → label (p / 2 ^ j) = true) ∧
      AllDyadicPrefixesTrue label (3 * p) ∧
      (∀ e ≤ c, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) := by
  classical
  let failure (d a : Nat) := 0 < dyadicTernaryFloor a d ∧ label (dyadicTernaryFloor a d) = false
  have exists_denominator : ∃ d, ∃ a, failure d a := by
    obtain ⟨n, pos, color⟩ := bad
    obtain ⟨a, d, form⟩ := dyadic_ternary_floor_represents pos
    exact ⟨d, a, form.symm ▸ pos, form.symm ▸ color⟩
  let d := Nat.find exists_denominator
  have exists_exponent : ∃ a, failure d a := Nat.find_spec exists_denominator
  let a := Nat.find exists_exponent
  let p := dyadicTernaryFloor a d
  have p_spec : 0 < p ∧ label p = false := Nat.find_spec exists_exponent
  have p_pos : 0 < p := p_spec.1
  have p_bad : label p = false := p_spec.2
  have smaller_denominator (e b : Nat) (below : e < d) (pos : 0 < dyadicTernaryFloor b e) :
      label (dyadicTernaryFloor b e) = true := by
    cases color : label (dyadicTernaryFloor b e) with
    | false => exact False.elim (Nat.find_min exists_denominator below ⟨b, pos, color⟩)
    | true => rfl
  have proper (j : Nat) (j_pos : 0 < j) (pos : 0 < p / 2 ^ j) : label (p / 2 ^ j) = true := by
    have clock : j ≤ a := by
      by_contra! late
      have below : p < 2 ^ j := (Nat.div_le_self _ _).trans_lt (Nat.pow_lt_pow_right (by decide) late)
      rw [Nat.div_eq_of_lt below] at pos
      omega
    change 0 < dyadicTernaryFloor a d / 2 ^ j at pos
    change label (dyadicTernaryFloor a d / 2 ^ j) = true
    rw [dyadic_ternary_floor_prefix clock] at pos ⊢
    cases color : label (dyadicTernaryFloor (a - j) d) with
    | false => exact False.elim (Nat.find_min exists_exponent (by omega) ⟨pos, color⟩)
    | true => rfl
  have powers_true (k : Nat) : label (2 ^ k) = true := by
    induction k with
    | zero => exact base
    | succ k ih => rw [Nat.pow_succ', halve, ih]
  have d_pos : 0 < d := by
    by_contra! zero
    have form : d = 0 := by omega
    have eq : p = 2 ^ a := by dsimp [p, dyadicTernaryFloor]; simp [form]
    rw [eq, powers_true] at p_bad
    contradiction
  have a_pos : 0 < a := by
    by_contra! zero
    have a_zero : a = 0 := by omega
    have eq : p = 0 := by
      dsimp [p, dyadicTernaryFloor]
      rw [a_zero, pow_zero]
      exact Nat.div_eq_of_lt (one_lt_pow₀ (by decide) d_pos.ne')
    omega
  have p_odd : p % 2 = 1 := by
    by_contra! other
    have eq : p = 2 * (p / 2) := by omega
    have good := proper 1 (by decide) (by simpa using (show 0 < p / 2 by omega))
    rw [pow_one] at good
    have bad_half := halve (p / 2)
    rw [← eq, p_bad, good] at bad_half
    contradiction
  obtain ⟨c, form⟩ := Nat.exists_eq_succ_of_ne_zero d_pos.ne'
  have den : 3 ^ d = 3 * 3 ^ c := by rw [form, Nat.pow_succ']
  let r := (2 : Nat) ^ a % 3 ^ d
  have bound : r < 3 * 3 ^ c := den ▸ Nat.mod_lt _ (Nat.pow_pos (by decide))
  have frac : dyadicTernaryFloor a c = 3 * p + r / 3 ^ c := by
    simpa only [p, r, form, Nat.succ_eq_add_one, pow_one] using dyadic_ternary_floor_split a c 1
  have small : r < 3 ^ c := by
    by_contra! big
    have digit : 1 ≤ r / 3 ^ c ∧ r / 3 ^ c ≤ 2 := by
      have low := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (3 : Nat)))).mpr
        (by simpa using big : 1 * 3 ^ c ≤ r)
      have high := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < (3 : Nat)))).mpr bound
      omega
    have coincide : dyadicTernaryFloor a c / 2 = 3 * (p / 2) + 2 := by rw [frac]; omega
    have half := dyadic_ternary_floor_prefix (d := c) (show 1 ≤ a by omega)
    rw [pow_one, coincide] at half
    have linked := odd_step (p / 2)
    rw [show 2 * (p / 2) + 1 = p by omega, half, p_bad] at linked
    rw [smaller_denominator c (a - 1) (by omega) (by rw [← half]; omega)] at linked
    contradiction
  have triple : dyadicTernaryFloor a c = 3 * p := by rw [frac, Nat.div_eq_of_lt small, Nat.add_zero]
  have triple_prefixes : AllDyadicPrefixesTrue label (3 * p) := by
    intro j pos
    rw [← triple] at pos ⊢
    have clock : j ≤ a := by
      by_contra! late
      have below : dyadicTernaryFloor a c < 2 ^ j :=
        (Nat.div_le_self _ _).trans_lt (Nat.pow_lt_pow_right (by decide) late)
      rw [Nat.div_eq_of_lt below] at pos
      omega
    rw [dyadic_ternary_floor_prefix clock] at pos ⊢
    exact smaller_denominator c (a - j) (by omega) pos
  have result : 0 < p ∧ p % 2 = 1 ∧ label p = false ∧ r < 3 ^ c ∧
      (∀ j, 0 < j → 0 < p / 2 ^ j → label (p / 2 ^ j) = true) ∧
      AllDyadicPrefixesTrue label (3 * p) ∧
      (∀ e ≤ c, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :=
    ⟨p_pos, p_odd, p_bad, small, proper, triple_prefixes,
      fun e below b pos => smaller_denominator e b (by omega) pos⟩
  exact ⟨a, c, by simpa only [p, r, form, Nat.succ_eq_add_one] using result⟩

#print axioms ternary_cone_minimum_reverse
#print axioms dyadic_ternary_floor_split

end CollatzResearch
