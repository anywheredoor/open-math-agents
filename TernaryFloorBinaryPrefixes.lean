import TernaryFloorShadow

namespace CollatzResearch

def TernaryFloorOffsetAtMost (a d t limit : Nat) : Prop :=
  let p := dyadicTernaryFloor a d
  let D := 3 ^ (d - oddSteps t p)
  D * shortcutAffineIntercept p t ≤ (2 : Nat) ^ a % 3 ^ d + D * 2 ^ t * limit

/-- If the removed binary suffix covers the positive offset, the
integer prefix is exactly a floor at the smaller ternary denominator. -/
theorem ternary_floor_binary_prefix_eq_of_offset {a d t j : Nat}
    (tick : 0 < t) (clock : t + j ≤ a) (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (odd_count : oddSteps t (dyadicTernaryFloor a d) ≤ d)
    (covered : TernaryFloorOffsetAtMost a d t (((shortcut^[t]) (dyadicTernaryFloor a d)) % 2 ^ j)) :
    dyadicTernaryFloor (a - t - j) (d - oddSteps t (dyadicTernaryFloor a d)) =
      ((shortcut^[t]) (dyadicTernaryFloor a d)) / 2 ^ j := by
  let p := dyadicTernaryFloor a d
  let m := (shortcut^[t]) p
  let D := (3 : Nat) ^ (d - oddSteps t p)
  let E := (2 : Nat) ^ t
  let S := (2 : Nat) ^ j
  let A := (2 : Nat) ^ (a - t)
  let A' := (2 : Nat) ^ (a - t - j)
  let C := shortcutAffineIntercept p t
  let r := (2 : Nat) ^ a % 3 ^ d
  let q := m / S
  let tail := m % S
  have t_le : t ≤ a := by omega
  have equation : D * (E * m) + r = E * A + D * C :=
    shortcut_ternary_floor_offset_equation t_le odd_count
  have offset_positive : r < D * C := shortcut_ternary_floor_offset_positive tick odd phase odd_count
  have upper_offset : D * C ≤ r + D * E * tail := covered
  have top : A < D * m := by
    apply Nat.lt_of_mul_lt_mul_left (a := E)
    calc
      E * A < D * (E * m) := by omega
      _ = E * (D * m) := by ac_rfl
  have form : m = S * q + tail := by
    rw [Nat.add_comm]
    exact (Nat.mod_add_div m S).symm
  have expansion : D * (E * m) = E * (D * (S * q)) + D * E * tail := by
    rw [form]
    ring
  rw [expansion] at equation
  have scaled : E * (D * (S * q)) ≤ E * A := by omega
  have below := Nat.le_of_mul_le_mul_left scaled (show 0 < E from Nat.two_pow_pos t)
  have small_tail : tail < S := Nat.mod_lt _ (Nat.two_pow_pos j)
  have m_lt : m < S * (q + 1) := by
    rw [form, Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left small_tail _
  have above : A < D * (S * (q + 1)) := top.trans_le (Nat.mul_le_mul_left D m_lt.le)
  have power : S * A' = A := by
    dsimp only [S, A', A]
    rw [← Nat.pow_add, show j + (a - t - j) = a - t by omega]
  have lower : q * D ≤ A' := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S from Nat.two_pow_pos j)
    rw [show S * (q * D) = D * (S * q) by ac_rfl, power]
    exact below
  have upper : A' < (q + 1) * D := by
    apply Nat.lt_of_mul_lt_mul_left (a := S)
    rw [power, show S * ((q + 1) * D) = D * (S * (q + 1)) by ac_rfl]
    exact above
  exact Nat.div_eq_of_lt_le lower upper

/-- A positive false binary prefix forces the removed suffix to be
strictly smaller than the offset, at any allowed pair of clocks. -/
theorem ternary_floor_false_binary_prefix_forces_large_offset (label : Nat → Bool)
    {a d t j : Nat} (denom : 0 < d) (tick : 0 < t) (clock : t + j ≤ a)
    (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (odd_count : oddSteps t (dyadicTernaryFloor a d) ≤ d)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (pos : 0 < ((shortcut^[t]) (dyadicTernaryFloor a d)) / 2 ^ j)
    (bad : label (((shortcut^[t]) (dyadicTernaryFloor a d)) / 2 ^ j) = false) :
    ¬TernaryFloorOffsetAtMost a d t (((shortcut^[t]) (dyadicTernaryFloor a d)) % 2 ^ j) := by
  intro cover
  have eq := ternary_floor_binary_prefix_eq_of_offset tick clock odd phase odd_count cover
  have counted := (shortcut_intercept_after_first_odd odd tick).1
  have smaller_den : d - oddSteps t (dyadicTernaryFloor a d) < d := Nat.sub_lt denom counted
  rw [← eq] at pos bad
  rw [smaller _ smaller_den _ pos] at bad
  contradiction

#print axioms ternary_floor_binary_prefix_eq_of_offset
#print axioms ternary_floor_false_binary_prefix_forces_large_offset

end CollatzResearch
