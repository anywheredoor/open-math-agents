import TernaryConeRank
import ReverseFrontierTransfer
import NegativeShadowDescent

namespace CollatzResearch

def shortcutAffineIntercept (n : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    if ((shortcut^[t]) n) % 2 = 0 then shortcutAffineIntercept n t
    else 3 * shortcutAffineIntercept n t + 2 ^ t

theorem shortcut_affine_intercept_identity (n t : Nat) :
    2 ^ t * ((shortcut^[t]) n) = 3 ^ oddSteps t n * n + shortcutAffineIntercept n t := by
  induction t with
  | zero => simp [oddSteps, shortcutAffineIntercept]
  | succ t ih =>
    let m := (shortcut^[t]) n
    change 2 ^ t * m = _ at ih
    rw [Function.iterate_succ_apply', Nat.pow_succ, Nat.mul_assoc, oddSteps, shortcutAffineIntercept]
    change 2 ^ t * (2 * shortcut m) =
      3 ^ (oddSteps t n + m % 2) * n +
        (if m % 2 = 0 then shortcutAffineIntercept n t else 3 * shortcutAffineIntercept n t + 2 ^ t)
    by_cases even : m % 2 = 0
    · rw [if_pos even, even, Nat.add_zero, shortcut, if_pos even, show 2 * (m / 2) = m by omega]
      exact ih
    · have parity : m % 2 = 1 := by omega
      rw [if_neg even, parity, shortcut, if_neg even,
        show 2 * ((3 * m + 1) / 2) = 3 * m + 1 by omega]
      calc
        _ = 3 * (2 ^ t * m) + 2 ^ t := by ring
        _ = _ := by rw [ih, Nat.pow_succ']; ring

theorem shortcut_intercept_after_first_odd {n t : Nat}
    (odd : n % 2 = 1) (clock : 0 < t) :
    0 < oddSteps t n ∧ 3 ^ (oddSteps t n - 1) ≤ shortcutAffineIntercept n t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero clock.ne'
  clear clock
  induction t with
  | zero => simp [oddSteps, shortcutAffineIntercept, odd]
  | succ t ih =>
    let m := (shortcut^[t.succ]) n
    rw [oddSteps, shortcutAffineIntercept]
    change 0 < oddSteps t.succ n + m % 2 ∧
      3 ^ (oddSteps t.succ n + m % 2 - 1) ≤
        (if m % 2 = 0 then shortcutAffineIntercept n t.succ
          else 3 * shortcutAffineIntercept n t.succ + 2 ^ t.succ)
    by_cases even : m % 2 = 0
    · rw [if_pos even, even, Nat.add_zero]
      exact ih
    · rw [if_neg even, show m % 2 = 1 by omega]
      refine ⟨by omega, ?_⟩
      rw [show oddSteps t.succ n + 1 - 1 = (oddSteps t.succ n - 1) + 1 by omega, Nat.pow_succ']
      exact (Nat.mul_le_mul_left _ ih.2).trans (Nat.le_add_right _ _)

theorem shortcut_ternary_floor_offset_equation {a d t : Nat}
    (numerator_clock : t ≤ a) (denominator_clock : oddSteps t (dyadicTernaryFloor a d) ≤ d) :
    let p := dyadicTernaryFloor a d
    let k := oddSteps t p
    let D := 3 ^ (d - k)
    D * (2 ^ t * ((shortcut^[t]) p)) + (2 : Nat) ^ a % 3 ^ d =
      2 ^ t * 2 ^ (a - t) + D * shortcutAffineIntercept p t := by
  let p := dyadicTernaryFloor a d
  let k := oddSteps t p
  let D := (3 : Nat) ^ (d - k)
  let r := (2 : Nat) ^ a % 3 ^ d
  let C := shortcutAffineIntercept p t
  have flight := shortcut_affine_intercept_identity p t
  have k_le : k ≤ d := denominator_clock
  have Euclid : 3 ^ d * p + r = (2 : Nat) ^ a := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  have combined : D * 3 ^ k = 3 ^ d := by
    dsimp [D]
    rw [← Nat.pow_add, Nat.sub_add_cancel k_le]
  have numerator : (2 : Nat) ^ t * 2 ^ (a - t) = 2 ^ a := by
    rw [← Nat.pow_add, Nat.add_sub_of_le numerator_clock]
  change D * (2 ^ t * ((shortcut^[t]) p)) + r = 2 ^ t * 2 ^ (a - t) + D * C
  calc
    _ = (D * 3 ^ k) * p + r + D * C := by rw [flight]; ring
    _ = _ := by rw [combined, Euclid, numerator]

theorem shortcut_ternary_floor_offset_positive {a d t : Nat}
    (clock : 0 < t) (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (denominator_clock : oddSteps t (dyadicTernaryFloor a d) ≤ d) :
    let p := dyadicTernaryFloor a d
    (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - oddSteps t p) * shortcutAffineIntercept p t := by
  let p := dyadicTernaryFloor a d
  let k := oddSteps t p
  let D := (3 : Nat) ^ (d - k)
  let C := shortcutAffineIntercept p t
  have k_le : k ≤ d := denominator_clock
  have count : 0 < k ∧ 3 ^ (k - 1) ≤ C := shortcut_intercept_after_first_odd odd clock
  have scale : D * 3 ^ (k - 1) = 3 ^ (d - 1) := by
    dsimp only [D]
    rw [← Nat.pow_add, show d - k + (k - 1) = d - 1 by omega]
  exact phase.trans_le (scale ▸ Nat.mul_le_mul_left D count.2)

def TernaryFloorOffsetAtMostOne (a d t : Nat) : Prop :=
  let p := dyadicTernaryFloor a d
  let D := 3 ^ (d - oddSteps t p)
  D * shortcutAffineIntercept p t ≤ (2 : Nat) ^ a % 3 ^ d + D * 2 ^ t

/-- When the rational offset is at most one, an orbit started in the
lowest remainder third is one above the lower-denominator floor.
The first odd shortcut supplies the strict lower offset bound. -/
theorem shortcut_iterate_is_one_above_ternary_floor {a d t : Nat}
    (clock : 0 < t) (numerator_clock : t ≤ a)
    (odd : dyadicTernaryFloor a d % 2 = 1) (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (denominator_clock : oddSteps t (dyadicTernaryFloor a d) ≤ d)
    (offset : TernaryFloorOffsetAtMostOne a d t) :
    dyadicTernaryFloor (a - t) (d - oddSteps t (dyadicTernaryFloor a d)) + 1 =
      (shortcut^[t]) (dyadicTernaryFloor a d) := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  let k := oddSteps t p
  let C := shortcutAffineIntercept p t
  let D := (3 : Nat) ^ (d - k)
  let E := (2 : Nat) ^ t
  let A := (2 : Nat) ^ (a - t)
  let m := (shortcut^[t]) p
  have equation : D * (E * m) + r = E * A + D * C :=
    shortcut_ternary_floor_offset_equation numerator_clock denominator_clock
  have r_small : r < D * C := shortcut_ternary_floor_offset_positive clock odd phase denominator_clock
  have top : A < D * m := by
    apply Nat.lt_of_mul_lt_mul_left (a := E)
    calc
      E * A < D * (E * m) := by omega
      _ = E * (D * m) := by ac_rfl
  have cap : D * m ≤ A + D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < E from Nat.two_pow_pos t)
    have bound : D * C ≤ r + D * E := offset
    rw [Nat.mul_add, Nat.mul_left_comm E D, Nat.mul_comm E D]
    omega
  have m_pos : 0 < m := Nat.pos_of_ne_zero fun zero =>
    Nat.not_lt_zero A (by simpa only [zero, Nat.mul_zero] using top)
  have bottom : D * (m - 1) ≤ A := by
    have restored : D * (m - 1) + D = D * m := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega]
    omega
  change A / D + 1 = m
  rw [Nat.div_eq_of_lt_le (show (m - 1) * D ≤ A by rwa [Nat.mul_comm])
    (show A < (m - 1 + 1) * D by rwa [show m - 1 + 1 = m by omega, Nat.mul_comm])]
  omega

/-- At a clock with offset at most one and an odd endpoint, the false orbit
value has a true aligned half supplied by a lower ternary denominator. -/
theorem ternary_floor_offset_forces_suffix (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) {a d t : Nat}
    (denom : 0 < d) (clock : 0 < t) (numerator_clock : t ≤ a)
    (odd : dyadicTernaryFloor a d % 2 = 1)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (denominator_clock : oddSteps t (dyadicTernaryFloor a d) ≤ d)
    (offset : TernaryFloorOffsetAtMostOne a d t)
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true)
    (endpoint_odd : ((shortcut^[t]) (dyadicTernaryFloor a d)) % 2 = 1) :
    let m := (shortcut^[t]) (dyadicTernaryFloor a d)
    m % 8 = 1 ∨ m % 8 = 7 ∨ m % 16 = 11 := by
  let p := dyadicTernaryFloor a d
  let m := (shortcut^[t]) p
  let e := d - oddSteps t p
  let q := dyadicTernaryFloor (a - t) e
  have join : q + 1 = m := shortcut_iterate_is_one_above_ternary_floor
    clock numerator_clock odd phase denominator_clock offset
  have false_end : label m = false := (shortcut_iterate_label label halve odd_step t p).trans bad
  have left : 0 < q := by
    by_contra! zero
    have one : m = 1 := by omega
    rw [one, base] at false_end
    contradiction
  have kpos : 0 < oddSteps t p := (shortcut_intercept_after_first_odd odd clock).1
  have earlier : e < d := Nat.sub_lt denom kpos
  have good : label q = true := smaller e earlier (a - t) left
  have endOdd : m % 2 = 1 := endpoint_odd
  have same := halve (m / 2)
  rw [show 2 * (m / 2) = q by omega, good] at same
  exact odd_false_with_true_half_suffix label halve odd_step endpoint_odd false_end same.symm

#print axioms shortcut_iterate_is_one_above_ternary_floor
#print axioms ternary_floor_offset_forces_suffix

end CollatzResearch
