import TernaryFloorContractingSteps

namespace CollatzResearch

/-- The two adjacent integer roundings coincide when the anchor is integral. -/
def DyadicTernaryRounded (a d n : Nat) : Prop :=
  (3 : Nat) ^ d * n < 2 ^ a + 3 ^ d ∧ 2 ^ a < 3 ^ d * (n + 1)

theorem ternary_floor_is_rounded (a d : Nat) :
    DyadicTernaryRounded a d (dyadicTernaryFloor a d) := by
  unfold DyadicTernaryRounded dyadicTernaryFloor
  have pos : 0 < (3 : Nat) ^ d := Nat.pow_pos (by decide)
  have lower : (3 : Nat) ^ d * (2 ^ a / 3 ^ d) ≤ 2 ^ a := Nat.mul_div_le _ _
  have upper : 2 ^ a < ((2 ^ a / 3 ^ d) + 1) * (3 : Nat) ^ d :=
    (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  exact ⟨lower.trans_lt (Nat.lt_add_of_pos_right pos), by rwa [Nat.mul_comm]⟩

theorem rounded_halving {a d n : Nat} (anchor : DyadicTernaryRounded (a + 1) d (2 * n)) :
    DyadicTernaryRounded a d n := by
  unfold DyadicTernaryRounded at anchor ⊢
  rw [pow_succ' (2 : Nat), Nat.mul_left_comm (3 ^ d) 2, Nat.mul_add, Nat.mul_one,
    Nat.mul_left_comm (3 ^ d) 2] at anchor
  have product : (3 : Nat) ^ d * (n + 1) = 3 ^ d * n + 3 ^ d := by rw [Nat.mul_add, Nat.mul_one]
  rw [product]
  omega

theorem rounded_odd_two_steps_down {a e n : Nat}
    (anchor : DyadicTernaryRounded (a + 2) (e + 1) n)
    (ceiling : 2 ^ (a + 2) < (3 : Nat) ^ (e + 1) * n) (one : n % 4 = 1) :
    DyadicTernaryRounded a e ((shortcut^[2]) n) := by
  let D := (3 : Nat) ^ e
  let A := (2 : Nat) ^ a
  have binary : (2 : Nat) ^ (a + 2) = 4 * A := by
    rw [pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
  have ternary : (3 : Nat) ^ (e + 1) = 3 * D := by rw [pow_succ']
  have above : 4 * A < 3 * D * n := by simpa only [binary, ternary] using ceiling
  have upper : 3 * D * n < 4 * A + 3 * D := by simpa only [binary, ternary] using anchor.1
  have two_step : 4 * (shortcut^[2]) n = 3 * n + 1 := by
    let z := shortcut n
    have odd : n % 2 ≠ 0 := by omega
    have z_even : z % 2 = 0 := by dsimp [z]; simp only [shortcut, if_neg odd]; omega
    have z_form : 2 * z = 3 * n + 1 := by dsimp [z]; simp only [shortcut, if_neg odd]; omega
    have next : 2 * shortcut z = z := by simp only [shortcut, if_pos z_even]; omega
    change 4 * shortcut z = 3 * n + 1
    omega
  let y := (shortcut^[2]) n
  have count : 4 * (D * y) = 3 * D * n + D := by
    calc
      _ = D * (4 * y) := by ac_rfl
      _ = _ := by rw [two_step]; ring
  change D * y < A + D ∧ A < D * (y + 1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem rounded_odd_one_step_and_lower_neighbor {a e n : Nat}
    (anchor : DyadicTernaryRounded (a + 1) (e + 1) n) (odd : n % 2 = 1) :
    (if (3 : Nat) ^ (e + 1) * n < 2 ^ (a + 1) + 3 ^ e then
      DyadicTernaryRounded a e (shortcut n)
    else DyadicTernaryRounded a e (shortcut n - 1)) := by
  let D := (3 : Nat) ^ e
  let A := (2 : Nat) ^ a
  have upper : 3 * D * n < 2 * A + 3 * D := by simpa only [pow_succ'] using anchor.1
  have lower : 2 * A < 3 * D * (n + 1) := by simpa only [pow_succ'] using anchor.2
  have half : 2 * shortcut n = 3 * n + 1 := by
    simp only [shortcut, if_neg (by omega : n % 2 ≠ 0)]
    omega
  have count : 2 * (D * shortcut n) = 3 * D * n + D := by
    calc
      _ = D * (2 * shortcut n) := by ac_rfl
      _ = _ := by rw [half]; ring
  have spread : 3 * D * (n + 1) = 3 * D * n + 3 * D := by ring
  rw [spread] at lower
  have positive : 1 ≤ shortcut n := by omega
  have pred : D * (shortcut n - 1) + D = D * shortcut n := by
    calc
      _ = D * (shortcut n - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel positive]
  rw [pow_succ' (2 : Nat) a, pow_succ' (3 : Nat) e]
  split
  next small =>
    change 3 * D * n < 2 * A + D at small
    change D * shortcut n < A + D ∧ A < D * (shortcut n + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  next large =>
    change ¬(3 * D * n < 2 * A + D) at large
    change D * (shortcut n - 1) < A + D ∧ A < D * (shortcut n - 1 + 1)
    rw [Nat.sub_add_cancel positive]
    have dpos : 0 < D := Nat.pow_pos (by decide)
    omega

end CollatzResearch
