import GrowingResidueTransport

namespace CollatzResearch

theorem odd_steps_le_shortcuts (steps start : Nat) : oddSteps steps start ≤ steps := by
  induction steps with
  | zero => simp [oddSteps]
  | succ steps ih =>
    change oddSteps steps start + (shortcut^[steps]) start % 2 ≤ steps + 1
    omega

theorem eighth_prefix_tail_offset {u r m c j d steps allowance : Nat}
    (n : Nat) (form : n = 3 ^ m * u + c) (odds : j = oddSteps steps n)
    (c_small : c ≤ 2) (rounding : 1 + 3 ^ (steps + 1) ≤ 2 ^ steps * (allowance + 1))
    (relation : 3 ^ (d + j + m) * u = 2 ^ steps * r + 1) :
    r < 3 ^ d * (shortcut^[steps]) n ∧ 3 ^ d * (shortcut^[steps]) n ≤ r + allowance * 3 ^ d := by
  let y := (shortcut^[steps]) n
  have scaled : (3 : Nat) ^ d * (3 ^ j * (3 ^ m * u)) = 2 ^ steps * r + 1 := by
    rw [← relation, pow_add, pow_add]
    ac_rfl
  have lower : 2 ^ steps * r + 1 ≤ 2 ^ steps * (3 ^ d * y) := by
    calc
      _ = 3 ^ d * (3 ^ j * (3 ^ m * u)) := scaled.symm
      _ ≤ 3 ^ d * (3 ^ j * n) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [form]
        exact Nat.le_add_right _ _
      _ ≤ 3 ^ d * (2 ^ steps * y) := by
        rw [odds]
        exact Nat.mul_le_mul_left _ (affine_envelope steps n).1
      _ = _ := by ac_rfl
  have j_bound : j ≤ steps := odds ▸ odd_steps_le_shortcuts steps n
  have tail_bound : 3 ^ j * (c + 2 ^ (steps - j)) ≤ (3 : Nat) ^ (steps + 1) := by
    have c_term : 3 ^ j * c ≤ 3 ^ steps * 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) j_bound) c_small
    have binary_term : 3 ^ j * 2 ^ (steps - j) ≤ (3 : Nat) ^ steps := by
      calc
        _ ≤ 3 ^ j * 3 ^ (steps - j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le j_bound]
    calc
      _ = 3 ^ j * c + 3 ^ j * 2 ^ (steps - j) := Nat.mul_add ..
      _ ≤ 3 ^ steps * 2 + 3 ^ steps := Nat.add_le_add c_term binary_term
      _ = _ := by rw [pow_succ]; ring
  have upper : 2 ^ steps * (3 ^ d * (y + 1)) ≤ 2 ^ steps * (r + (allowance + 1) * 3 ^ d) := by
    calc
      _ = 3 ^ d * (2 ^ steps * (y + 1)) := Nat.mul_left_comm (2 ^ steps) (3 ^ d) (y + 1)
      _ ≤ 3 ^ d * (3 ^ j * (n + 2 ^ (steps - j))) := by
        rw [odds]
        exact Nat.mul_le_mul_left _ (shortcut_shifted_envelope steps n)
      _ = 2 ^ steps * r + 1 + 3 ^ d * (3 ^ j * (c + 2 ^ (steps - j))) := by
        rw [form, Nat.add_assoc, Nat.mul_add, Nat.mul_add, scaled]
      _ ≤ 2 ^ steps * r + 1 + 3 ^ d * 3 ^ (steps + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ tail_bound) _
      _ ≤ 2 ^ steps * r + 3 ^ d + 3 ^ d * 3 ^ (steps + 1) := by
        have positive : 1 ≤ (3 : Nat) ^ d := Nat.pow_pos (by decide)
        exact Nat.add_le_add_right (Nat.add_le_add_left positive _) _
      _ = 2 ^ steps * r + 3 ^ d * (1 + 3 ^ (steps + 1)) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      _ ≤ 2 ^ steps * r + 3 ^ d * (2 ^ steps * (allowance + 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ rounding) _
      _ = _ := by ring
  have upper' := Nat.le_of_mul_le_mul_left upper (Nat.two_pow_pos _)
  have lower' := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_le lower)
  have finish : 3 ^ d * y + 3 ^ d ≤ (r + allowance * 3 ^ d) + 3 ^ d := by
    calc
      _ = 3 ^ d * (y + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ r + (allowance + 1) * 3 ^ d := upper'
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  exact ⟨lower', Nat.le_of_add_le_add_right finish⟩

end CollatzResearch
