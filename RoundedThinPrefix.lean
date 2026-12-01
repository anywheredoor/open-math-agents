import RoundedShiftedGap

namespace CollatzResearch

/-- At a surviving prefix with one excess odd step, subtracting one
from the current integer restores the rounding band at a lower denominator. -/
theorem rounded_unit_surplus_preceding_neighbor {a d p t : Nat}
    (anchor : DyadicTernaryRounded a d p) (above : (2 : Nat) ^ a < 3 ^ d * p)
    (survives : ∀ i, 0 < i → i ≤ a → (2 : Nat) ^ i * 3 ^ d ≤ roundedGapNumerator a d p i)
    (clock : t ≤ a) (tick : 0 < t) (unspent : oddSteps t p < d)
    (surplus : 2 * oddSteps t p = t + 1) (positive : 0 < (shortcut^[t]) p) :
    DyadicTernaryRounded (a - t) (d - oddSteps t p) ((shortcut^[t]) p - 1) := by
  let k := oddSteps t p
  let F := (3 : Nat) ^ (d - k)
  let E := (2 : Nat) ^ t
  let Q := E * 3 ^ k
  let A := (2 : Nat) ^ (a - t)
  let L := roundedGapNumerator a d p t
  let n := (shortcut^[t]) p
  have F_pos : 0 < F := Nat.pow_pos (by decide)
  have ternary : (3 : Nat) ^ d = 3 ^ k * F := by dsimp only [F]; rw [← pow_add, Nat.add_sub_of_le unspent.le]
  have binary : (2 : Nat) ^ a = E * A := by dsimp only [E, A]; rw [← pow_add, Nat.add_sub_of_le clock]
  have product : (2 : Nat) ^ t * 3 ^ d = Q * F := by rw [ternary]; dsimp only [Q, E]; ring
  have live : Q * F ≤ L := by rw [← product]; exact survives t tick clock
  have compact : L + Q * F < 3 * (Q * F) := by
    rw [← product]
    exact rounded_survival_shifted_gap_below anchor survives clock (by omega) (by omega : 2 * oddSteps t p ≤ t + 1)
      (by decide)
  have exact_image : L + Q * A = Q * (F * n) := by
    have image := rounded_gap_scaled_iterate_relation (t := t) above
    rw [binary, product] at image
    change L + 3 ^ k * (E * A) = (Q * F) * n at image
    calc
      _ = L + 3 ^ k * (E * A) := by dsimp only [Q]; ring
      _ = (Q * F) * n := image
      _ = _ := Nat.mul_assoc _ _ _
  have low : F + A ≤ F * n := by
    have scaled : Q * (F + A) ≤ Q * (F * n) := by
      rw [← exact_image, Nat.mul_add]
      exact Nat.add_le_add_right live _
    exact Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
  have high : F * n < 2 * F + A := by
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    rw [← exact_image, Nat.mul_add, show Q * (2 * F) = 2 * (Q * F) by ring]
    omega
  have product_n : F * n = F * (n - 1) + F := calc
    _ = F * (n - 1 + 1) := congrArg (F * ·) (Nat.sub_add_cancel positive).symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have neighbor_upper : F * (n - 1) < A + F := by rw [product_n] at high; omega
  have strict : A < F * n := (Nat.lt_add_of_pos_left F_pos).trans_le low
  change F * (n - 1) < A + F ∧ A < F * (n - 1 + 1)
  exact ⟨neighbor_upper, by rw [Nat.sub_add_cancel positive]; exact strict⟩

#print axioms rounded_unit_surplus_preceding_neighbor

end CollatzResearch
