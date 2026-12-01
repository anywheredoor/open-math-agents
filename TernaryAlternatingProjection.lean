import TernaryFloorResidueArithmetic

namespace CollatzResearch

private theorem binary_ternary_monomial_avoids_seven (a b : Nat) : (2 ^ a * 3 ^ b) % 8 ≠ 7 := by
  cases a with
  | succ a =>
    rw [pow_succ' (2 : Nat), Nat.mul_assoc]
    omega
  | zero =>
    rw [pow_zero, Nat.one_mul]
    have residues : (3 : Nat) ^ b % 8 = 1 ∨ (3 : Nat) ^ b % 8 = 3 := by
      induction b with
      | zero => exact Or.inl (by decide)
      | succ b ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with first | second
        · rw [first]
          exact Or.inr (by decide)
        · rw [second]
          exact Or.inl (by decide)
    omega

/-- Projection of the signed eleven-cycle entry to the binary prefix
whose all-odd stretch will reach the comparison at the reset. -/
theorem alternating_entry_rank_projection {a d h periods x v : Nat}
    (multiple : 2 ≤ periods) (v_pos : 0 < v) (aligned : x + 17 = 2 ^ (11 * periods + 2) * v)
    (denominator : 2 ^ h ≤ 2 * (3 : Nat) ^ d)
    (growth : (3 : Nat) ^ (h + 6) ≤ 2 ^ (h + 6 + 4 * periods))
    (lower : (3 : Nat) ^ (h + 6) * 2 ^ a < 3 ^ d * (2 ^ (h + 10) * x))
    (upper : (3 : Nat) ^ d * (2 ^ (h + 10) * x) ≤
      3 ^ (h + 6) * 2 ^ a + 3 ^ d * (2 ^ (h + 10) * 2 ^ (4 * periods - 1))) :
    h + 10 + 4 * periods ≤ a ∧ h + 6 < d ∧
      dyadicTernaryFloor (a - (h + 10 + 4 * periods)) (d - (h + 6)) =
        2 ^ (7 * periods + 2) * v - 1 := by
  let j := 4 * periods
  let k := h + 6
  let t := h + 10
  let D := (3 : Nat) ^ d
  let G := (3 : Nat) ^ k
  let E := (2 : Nat) ^ t
  let A := (2 : Nat) ^ a
  let M := (2 : Nat) ^ j
  let L := (2 : Nat) ^ (j - 1)
  let B := (2 : Nat) ^ (7 * periods + 2) * v
  have lower : G * A < D * (E * x) := lower
  have upper : D * (E * x) ≤ G * A + D * (E * L) := upper
  have M_eq : M = 2 * L := by dsimp [M, L]; rw [← pow_succ']; congr; dsimp [j]; omega
  have L_large : 128 ≤ L := by
    change (2 : Nat) ^ 7 ≤ 2 ^ (j - 1)
    exact Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
  have align : x + 17 = M * B := by
    dsimp [M, B, j]
    rw [← Nat.mul_assoc, ← pow_add, show 4 * periods + (7 * periods + 2) = 11 * periods + 2 by omega]
    exact aligned
  have large_B : 8 ≤ B := by
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 3 ≤ 7 * periods + 2)).trans
      (Nat.le_mul_of_pos_right _ v_pos)
  have prefix_form : x = M * (B - 1) + (M - 17) := by
    have mult : M * B = M * (B - 1) + M := by
      calc
        _ = M * (B - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ B)]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have G_cap : G ≤ D * 2 ^ (j + 7) := by
    calc
      _ ≤ (2 : Nat) ^ h * 2 ^ (j + 6) := by
        rw [← pow_add, show h + (j + 6) = h + 6 + 4 * periods by dsimp [j]; omega]
        exact growth
      _ ≤ (2 * D) * 2 ^ (j + 6) := Nat.mul_le_mul_right _ denominator
      _ = _ := by rw [show j + 7 = (j + 6) + 1 by omega, pow_succ]; ring
  have numerator_clock : t + j ≤ a := by
    by_contra! short
    have A_cap : A ≤ E * L := by
      dsimp [A, E, L]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [j] at short ⊢; omega)
    have expand : D * 2 ^ (j + 7) * (E * L) + D * (E * L) =
        D * (E * (2 ^ (2 * j + 6) + L)) := by
      have exponents : (2 : Nat) ^ (j + 7) * L = 2 ^ (2 * j + 6) := by
        dsimp [L]
        rw [← pow_add, show j + 7 + (j - 1) = 2 * j + 6 by dsimp [j]; omega]
      rw [← exponents]
      ring
    have L_cap : L ≤ 2 ^ (2 * j + 6) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
    have combined : D * (E * x) ≤ D * (E * 2 ^ (2 * j + 7)) := by
      calc
        _ ≤ G * A + D * (E * L) := upper
        _ ≤ D * 2 ^ (j + 7) * (E * L) + D * (E * L) :=
          Nat.add_le_add_right (Nat.mul_le_mul G_cap A_cap) _
        _ = D * (E * (2 ^ (2 * j + 6) + L)) := expand
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          rw [show 2 * j + 7 = (2 * j + 6) + 1 by omega, pow_succ (2 : Nat) (2 * j + 6), Nat.mul_two]
          exact Nat.add_le_add_left L_cap _
    have x_cap := Nat.le_of_mul_le_mul_left
      (Nat.le_of_mul_le_mul_left combined (Nat.pow_pos (by decide) : 0 < D)) (Nat.two_pow_pos t)
    have large : (2 : Nat) ^ (2 * j + 8) ≤ x + 17 := by
      rw [aligned]
      have clock : 2 * j + 8 ≤ 11 * periods + 2 := by dsimp [j]; omega
      exact (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) clock).trans (Nat.le_mul_of_pos_right _ v_pos)
    rw [show 2 * j + 8 = (2 * j + 7) + 1 by omega, pow_succ] at large
    have scale_large : 32 ≤ (2 : Nat) ^ (2 * j + 7) := by
      change (2 : Nat) ^ 5 ≤ 2 ^ (2 * j + 7)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have N_pos : 0 < D * (E * M) := by positivity
  have decompose : D * (E * x) =
      (B - 1) * (D * (E * M)) + D * (E * (M - 17)) := by
    rw [prefix_form]
    ring
  have available : D * (E * L) ≤ D * (E * (M - 17)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have below : (B - 1) * (D * (E * M)) ≤ G * A := by omega
  have above : G * A < (B - 1 + 1) * (D * (E * M)) := by
    apply lower.trans_le
    rw [prefix_form, Nat.add_mul, Nat.one_mul]
    have remainder : M - 17 ≤ M := Nat.sub_le ..
    calc
      _ = (B - 1) * (D * (E * M)) + D * (E * (M - 17)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ remainder)) _
  have exact_division : (G * A) / (D * (E * M)) = B - 1 :=
    Nat.div_eq_of_lt_le below above
  have split_A : A = E * M * 2 ^ (a - (t + j)) := by
    dsimp [A, E, M]
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le numerator_clock]
  have B_mod : (B - 1) % 8 = 7 := by
    have divides : 8 ∣ B :=
      (Nat.pow_dvd_pow 2 (by omega : 3 ≤ 7 * periods + 2)).trans (dvd_mul_right _ _)
    obtain ⟨z, form⟩ := divides
    omega
  have rank : k < d := by
    by_contra! orders
    have split_G : G = D * 3 ^ (k - d) := by
      dsimp [G, D]
      rw [← pow_add, Nat.add_sub_of_le orders]
    have bad_monomial : (G * A) / (D * (E * M)) = 2 ^ (a - (t + j)) * 3 ^ (k - d) := by
      rw [split_A, split_G]
      rw [show (D * 3 ^ (k - d)) * (E * M * 2 ^ (a - (t + j))) =
        (D * (E * M)) * (2 ^ (a - (t + j)) * 3 ^ (k - d)) by ring]
      exact Nat.mul_div_cancel_left _ N_pos
    rw [bad_monomial] at exact_division
    exact binary_ternary_monomial_avoids_seven _ _ (exact_division ▸ B_mod)
  have split_D : D = G * 3 ^ (d - k) := by
    dsimp [D, G]
    rw [← pow_add, Nat.add_sub_of_le rank.le]
  have final : dyadicTernaryFloor (a - (t + j)) (d - k) = B - 1 := by
    rw [split_A, split_D] at exact_division
    have group_numerator : G * (E * M * 2 ^ (a - (t + j))) = (G * (E * M)) * 2 ^ (a - (t + j)) := by ring
    have group_denominator : (G * 3 ^ (d - k)) * (E * M) = (G * (E * M)) * 3 ^ (d - k) := by ring
    rw [group_numerator, group_denominator, Nat.mul_div_mul_left _ _ (by positivity)] at exact_division
    exact exact_division
  exact ⟨numerator_clock, rank, final⟩

#print axioms alternating_entry_rank_projection

end CollatzResearch
