import OddNineHighPhase

namespace CollatzResearch

private theorem binary_factor_le_ternary {k : Nat} (depth : 2 ≤ k) :
    (2 : Nat) ^ (k + 4) ≤ 9 * 3 ^ k := by
  calc
    _ = 64 * (2 : Nat) ^ (k - 2) := by rw [show k + 4 = 6 + (k - 2) by omega, pow_add]; rfl
    _ ≤ 81 * (3 : Nat) ^ (k - 2) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by
      have split : (3 : Nat) ^ k = 9 * 3 ^ (k - 2) :=
        (congrArg ((3 : Nat) ^ ·) (show k = 2 + (k - 2) by omega)).trans (pow_add 3 2 (k - 2))
      rw [split, ← Nat.mul_assoc]

/-- Stripping ternary factors from the failing arm gives a smaller
gap-three comparison whose upper arm is a pure dyadic lift. -/
theorem odd_gap_ternary_descent_data (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n k z : Nat}
    (factor : n + 1 = 9 * (3 ^ k * z)) (positive : 0 < z) (depth : 2 ≤ k)
    (residue : ((2 : Nat) ^ (k + 3) * z) % 9 = 1) :
    let p := (2 : Nat) ^ (k + 4) * z - 3
    p < n ∧ p % 18 = 17 ∧ p + 3 = 2 ^ (k + 4) * z ∧ label p = label n := by
  let c := (2 : Nat) ^ (k + 1) * z
  let p := (2 : Nat) ^ (k + 4) * z - 3
  have c_pos : 0 < c := Nat.mul_pos (Nat.two_pow_pos _) positive
  have packed : (2 : Nat) ^ (k + 4) * z = 8 * c := by
    dsimp only [c]
    rw [show k + 4 = 3 + (k + 1) by omega, pow_add, Nat.mul_assoc]
    rfl
  have p_form : p = 8 * c - 3 := by dsimp only [p]; rw [packed]
  have link : 2 * ((2 : Nat) ^ (k + 3) * z) = 2 ^ (k + 4) * z := by
    rw [pow_succ' (2 : Nat) (k + 3), Nat.mul_assoc]
  have cap : (2 : Nat) ^ (k + 4) * z ≤ n + 1 := by
    rw [factor, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (binary_factor_le_ternary depth)
  have odd := odd_step (4 * c - 2)
  rw [show 2 * (4 * c - 2) + 1 = p by omega, show 3 * (4 * c - 2) + 2 = 2 * (2 * (3 * c - 1)) by omega,
    halve, halve] at odd
  have path : (shortcut^[k + 1]) (3 * c - 1) = n := by
    have input : 3 * c = (2 : Nat) ^ (k + 1) * (3 * z) := by dsimp only [c]; ac_rfl
    rw [input, all_odd_stretch (Nat.mul_pos (by decide) positive)]
    have endpoint : (3 : Nat) ^ (k + 1) * (3 * z) = 9 * (3 ^ k * z) := by
      rw [pow_succ]
      change (3 ^ k * 3) * (3 * z) = (3 * 3) * (3 ^ k * z)
      ac_rfl
    rw [endpoint]
    omega
  have end_label := (shortcut_iterate_label label halve odd_step (k + 1) _).symm.trans (congrArg label path)
  exact ⟨by omega, by omega, by omega, odd.trans end_label⟩

#print axioms odd_gap_ternary_descent_data

/-- A pure odd run exchanges a full binary factor for a ternary factor while preserving the label. -/
theorem odd_gap_full_ternary_compression_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n k z : Nat}
    (factor : n + 1 = (3 : Nat) ^ k * z) (positive : 0 < z) :
    label ((2 : Nat) ^ k * z - 1) = label n := by
  have path : (shortcut^[k]) ((2 : Nat) ^ k * z - 1) = n := by
    rw [all_odd_stretch positive]
    omega
  exact (shortcut_iterate_label label halve odd_step k _).symm.trans (congrArg label path)

/-- Replacing ternary factors by binary factors gives a smaller (or equal)
input with the same odd-run endpoint and convergence label. -/
theorem odd_gap_ternary_compression_data (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n k z : Nat}
    (factor : n + 1 = 9 * (3 ^ k * z)) (positive : 0 < z) :
    let m := 9 * ((2 : Nat) ^ k * z) - 1
    0 < m ∧ m ≤ n ∧ label m = label n := by
  let m := 9 * ((2 : Nat) ^ k * z) - 1
  have core_pos : 0 < (2 : Nat) ^ k * z := Nat.mul_pos (Nat.two_pow_pos _) positive
  have size : 9 * ((2 : Nat) ^ k * z) ≤ 9 * (3 ^ k * z) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  have form : m = (2 : Nat) ^ k * (9 * z) - 1 := by dsimp only [m]; ac_rfl
  have endpoint : n + 1 = (3 : Nat) ^ k * (9 * z) := by rw [factor]; ac_rfl
  have link := odd_gap_full_ternary_compression_label label halve odd_step endpoint (Nat.mul_pos (by decide) positive)
  rw [← form] at link
  exact ⟨by omega, by omega, link⟩

#print axioms odd_gap_full_ternary_compression_label
#print axioms odd_gap_ternary_compression_data

end CollatzResearch
