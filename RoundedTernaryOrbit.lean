import RoundedTernaryArithmetic
import TernaryFloorShadow
import GrowingResidueTransport

namespace CollatzResearch

/-- A strict ceiling offset returns to the rounding band exactly when
its scaled positive gap is less than one unit. Integrality prevents a
return after the ternary denominator has been consumed. -/
theorem rounded_ceiling_iterate_returns_at_gap {a d p t : Nat}
    (above : (2 : Nat) ^ a < 3 ^ d * p) (clock : t ≤ a)
    (contracts : (3 : Nat) ^ oddSteps t p * (3 ^ d * p - 2 ^ a) +
      3 ^ d * shortcutAffineIntercept p t < 2 ^ t * 3 ^ d) :
    oddSteps t p < d ∧ DyadicTernaryRounded (a - t) (d - oddSteps t p) ((shortcut^[t]) p) := by
  let k := oddSteps t p
  let C := shortcutAffineIntercept p t
  let n := (shortcut^[t]) p
  let E := (2 : Nat) ^ t
  let A := (2 : Nat) ^ (a - t)
  let B := (2 : Nat) ^ a
  let D := (3 : Nat) ^ d
  let K := (3 : Nat) ^ k
  let g := D * p - B
  have Epos : 0 < E := Nat.two_pow_pos _
  have ceiling : B < D * p := above
  have gpos : 0 < g := Nat.sub_pos_of_lt ceiling
  have split : D * p = B + g := by dsimp only [g]; omega
  have binary : E * A = B := by dsimp [E, A, B]; rw [← pow_add, Nat.add_sub_of_le clock]
  have affine : E * n = K * p + C := shortcut_affine_intercept_identity p t
  have bound : K * g + D * C < E * D := contracts
  have k_lt : k < d := by
    by_contra! exhausted
    let G := (3 : Nat) ^ (k - d)
    have Gpos : 0 < G := Nat.pow_pos (by decide)
    have ternary : G * D = K := by
      dsimp [G, D, K]
      rw [Nat.mul_comm, ← pow_add, Nat.add_sub_of_le exhausted]
    have exact_end : E * n = E * (G * A) + (G * g + C) := by
      rw [affine, ← ternary, Nat.mul_assoc, split, ← binary]
      ring
    have high : G * g + C < E := by
      apply Nat.lt_of_mul_lt_mul_left (a := D)
      calc
        _ = K * g + D * C := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm D G, ternary]
        _ < E * D := bound
        _ = _ := Nat.mul_comm E D
    have low : 0 < G * g + C := (Nat.mul_pos Gpos gpos).trans_le (Nat.le_add_right _ _)
    have n_lo : G * A < n := by
      apply Nat.lt_of_mul_lt_mul_left (a := E)
      omega
    have n_hi : n < G * A + 1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := E)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  let F := (3 : Nat) ^ (d - k)
  have Fpos : 0 < F := Nat.pow_pos (by decide)
  have ternary : F * K = D := by
    dsimp [F, K, D]
    rw [← pow_add, Nat.sub_add_cancel k_lt.le]
  have exact_end : E * (F * n) = E * A + (g + F * C) := by
    calc
      _ = F * (E * n) := Nat.mul_left_comm E F n
      _ = (F * K) * p + F * C := by rw [affine, Nat.mul_add, Nat.mul_assoc]
      _ = _ := by rw [ternary, split, binary, Nat.add_assoc]
  have high : g + F * C < F * E := by
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    calc
      _ = K * g + D * C := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K F, ternary]
      _ < E * D := bound
      _ = _ := by rw [← ternary]; ac_rfl
  have low : 0 < g + F * C := gpos.trans_le (Nat.le_add_right _ _)
  have below : A < F * n := Nat.lt_of_mul_lt_mul_left (a := E) (by omega)
  have over : F * n < A + F := by
    apply Nat.lt_of_mul_lt_mul_left (a := E)
    rw [Nat.mul_add, Nat.mul_comm E F]
    omega
  exact ⟨k_lt, over, below.trans_le (by rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_right _ _)⟩

/-- The worst ceiling gap is an upper bound for every actual strict gap. -/
theorem rounded_ceiling_iterate_returns {a d p t : Nat} (anchor : DyadicTernaryRounded a d p)
    (above : (2 : Nat) ^ a < 3 ^ d * p) (clock : t ≤ a)
    (contracts : (3 : Nat) ^ oddSteps t p + shortcutAffineIntercept p t ≤ 2 ^ t) :
    oddSteps t p < d ∧ DyadicTernaryRounded (a - t) (d - oddSteps t p) ((shortcut^[t]) p) := by
  apply rounded_ceiling_iterate_returns_at_gap above clock
  let D := (3 : Nat) ^ d
  let K := (3 : Nat) ^ oddSteps t p
  let C := shortcutAffineIntercept p t
  have cap : D * p < 2 ^ a + D := anchor.1
  have ceiling : (2 : Nat) ^ a < D * p := above
  have smaller : D * p - 2 ^ a < D := by omega
  change K * (D * p - 2 ^ a) + D * C < 2 ^ t * D
  calc
    _ < K * D + D * C := Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left smaller (Nat.pow_pos (by decide) : 0 < K)) _
    _ = (K + C) * D := by ring
    _ ≤ _ := Nat.mul_le_mul_right D contracts

/-- The intercept, like the odd count, is constant on each residue class
at the full depth of a shortcut word. -/
theorem shortcut_affine_intercept_translate (t n u : Nat) :
    shortcutAffineIntercept (n + 2 ^ t * u) t = shortcutAffineIntercept n t := by
  obtain ⟨count, orbit⟩ := shortcut_translate_odd_count t n u
  have left := shortcut_affine_intercept_identity (n + 2 ^ t * u) t
  have right := shortcut_affine_intercept_identity n t
  rw [count, orbit, Nat.mul_add (2 ^ t), right, Nat.mul_add (3 ^ oddSteps t n)] at left
  have products :
      2 ^ t * (3 ^ oddSteps t n * u) = 3 ^ oddSteps t n * (2 ^ t * u) := by ac_rfl
  rw [products] at left
  omega

/-- Extract the two coefficients from the shortcut residue at its clock. -/
theorem shortcut_residue_affine_data {p t r : Nat} (residue : p % 2 ^ t = r) :
    oddSteps t p = oddSteps t r ∧ shortcutAffineIntercept p t = shortcutAffineIntercept r t := by
  have form : p = r + 2 ^ t * (p / 2 ^ t) := by rw [← residue]; exact (Nat.mod_add_div p _).symm
  have count : oddSteps t p = oddSteps t r := by
    rw [form]
    exact (shortcut_translate_odd_count t r (p / 2 ^ t)).1
  have affine : shortcutAffineIntercept p t = shortcutAffineIntercept r t := by
    rw [form, shortcut_affine_intercept_translate]
  exact ⟨count, affine⟩

theorem rounded_ceiling_residue_return {a d p t r : Nat} (anchor : DyadicTernaryRounded a d p)
    (above : (2 : Nat) ^ a < 3 ^ d * p) (clock : t ≤ a)
    (residue : p % 2 ^ t = r) (contracts : (3 : Nat) ^ oddSteps t r + shortcutAffineIntercept r t ≤ 2 ^ t) :
    oddSteps t p < d ∧ DyadicTernaryRounded (a - t) (d - oddSteps t p) ((shortcut^[t]) p) := by
  obtain ⟨count, affine⟩ := shortcut_residue_affine_data residue
  exact rounded_ceiling_iterate_returns anchor above clock (by rwa [count, affine])

#print axioms rounded_ceiling_iterate_returns_at_gap
#print axioms rounded_ceiling_iterate_returns
#print axioms rounded_ceiling_residue_return

end CollatzResearch
