import Mathlib

/-! Fourth-difference bounds for integer tests of the Mazur–Tate augmentation
congruences in the rational BSD calculation. -/

namespace BSD.MazurTateIntegralWeights

open Function

def forwardDifference {R : Type*} [Sub R] (w : ℕ → R) (n : ℕ) : R :=
  w (n + 1) - w n

theorem fourthDifference_formula {R : Type*} [Ring R] (w : ℕ → R) (n : ℕ) :
    (forwardDifference^[4] w) n =
      w (n + 4) - 4 * w (n + 3) + 6 * w (n + 2) - 4 * w (n + 1) + w n := by
  change forwardDifference (forwardDifference (forwardDifference (forwardDifference w))) n = _
  simp only [forwardDifference]
  noncomm_ring

private theorem difference_periodic {w : ℕ → ℤ} {m : ℕ} (hp : Function.Periodic w m) :
    Function.Periodic (forwardDifference w) m := by
  intro n
  rw [forwardDifference, forwardDifference, show n + m + 1 = n + 1 + m by omega, hp, hp]

private theorem constant_of_difference_zero {w : ℕ → ℤ} (h : forwardDifference w = 0) :
    ∀ n, w n = w 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : w (n + 1) - w n = 0 := congrFun h n
    exact (sub_eq_zero.mp hn).trans ih

private theorem periodic_constant_of_constant_difference {w : ℕ → ℤ} {m : ℕ} (hm : 0 < m)
    (hper : Function.Periodic w m) (hc : ∀ n, forwardDifference w n = forwardDifference w 0) :
    ∀ n, w n = w 0 := by
  let c := forwardDifference w 0
  have hrec (n : ℕ) : w n = w 0 + (n : ℤ) * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : w (n + 1) - w n = c := hc n
      rw [Nat.cast_succ]
      change w (n + 1) = _
      linarith only [hn, ih]
  have hclose : w m = w 0 := by simpa only [zero_add] using hper 0
  have hmul : (m : ℤ) * c = 0 := by linarith only [hrec m, hclose]
  have hnz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc0 : c = 0 := (mul_eq_zero.mp hmul).resolve_left hnz
  intro n
  simp [hrec n, hc0]

theorem periodic_constant_of_iterated_difference_zero {m : ℕ} (hm : 0 < m) (k : ℕ)
    {w : ℕ → ℤ} (hp : Function.Periodic w m) (hz : forwardDifference^[k + 1] w = 0) :
    ∀ n, w n = w 0 := by
  induction k generalizing w with
  | zero => exact constant_of_difference_zero (by simpa using hz)
  | succ k ih =>
    have hz' : forwardDifference^[k + 1] (forwardDifference w) = 0 := by
      simpa only [Function.iterate_succ_apply] using hz
    exact periodic_constant_of_constant_difference hm hp (ih (difference_periodic hp) hz')

/-- A bounded integral lift has a fourth difference at most eight times the
width of its values. The equal positive and negative coefficient totals
give the factor eight instead of sixteen. -/
theorem fourthDifference_abs_le {w : ℕ → ℤ} {L U : ℤ}
    (hL : ∀ n, L ≤ w n) (hU : ∀ n, w n ≤ U) (n : ℕ) :
    |(forwardDifference^[4] w) n| ≤ 8 * (U - L) := by
  rw [fourthDifference_formula, abs_le]
  constructor
  · linarith only [hL (n + 4), hU (n + 3), hL (n + 2), hU (n + 1), hL n]
  · linarith only [hU (n + 4), hL (n + 3), hU (n + 2), hL (n + 1), hU n]

/-- An integral test on a cyclic group with fourth differences divisible
by its order is constant if it is uniformly bounded in a narrow interval. -/
theorem constant_of_fourth_congruences_and_small_width {m : ℕ} (hm : 0 < m)
    {w : ℕ → ℤ} {L U : ℤ} (hp : Function.Periodic w m)
    (hL : ∀ n, L ≤ w n) (hU : ∀ n, w n ≤ U) (hwidth : 8 * (U - L) < m)
    (hdiv : ∀ n, (m : ℤ) ∣ (forwardDifference^[4] w) n) : ∀ n, w n = w 0 := by
  have hz : forwardDifference^[4] w = 0 := by
    funext n
    change (forwardDifference^[4] w) n = 0
    by_contra! hne
    have hpositive : 0 < |(forwardDifference^[4] w) n| := abs_pos.mpr hne
    have hdvd := (dvd_abs _ _).mpr (hdiv n)
    exact (not_le_of_gt (lt_of_le_of_lt (fourthDifference_abs_le hL hU n) hwidth))
      (Int.le_of_dvd hpositive hdvd)
  exact periodic_constant_of_iterated_difference_zero hm 3 hp hz

/-- In a ring where six is invertible this gives ordinary cubic polynomial
interpolation of all weights annihilated by fourth differences. The scaled
form works over other rings as well. -/
theorem scaled_cubic_of_fourthDifference_zero {R : Type*} [CommRing R] {w : ℕ → R}
    (h : ∀ n, (forwardDifference^[4] w) n = 0) :
    ∃ a b c d : R, ∀ n : ℕ,
      6 * w n = a + b * (n : R) + c * (n : R) ^ 2 + d * (n : R) ^ 3 := by
  let b := w 1 - w 0
  let c := w 2 - 2 * w 1 + w 0
  let d := w 3 - 3 * w 2 + 3 * w 1 - w 0
  let P (n : ℕ) : R := 6 * w 0 + (6 * b - 3 * c + 2 * d) * (n : R) +
    (3 * c - 3 * d) * (n : R) ^ 2 + d * (n : R) ^ 3
  refine ⟨6 * w 0, 6 * b - 3 * c + 2 * d, 3 * c - 3 * d, d, ?_⟩
  change ∀ n : ℕ, 6 * w n = P n
  have hP (n : ℕ) : (forwardDifference^[4] P) n = 0 := by
    rw [fourthDifference_formula]
    simp only [P, Nat.cast_add, Nat.cast_ofNat]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> simp only [P, b, c, d, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] <;> ring
    let k := n - 4
    have hnk : k + 4 = n := by dsimp [k]; omega
    have h₀ := ih k (by omega)
    have h₁ := ih (k + 1) (by omega)
    have h₂ := ih (k + 2) (by omega)
    have h₃ := ih (k + 3) (by omega)
    rw [← hnk]
    have hw := h k
    have hpoly := hP k
    rw [fourthDifference_formula] at hw hpoly
    linear_combination 6 * hw - hpoly + 4 * h₃ - 6 * h₂ + 4 * h₁ - h₀

/-- The remainder in a cubic digit lift is divisible by the square of
the step, as used in the unit-derivative lift modulo powers of 13. -/
theorem cubic_digit_lift (a b c d x step : ℤ) :
    (a + b * (x + step) + c * (x + step) ^ 2 + d * (x + step) ^ 3) -
      (a + b * x + c * x ^ 2 + d * x ^ 3) - step * (b + 2 * c * x + 3 * d * x ^ 2) =
        step ^ 2 * (c + 3 * d * x + d * step) := by
  ring

/-- The first and third residues are linked when the quadratic coefficient
of the cyclic relation is divisible by the modulus but its cubic is not.
This is the triangular lattice computation needed at the prime 3. -/
theorem triangular_lattice_iff {m q c S₁ S₂ S₃ : ℤ} (hq : m ∣ q) :
    (∃ x y z : ℤ, S₁ = m * x ∧ S₂ = q * x + m * y ∧ S₃ = c * x + q * y + m * z) ↔
      ∃ x : ℤ, S₁ = m * x ∧ (m ∣ S₂) ∧ m ∣ S₃ - c * x := by
  obtain ⟨k, hk⟩ := hq
  constructor
  · rintro ⟨x, y, z, h₁, h₂, h₃⟩
    refine ⟨x, h₁, ⟨k * x + y, ?_⟩, ⟨k * y + z, ?_⟩⟩
    · rw [h₂, hk]
      ring
    · rw [h₃, hk]
      ring
  · rintro ⟨x, h₁, ⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨x, u - k * x, v - k * (u - k * x), h₁, ?_, ?_⟩
    · rw [hu, hk]
      ring
    · rw [show S₃ = c * x + m * v by linarith only [hv], hk]
      ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- After translating the input of a cubic to remove its quadratic term,
no nonconstant residue polynomial modulo 13 fits into six consecutive
residue positions. Exact finite enumeration checks all remaining cases. -/
theorem depressed_cubic_mod_thirteen_hits_outside_arc :
    ∀ a b c : Fin 13, (a.val ≠ 0 ∨ b.val ≠ 0) →
      ∃ x : Fin 13, 6 ≤ (a.val * x.val ^ 3 + b.val * x.val + c.val) % 13 := by
  decide

theorem cubic_mod_thirteen_sharp_example :
    ∀ x : Fin 13, (2 * x.val ^ 3 + 3) % 13 ≤ 6 := by
  decide

/-- Normalizing the projected raw Hecke recurrence at 13 by the conductor
gives geometric decay in two-step blocks. -/
theorem normalized_hecke_block_bound {s : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h₀ : |s 0| ≤ B) (h₁ : |s 1| ≤ B)
    (h : ∀ n, s (n + 2) = -(6 / 13 : ℝ) * s (n + 1) - (1 / 13 : ℝ) * s n) :
    ∀ k, |s (2 * k)| ≤ B * (7 / 13 : ℝ) ^ k ∧
      |s (2 * k + 1)| ≤ B * (7 / 13 : ℝ) ^ k := by
  have hstep (n : ℕ) {C : ℝ} (ha : |s n| ≤ C) (hb : |s (n + 1)| ≤ C) :
      |s (n + 2)| ≤ (7 / 13 : ℝ) * C := by
    rw [h n]
    have htriangle := abs_sub (-(6 / 13 : ℝ) * s (n + 1)) ((1 / 13 : ℝ) * s n)
    rw [abs_mul, abs_mul, abs_of_neg (by norm_num : -(6 / 13 : ℝ) < 0),
      abs_of_nonneg (by norm_num : 0 ≤ (1 / 13 : ℝ))] at htriangle
    linarith only [htriangle, ha, hb]
  intro k
  induction k with
  | zero => simpa using And.intro h₀ h₁
  | succ k ih =>
    let C := B * (7 / 13 : ℝ) ^ k
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hab : |s (2 * k + 2)| ≤ (7 / 13 : ℝ) * C := hstep (2 * k) ih.1 ih.2
    have hnext : |s ((2 * k + 1) + 2)| ≤ (7 / 13 : ℝ) * C := by
      apply hstep (2 * k + 1) ih.2
      exact hab.trans (mul_le_of_le_one_left hC (by norm_num))
    have hfactor : (7 / 13 : ℝ) * C = B * (7 / 13 : ℝ) ^ (k + 1) := by
      dsimp [C]
      rw [pow_succ]
      ring
    rw [hfactor] at hab hnext
    constructor
    · rwa [show 2 * (k + 1) = 2 * k + 2 by omega]
    · rwa [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]

end BSD.MazurTateIntegralWeights

#print axioms BSD.MazurTateIntegralWeights.fourthDifference_abs_le
#print axioms BSD.MazurTateIntegralWeights.constant_of_fourth_congruences_and_small_width
#print axioms BSD.MazurTateIntegralWeights.scaled_cubic_of_fourthDifference_zero
#print axioms BSD.MazurTateIntegralWeights.cubic_digit_lift
#print axioms BSD.MazurTateIntegralWeights.triangular_lattice_iff
#print axioms BSD.MazurTateIntegralWeights.depressed_cubic_mod_thirteen_hits_outside_arc
#print axioms BSD.MazurTateIntegralWeights.cubic_mod_thirteen_sharp_example
#print axioms BSD.MazurTateIntegralWeights.normalized_hecke_block_bound
