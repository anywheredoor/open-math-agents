import Mathlib

open Filter
open scoped BigOperators Topology

namespace BSD.MellinCMPointDifference

private def quadratic (a b c x : ℝ) : ℝ := a * x ^ 2 + b * x + c

theorem quadratic_second_difference (a b c x step : ℝ) :
    quadratic a b c (x + 2 * step) - 2 * quadratic a b c (x + step) +
      quadratic a b c x = 2 * a * step ^ 2 := by
  unfold quadratic
  ring

/-- The second difference extracts the leading coefficient even with a vanishing error. -/
theorem tendsto_second_difference (a b c start step : ℝ) (err : ℕ → ℝ)
    (he : Tendsto err atTop (𝓝 0)) :
    let f := fun n : ℕ => quadratic a b c (start + step * n) + err n
    Tendsto (fun n => f (n + 2) - 2 * f (n + 1) + f n) atTop
      (𝓝 (2 * a * step ^ 2)) := by
  dsimp only
  have h₁ := he.comp (tendsto_add_atTop_nat 1)
  have h₂ := he.comp (tendsto_add_atTop_nat 2)
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hz : Tendsto (fun n : ℕ => err (n + 2) - 2 * err (n + 1) + err n)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, sub_zero, add_zero] using
      (h₂.sub (htwo.mul h₁)).add he
  have hconstant : Tendsto (fun _ : ℕ => 2 * a * step ^ 2) atTop
      (𝓝 (2 * a * step ^ 2)) := tendsto_const_nhds
  have htotal := hconstant.add hz
  rw [add_zero] at htotal
  convert htotal using 1
  ext n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, quadratic]
  ring

theorem small_period_class_zero_iff {period x : ℝ} (hp : 0 < period)
    (hx : |x| < period) :
    (x : AddCircle period) = 0 ↔ x = 0 := by
  let _ : Fact (0 < period) := ⟨hp⟩
  have hcriterion (y : ℝ) (hy : 0 ≤ y) (hy' : y < period) :=
    AddCircle.coe_eq_zero_iff_of_mem_Ico (a := y) (p := period) ⟨hy, hy'⟩
  constructor
  · intro hz
    by_cases hn : 0 ≤ x
    · exact (hcriterion x hn (by rwa [abs_of_nonneg hn] at hx)).mp hz
    · have hneg : (-x : AddCircle period) = 0 := by
        simpa only [AddCircle.coe_neg, neg_zero] using congrArg Neg.neg hz
      have hzero := (hcriterion (-x) (by linarith) (by rwa [abs_of_neg (lt_of_not_ge hn)] at hx)).mp hneg
      linarith
  · rintro rfl
    exact AddCircle.coe_zero _

theorem modulation_discriminant (a b d : ℤ) :
    (-2 * d * b) ^ 2 - 4 * d ^ 2 * (b ^ 2 + 2 * a ^ 2) =
      -8 * (d * a) ^ 2 := by
  ring

theorem target_period_bound :
    (241 : ℚ) * 480000 / (2 * 100000 ^ 2) < 1 / 32 := by
  norm_num

theorem horizontal_discriminants (d q b : ℤ) :
    (-128 * d * q * b) ^ 2 -
        4 * (64 * d ^ 2 * q ^ 2) * (64 * b ^ 2 + 2 * q ^ 2) =
      4 * (-8 * (4 * d * q ^ 2) ^ 2) ∧
    (-64 * d * q * b) ^ 2 -
        4 * (d ^ 2 * q ^ 2) * (1024 * b ^ 2 + 32 * q ^ 2) =
      -8 * (4 * d * q ^ 2) ^ 2 := by
  constructor <;> ring

/-- The local lattice with generators (q, 0), (a, q) contains q² times the full lattice. -/
theorem horizontal_lattice_contains_square {R : Type*} [CommRing R] (q a x y : R) :
    (q * (q * x - a * y) + a * (q * y), q * (q * y)) = (q ^ 2 * x, q ^ 2 * y) := by
  congr 1 <;> ring

theorem horizontal_line_unit {R : Type*} [CommRing R] (q a b : R)
    (hq : q ^ 2 = 0) (hab : a * b = 1) :
    (q * b * a, q * b * q) = (q, 0) := by
  congr 1
  · rw [mul_assoc, mul_comm b a, hab, mul_one]
  · linear_combination b * hq

theorem horizontal_unit_product {R : Type*} [CommRing R] (q t u v : R)
    (hq : q ^ 2 = 0) :
    (1 + q * t * u) * (1 + q * t * v) = 1 + q * t * (u + v) := by
  linear_combination (t ^ 2 * u * v) * hq

theorem horizontal_prime_inert :
    (∀ x : ZMod 47, x ^ 2 ≠ -2) ∧ 47 % 4 = 3 ∧
      57715 % 47 ≠ 0 := by
  decide

/-- Linearization of inversion used in the complete sums modulo an even prime power. -/
theorem inverse_near_unit {R : Type*} [CommRing R] (u w h : R)
    (hunit : u * w = 1) (hsquare : h ^ 2 = 0) :
    (u + h) * (w - h * w ^ 2) = 1 := by
  linear_combination (1 - h * w) * hunit - w ^ 2 * hsquare

theorem cyclic_second_difference_trace_zero {G M : Type*} [AddGroup G] [Fintype G]
    [AddCommGroup M] (s : G) (point : G → M) :
    (∑ a : G, ((point (a + s) - point a) + (point (a + -s) - point a))) = 0 := by
  have hplus : (∑ a : G, point (a + s)) = ∑ a : G, point a :=
    Equiv.sum_comp (Equiv.addRight s) point
  have hminus : (∑ a : G, point (a + -s)) = ∑ a : G, point a :=
    Equiv.sum_comp (Equiv.addRight (-s)) point
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hplus, hminus]
  simp

private def tamePower (p : ℕ) [NeZero p] : ℕ → ZMod p × ZMod p
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := tamePower p n
    (a - 2 * b, a + b)

private def tameSlope (p : ℕ) [NeZero p] (n : ℕ) : Option (ZMod p) :=
  let (a, b) := tamePower p n
  if b = 0 then none else some (a * b ^ (p - 2))

private def tameWeight (p : ℕ) [NeZero p] (n : ℕ) : ℤ :=
  match tameSlope p n with
  | none => 0
  | some a => if a = 0 then 0 else if a ^ ((p - 1) / 2) = 1 then 1 else -1

theorem tame_local_orbit_at_five :
    (∀ j : Fin 6, tameSlope 5 j = (![none, some 1, some 2, some 0, some 3, some 4] :
      Fin 6 → Option (ZMod 5)) j ∧ tameWeight 5 j = (![0, 1, -1, 0, -1, 1] : Fin 6 → ℤ) j) ∧
      tameSlope 5 6 = none := by
  decide

theorem tame_local_orbit_at_seven :
    (∀ j : Fin 8, tameSlope 7 j =
      (![none, some 1, some 3, some 2, some 0, some 5, some 4, some 6] :
        Fin 8 → Option (ZMod 7)) j ∧
      tameWeight 7 j = (![0, 1, -1, 1, 0, -1, 1, -1] : Fin 8 → ℤ) j) ∧
      tameSlope 7 8 = none := by
  decide

theorem tame_filter_factorizations {R : Type*} [CommRing R] (x : R) :
    x - x ^ 2 - x ^ 4 + x ^ 5 = x * (1 - x) * (1 - x ^ 3) ∧
      x - x ^ 2 + x ^ 3 - x ^ 5 + x ^ 6 - x ^ 7 =
        x * (1 - x + x ^ 2) * (1 - x ^ 4) := by
  constructor <;> ring

theorem tame_filter_inverse_at_five {R : Type*} [CommRing R] (x : R)
    (h : x ^ 3 + 1 = 0) :
    (1 + x - x ^ 2) * (2 * x * (1 - x)) = 4 := by
  linear_combination (2 * x - 4) * h

theorem tame_filter_inverse_at_seven {R : Type*} [CommRing R] (x : R)
    (h : x ^ 4 + 1 = 0) :
    -(x + x ^ 2 + x ^ 3) * (2 * x * (1 - x + x ^ 2)) = 2 := by
  linear_combination (-2 * (x ^ 2 + 1)) * h

theorem horizontal_orbit_period_bounds :
    16 * 241 * 47 * 60000 ^ 2 * 2048 < (47 : ℕ) ^ 11 ∧
      81 * 60000 < (47 : ℕ) ^ 4 ∧
      4 * 241 * 60000 * 81 * 2048 < (2 : ℕ) ^ 81 := by
  decide

private abbrev splitRoots (p : ℕ) [NeZero p] :=
  {v : ZMod p // v ≠ 0 ∧ 1 + 32 * v ^ 2 = 0}

theorem local_cm_conductor_counts :
    Fintype.card (splitRoots 5) = 0 ∧ Fintype.card (splitRoots 7) = 0 ∧
      Fintype.card (splitRoots 17) = 2 ∧ Fintype.card (splitRoots 97) = 2 := by
  decide

theorem global_cm_conductor_counts :
    24 * 14 * 94 = 31584 ∧ 24 * 2 * 94 = 4512 ∧
      24 * 14 * 2 = 672 ∧ 24 * 2 * 2 = 96 := by
  decide

/-- The inert involution on the finite slopes reverses the quadratic weight. -/
theorem inert_involution_sign {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (hm : quadraticChar F (-2) = -1) :
    quadraticChar F (-2 * u ^ 2 / v) = -quadraticChar F v := by
  have hprod : quadraticChar F v⁻¹ * quadraticChar F v = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hv, map_one]
  have hinv : quadraticChar F v⁻¹ = quadraticChar F v := by
    rcases quadraticChar_dichotomy hv with h | h
    · rw [h, mul_one] at hprod
      exact hprod.trans h.symm
    · rw [h] at hprod ⊢
      linarith
  rw [div_eq_mul_inv, map_mul, map_mul, quadraticChar_sq_one' hu, hm, hinv]
  ring

end BSD.MellinCMPointDifference

#print axioms BSD.MellinCMPointDifference.quadratic_second_difference
#print axioms BSD.MellinCMPointDifference.tendsto_second_difference
#print axioms BSD.MellinCMPointDifference.small_period_class_zero_iff
#print axioms BSD.MellinCMPointDifference.modulation_discriminant
#print axioms BSD.MellinCMPointDifference.target_period_bound
#print axioms BSD.MellinCMPointDifference.horizontal_discriminants
#print axioms BSD.MellinCMPointDifference.horizontal_lattice_contains_square
#print axioms BSD.MellinCMPointDifference.horizontal_line_unit
#print axioms BSD.MellinCMPointDifference.horizontal_unit_product
#print axioms BSD.MellinCMPointDifference.horizontal_prime_inert
#print axioms BSD.MellinCMPointDifference.inverse_near_unit
#print axioms BSD.MellinCMPointDifference.cyclic_second_difference_trace_zero
#print axioms BSD.MellinCMPointDifference.tame_local_orbit_at_five
#print axioms BSD.MellinCMPointDifference.tame_local_orbit_at_seven
#print axioms BSD.MellinCMPointDifference.tame_filter_factorizations
#print axioms BSD.MellinCMPointDifference.tame_filter_inverse_at_five
#print axioms BSD.MellinCMPointDifference.tame_filter_inverse_at_seven
#print axioms BSD.MellinCMPointDifference.horizontal_orbit_period_bounds
#print axioms BSD.MellinCMPointDifference.local_cm_conductor_counts
#print axioms BSD.MellinCMPointDifference.global_cm_conductor_counts
#print axioms BSD.MellinCMPointDifference.inert_involution_sign
