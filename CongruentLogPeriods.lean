import Mathlib

open scoped BigOperators

namespace BSD.CongruentLogPeriods

/-- The coefficient of degree n + 1 in the square of the logarithm series. -/
theorem logarithm_square_coefficient (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℚ) / ((↑(k + 1) : ℚ) * ↑(n - k))) =
      2 / (↑(n + 1) : ℚ) * ∑ k ∈ Finset.range n, (1 : ℚ) / ↑(k + 1) := by
  have hreflection :
      (∑ k ∈ Finset.range n, (1 : ℚ) / ↑(n - k)) =
        ∑ k ∈ Finset.range n, (1 : ℚ) / ↑(k + 1) := by
    calc
      _ = ∑ k ∈ Finset.range n, (1 : ℚ) / ↑(n - 1 - k + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show n - k = n - 1 - k + 1 by omega]
      _ = _ := Finset.sum_range_reflect (fun k : ℕ ↦ (1 : ℚ) / ↑(k + 1)) n
  calc
    _ = ∑ k ∈ Finset.range n, (1 / (↑(n + 1) : ℚ)) *
        ((1 : ℚ) / ↑(k + 1) + 1 / ↑(n - k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have ha : (↑(k + 1) : ℚ) ≠ 0 := by positivity
      have hb : (↑(n - k) : ℚ) ≠ 0 := by
        exact_mod_cast (show n - k ≠ 0 by omega)
      have hc : (↑(n + 1) : ℚ) ≠ 0 := by positivity
      have hab : (↑(k + 1) : ℚ) + ↑(n - k) = ↑(n + 1) := by
        exact_mod_cast (show (k + 1) + (n - k) = n + 1 by omega)
      field_simp
      linear_combination -hab
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hreflection]
      ring

theorem three_torsion_y_fourth (x y : ℂ)
    (h₁ : y ^ 2 = 4 * x ^ 3 - 4 * x)
    (h₂ : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0) :
    y ^ 4 = (64 / 3) * x ^ 2 := by
  calc
    y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ = (4 * x ^ 3 - 4 * x) ^ 2 := by rw [h₁]
    _ = (64 / 3) * x ^ 2 := by
      linear_combination (16 / 3 : ℂ) * x ^ 2 * h₂

theorem two_torsion_y_translation_norm (x y : ℂ)
    (h : y ^ 2 = 4 * x ^ 3 - 4 * x)
    (h₀ : x ≠ 0) (hsub : x - 1 ≠ 0) (hadd : x + 1 ≠ 0) :
    y * (y / x ^ 2) * (-2 * y / (x - 1) ^ 2) * (-2 * y / (x + 1) ^ 2) = 64 := by
  have hy : y ^ 2 = 4 * x * (x - 1) * (x + 1) := by
    linear_combination h
  field_simp
  linear_combination (4 * (y ^ 2 + 4 * x * (x - 1) * (x + 1))) * hy

private def gaussianMultiply
    (a b : ZMod 692580 × ZMod 692580) : ZMod 692580 × ZMod 692580 :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def gaussianPower96 (a : ZMod 692580 × ZMod 692580) :
    ZMod 692580 × ZMod 692580 :=
  let a2 := gaussianMultiply a a
  let a4 := gaussianMultiply a2 a2
  let a8 := gaussianMultiply a4 a4
  let a16 := gaussianMultiply a8 a8
  let a32 := gaussianMultiply a16 a16
  let a64 := gaussianMultiply a32 a32
  gaussianMultiply a32 a64

theorem ordinary_step_fixes_torsion :
    gaussianPower96 (3, -2) = (1, 0) ∧ gaussianPower96 (5, -2) = (1, 0) := by
  decide

theorem height_pencils_on_each_cm_axis :
    (5 + 11 + 12 : ZMod 13) = 2 ∧ (20 + 10 + 7 : ZMod 29) = 8 := by
  decide

theorem progression_newton_integrand {R : Type*} [CommRing R] (x : R) (h m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R) * x ^ (h * j)) =
      (1 - x ^ h) ^ m := by
  rw [sub_eq_add_neg, add_comm (1 : R) (-(x ^ h)), add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul, neg_pow, one_pow, mul_one]
  ring

theorem factorial_valuation_gap {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (m : ℕ) :
    m ≤ 2 * (m - padicValNat p m.factorial) := by
  by_cases hm : m = 0
  · simp [hm]
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hm
  have htwo : 2 * padicValNat p m.factorial ≤ (p - 1) * padicValNat p m.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem resolvent_term {F : Type*} [Field F] (x z : F) (hz : 1 - z ≠ 0)
    (hden : (1 - z) * x + z ≠ 0) :
    x / ((1 - z) * x + z) - 1 / (1 - z) =
      -z / ((1 - z) * ((1 - z) * x + z)) := by
  generalize heq : (1 - z) * x + z = denom at hden ⊢
  field_simp [hz, hden]
  subst denom
  ring

theorem logarithmic_resolvent_monomial (m : ℕ) :
    (1 / (↑(m + 1) : ℚ)) * (∑ j ∈ Finset.range (m + 1), 1 / (↑(j + 1) : ℚ)) -
      1 / (↑(m + 1) : ℚ) ^ 2 =
      (1 / (↑(m + 1) : ℚ)) * ∑ j ∈ Finset.range m, 1 / (↑(j + 1) : ℚ) := by
  rw [Finset.sum_range_succ, mul_add]
  have hn : (↑(m + 1) : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem gaussian_character_projection (a : ℂ) :
    (1 - Complex.I) / 2 * a + (1 + Complex.I) / 2 * a = a ∧
      (1 - Complex.I) / 2 * (Complex.I * a) +
        (1 + Complex.I) / 2 * (-(Complex.I * a)) = a := by
  constructor
  · ring
  · linear_combination -a * Complex.I_mul_I

theorem gaussian_projection_normalization :
    (1 - Complex.I) * ((1 + Complex.I) / 2) = 1 := by
  linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I

theorem primitive_trace_of_second_jet {R : Type*} [CommRing R]
    (u logNorm a₀ a₁ a₂ : R) (n : ℕ) (h₀ : a₀ = 0) (h₁ : a₁ = 0) :
    u ^ (n + 1) * (a₂ + 2 * (↑(n + 1) * logNorm) * a₁ + (↑(n + 1) * logNorm) ^ 2 * a₀) -
      u ^ n * (a₂ + 2 * (↑n * logNorm) * a₁ + (↑n * logNorm) ^ 2 * a₀) =
      u ^ n * (u - 1) * a₂ := by
  simp [h₀, h₁, pow_succ]
  ring

theorem three_torsion_quadratic_field_residues :
    (∀ a : ZMod 13, a ^ 2 ≠ 173145) ∧ (∀ a : ZMod 29, a ^ 2 ≠ 173145) := by
  decide

theorem three_torsion_unit_euler_factors :
    (1 - (7 : ZMod 13)⁻¹ = 12) ∧ (1 + (19 : ZMod 29)⁻¹ = 27) := by
  constructor
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    have h : (7 : ZMod 13) ≠ 0 := by decide
    field_simp [h]
    decide
  · let : Fact (Nat.Prime 29) := ⟨by decide⟩
    have h : (19 : ZMod 29) ≠ 0 := by decide
    field_simp [h]
    decide

theorem ordinary_etale_frobenius_generators :
    ((32 : ZMod 169) ^ 2 - 6 * 32 + 13 = 0 ∧ (32 : ZMod 169) ^ 12 = 27) ∧
      ((77 : ZMod 841) ^ 2 + 10 * 77 + 29 = 0 ∧ (77 : ZMod 841) ^ 28 = 639) := by
  decide

theorem ordinary_log_norm_of_three_is_primitive :
    (9 : ZMod 169) ^ 12 = 40 ∧ (9 : ZMod 841) ^ 28 = 30 := by
  decide

theorem cm_eight_torsion_base_coordinates :
    (1 - Complex.I) ^ 2 = Complex.I ^ 3 - Complex.I ∧
      (-(1 + Complex.I)) ^ 2 - 2 * Complex.I = 0 ∧
        (-(1 + Complex.I)) * Complex.I - (1 - Complex.I) = 0 := by
  constructor
  · linear_combination (1 - Complex.I) * Complex.I_mul_I
  constructor
  · linear_combination Complex.I_mul_I
  · linear_combination -Complex.I_mul_I

theorem balanced_square_fourth_difference (h : ℤ) :
    h ^ 2 - 4 * (h + 1 - (2 * h + 1)) ^ 2 + 6 * (h + 2 - (2 * h + 1)) ^ 2 -
      4 * (h + 3 - (2 * h + 1)) ^ 2 + (h + 4 - (2 * h + 1)) ^ 2 = -(2 * h + 1) := by
  ring

theorem primitive_first_moment_projection {G H : Type*} [Fintype G] [DecidableEq G]
    [DecidableEq H] (reduce : G → H) (coefficient : G → ℂ) (label : G) (p : ℂ) :
    (∑ g, coefficient g * (p * (if g = label then 1 else 0) -
      (if reduce g = reduce label then 1 else 0))) =
      p * coefficient label - ∑ g, if reduce g = reduce label then coefficient g else 0 := by
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_comm]

theorem bad_prime_ratio_principal_generators :
    ((99 : ZMod 169) ^ 2 + 1 = 0 ∧ (99 : ZMod 13) = 8 ∧
      (4 + (99 : ZMod 169)) * 42 = 2 + 99 ∧ (42 : ZMod 169) ^ 12 = 92) ∧
    ((800 : ZMod 841) ^ 2 + 1 = 0 ∧ (800 : ZMod 29) = 17 ∧
      (4 + (800 : ZMod 841)) * 342 = 2 + 800 ∧ (342 : ZMod 841) ^ 28 = 523) := by
  decide

theorem rational_bad_prime_ratio_principal_generators :
    ((41 : ZMod 169) * 66 = 2 ∧ (66 : ZMod 169) ^ 12 = 105) ∧
    ((41 : ZMod 841) * 759 = 2 ∧ (759 : ZMod 841) ^ 28 = 30) := by
  decide

theorem rank_two_reweight_quartic_residues :
    ((4 : ZMod 13) * (-((5 : ZMod 13) ^ 2) * (2 : ZMod 13)⁻¹) *
      (4 - 3 * (13 * (19 : ZMod 13)⁻¹)) = 8) ∧
    ((26 : ZMod 29) * (-((28 : ZMod 29) ^ 2) * (2 : ZMod 29)⁻¹) *
      (4 - 3 * (13 * (19 : ZMod 29)⁻¹)) = 22) := by
  rw [ZMod.inv_eq_of_mul_eq_one 13 2 7 (by decide),
    ZMod.inv_eq_of_mul_eq_one 13 19 11 (by decide),
    ZMod.inv_eq_of_mul_eq_one 29 2 15 (by decide),
    ZMod.inv_eq_of_mul_eq_one 29 19 26 (by decide)]
  decide

theorem rank_two_integer_reweight_quartic_residues :
    ((4 : ZMod 13) * (-11) * ((109 : ZMod 13) * 5) ^ 2 = 8) ∧
    ((26 : ZMod 29) * (-11) * ((109 : ZMod 29) * 28) ^ 2 = 22) := by
  decide

theorem cyclotomic_integer_reweight_norm {K : Type*} [Field K] [Algebra ℚ K]
    {p m : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p ^ (m + 1)} ℚ K]
    {x : K} (hx : IsPrimitiveRoot x (p ^ (m + 1))) (hodd : Odd p)
    (hfirst : Nat.Coprime 109 (p ^ (m + 1))) (hsecond : Nat.Coprime 11 (p ^ (m + 1))) :
    Algebra.norm ℚ ((x ^ 109 - 1) * ((x⁻¹) ^ 109 - 1) *
      ((x⁻¹) ^ 5 * ((x ^ 11 - 1) / (x - 1)))) = (p : ℚ) ^ 2 := by
  have horder : Odd (p ^ (m + 1)) := hodd.pow
  have hpositive : 0 < p ^ (m + 1) := Nat.pow_pos hp.out.pos
  have hnorm (z : K) (hz : IsPrimitiveRoot z (p ^ (m + 1))) :
      Algebra.norm ℚ (z - 1) = (p : ℚ) := by
    have hne : p ^ (m + 1) ≠ 2 := by
      intro heq
      exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ horder)
    simpa using hz.norm_pow_sub_one_of_prime_pow_ne_two (K := ℚ) (s := 0)
      (Polynomial.cyclotomic.irreducible_rat hpositive) (Nat.zero_le m) (by simpa using hne)
  have hunit : Algebra.norm ℚ x⁻¹ = 1 := by
    apply horder.pow_injective
    change (Algebra.norm ℚ x⁻¹) ^ (p ^ (m + 1)) = (1 : ℚ) ^ (p ^ (m + 1))
    rw [one_pow, ← map_pow, hx.inv.pow_eq_one, map_one]
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hxne : x - 1 ≠ 0 :=
    sub_ne_zero.mpr (hx.ne_one (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)))
  have hquotient : Algebra.norm ℚ ((x ^ 11 - 1) / (x - 1)) = 1 := by
    apply mul_right_cancel₀ hpne
    rw [one_mul, ← hnorm x hx, ← map_mul, div_mul_cancel₀ _ hxne,
      hnorm _ (hx.pow_of_coprime 11 hsecond)]
    exact (hnorm x hx).symm
  rw [map_mul, map_mul, map_mul, map_pow, hunit, one_pow, hquotient,
    hnorm _ (hx.pow_of_coprime 109 hfirst), hnorm _ (hx.inv.pow_of_coprime 109 hfirst)]
  simp [pow_two]

end BSD.CongruentLogPeriods

#print axioms BSD.CongruentLogPeriods.logarithm_square_coefficient
#print axioms BSD.CongruentLogPeriods.three_torsion_y_fourth
#print axioms BSD.CongruentLogPeriods.two_torsion_y_translation_norm
#print axioms BSD.CongruentLogPeriods.ordinary_step_fixes_torsion
#print axioms BSD.CongruentLogPeriods.height_pencils_on_each_cm_axis
#print axioms BSD.CongruentLogPeriods.progression_newton_integrand
#print axioms BSD.CongruentLogPeriods.factorial_valuation_gap
#print axioms BSD.CongruentLogPeriods.resolvent_term
#print axioms BSD.CongruentLogPeriods.logarithmic_resolvent_monomial
#print axioms BSD.CongruentLogPeriods.gaussian_character_projection
#print axioms BSD.CongruentLogPeriods.gaussian_projection_normalization
#print axioms BSD.CongruentLogPeriods.primitive_trace_of_second_jet
#print axioms BSD.CongruentLogPeriods.three_torsion_quadratic_field_residues
#print axioms BSD.CongruentLogPeriods.three_torsion_unit_euler_factors
#print axioms BSD.CongruentLogPeriods.ordinary_etale_frobenius_generators
#print axioms BSD.CongruentLogPeriods.ordinary_log_norm_of_three_is_primitive
#print axioms BSD.CongruentLogPeriods.cm_eight_torsion_base_coordinates
#print axioms BSD.CongruentLogPeriods.balanced_square_fourth_difference
#print axioms BSD.CongruentLogPeriods.primitive_first_moment_projection
#print axioms BSD.CongruentLogPeriods.bad_prime_ratio_principal_generators
#print axioms BSD.CongruentLogPeriods.rational_bad_prime_ratio_principal_generators
#print axioms BSD.CongruentLogPeriods.rank_two_reweight_quartic_residues
#print axioms BSD.CongruentLogPeriods.rank_two_integer_reweight_quartic_residues
#print axioms BSD.CongruentLogPeriods.cyclotomic_integer_reweight_norm
