import Mathlib

namespace BSD.CongruentToroidalJet

theorem relative_norm (a b : ℤ) :
    Matrix.det (!![a, 3 * b; b, a] : Matrix (Fin 2) (Fin 2) ℤ) = a ^ 2 - 3 * b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

theorem relative_archimedean_coordinates {R : Type*} [CommRing R] (a b x y t : R)
    (ht : t ^ 2 = 3) :
    (a * x + b * y) * t + (3 * b * x + a * y) = (x * t + y) * (a + b * t) ∧
      -(a * x + b * y) * t + (3 * b * x + a * y) = (-x * t + y) * (a - b * t) := by
  constructor <;> linear_combination (-b * x) * ht

theorem relative_integral_basis_norm {R : Type*} [CommRing R] (x y i z₁ z₂ : R)
    (hadd : z₁ + z₂ = i) (hmul : z₁ * z₂ = -1) :
    (x + y * z₁) * (x + y * z₂) = x ^ 2 + i * x * y - y ^ 2 := by
  linear_combination (x * y) * hadd + y ^ 2 * hmul

theorem split_prime_norm :
    (3 : ℂ) ^ 2 + Complex.I * 3 * (1 + Complex.I) - (1 + Complex.I) ^ 2 =
      6 + Complex.I := by
  linear_combination 2 * Complex.I_sq

theorem split_prime_squared_embedding_data {R : Type*} [CommRing R] (t : R)
    (ht : t ^ 2 = 3) :
    (8 + 3 * t) * (8 - 3 * t) = 37 ∧
      (8 + 3 * t) ^ 2 + (8 - 3 * t) ^ 2 = 182 := by
  constructor
  · linear_combination -9 * ht
  · linear_combination 18 * ht

theorem split_prime_trace_not_integral (z : ℤ) : 37 * z ≠ 182 := by
  omega

theorem relative_norm_of_difference {K : Type*} [Field K] (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a - b) * (a⁻¹ - b⁻¹) = 2 - a / b - b / a := by
  field_simp
  ring

theorem split_prime_strip_margin :
    2 * Real.log (2 + Real.sqrt 3) * Real.log 37 < Real.pi ^ 2 := by
  have hsqrt : Real.sqrt (3 : ℝ) < 7 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hunit : (15 / 4 : ℝ) < Real.exp (4 / 3) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hprime : (37 : ℝ) < Real.exp (11 / 3) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hlogUnit : Real.log (2 + Real.sqrt 3) < 4 / 3 :=
    (Real.log_lt_iff_lt_exp (by positivity)).2 (lt_trans (by linarith) hunit)
  have hlogPrime : Real.log 37 < 11 / 3 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 hprime
  have hlogUnitNonneg : 0 ≤ Real.log (2 + Real.sqrt 3) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (3 : ℝ)])
  have hlogPrimeNonneg : 0 ≤ Real.log 37 := Real.log_nonneg (by norm_num)
  have hprod : 2 * Real.log (2 + Real.sqrt 3) * Real.log 37 ≤ 2 * (4 / 3 : ℝ) * (11 / 3) := by
    gcongr
  exact lt_of_le_of_lt hprod (by nlinarith [Real.pi_gt_d20, Real.pi_pos])

theorem relative_unit_matrix_determinant :
    Matrix.det (!![2 - Complex.I, 2; 2, 2 + Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [Matrix.det_fin_two]
  simp
  linear_combination -Complex.I_sq

theorem cyclotomic_different_norm (t : ℂ) (ht : t ^ 2 = 3) :
    (-t + 3 * Complex.I) * (t + 3 * Complex.I) = -12 := by
  linear_combination -ht + 9 * Complex.I_sq

theorem poisson_conductor_constant (d : ℂ) :
    (((1 + Complex.I) ^ 3 * d) ^ 2) * (-12) = 4 * Complex.I * (24 * d ^ 2) := by
  have h : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    linear_combination Complex.I_sq
  calc
    _ = ((1 + Complex.I) ^ 2) ^ 3 * d ^ 2 * (-12) := by ring
    _ = _ := by
      rw [h]
      linear_combination (-96 * Complex.I * d ^ 2) * Complex.I_sq

theorem poisson_covolume (d : ℚ) :
    3 * (8 * d ^ 2) ^ 2 = (24 * d ^ 2) ^ 2 / 3 := by
  ring

private def gaussianMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def dyadicRep (j : Fin 8) : ℤ × ℤ := (j.val / 4, j.val % 4)

private def inversePrimaryUnit (q : ℤ × ℤ) : ℤ × ℤ :=
  if (q.1 - q.2) % 2 = 0 then (0, 0)
  else if q.1 % 2 = 1 then
    if (q.1 + q.2) % 4 = 1 then (1, 0) else (-1, 0)
  else if (q.1 - q.2) % 4 = 1 then (0, -1) else (0, 1)

private def fourthRoot (j : ℤ) : ℤ × ℤ :=
  if j % 4 = 0 then (1, 0) else if j % 4 = 1 then (0, 1)
  else if j % 4 = 2 then (-1, 0) else (0, -1)

private def dyadicGaussTerm (j k : Fin 8) : ℤ × ℤ :=
  let x := dyadicRep j
  let y := dyadicRep k
  let norm := gaussianMul x x + gaussianMul (0, 1) (gaussianMul x y) - gaussianMul y y
  gaussianMul (inversePrimaryUnit norm) (fourthRoot (-(x.1 + x.2)))

theorem dyadic_representatives_distinct :
    ∀ j k : Fin 8,
      let (a, b) := dyadicRep j - dyadicRep k
      (b - a) % 4 = 0 ∧ (a + b) % 4 = 0 → j = k := by
  decide

theorem dyadic_gauss_sum :
    (∑ j : Fin 8, ∑ k : Fin 8, dyadicGaussTerm j k) = (0, -8) := by
  decide

private def rowValue {K : Type*} [Field K] (x u : K × K) : K :=
  x.1 * u.1 + x.2 * u.2

private def rationalPair {K : Type*} [Field K] (x u v : K × K) : K :=
  (u.1 * v.2 - u.2 * v.1) / (rowValue x u * rowValue x v)

theorem rational_cocycle_telescopes {K : Type*} [Field K] (x u v w : K × K)
    (hu : rowValue x u ≠ 0) (hv : rowValue x v ≠ 0) (hw : rowValue x w ≠ 0) :
    rationalPair x u v + rationalPair x v w = rationalPair x u w := by
  unfold rationalPair
  field_simp
  unfold rowValue
  ring

theorem unit_indices : 12 * (2 * 144) = 3456 ∧ 12 * (2 * 132) = 3168 := by
  decide

theorem companion_arithmetic :
    3 * 57715 = 173145 ∧ 448 - (320 : ℤ) = 128 ∧
      3 * 299 = 897 ∧ 16 - (48 : ℤ) = -32 ∧
      (-4 : ℤ) * 12 * (-3) = 144 ∧ 144 = 16 * 9 := by
  decide

theorem hecke_parameter_difference :
    ((-3 : ℂ) + 2 * Complex.I) - ((-3 : ℂ) - 2 * Complex.I) = 4 * Complex.I := by
  ring

/-- The logarithmic derivative of the Hecke eigenvalue gives a four-step chain. -/
theorem hecke_chain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (d₀ d₁ d₂ d₃ : V) (a b c : K)
    (h₀ : N d₀ = 0) (h₁ : N d₁ = a • d₀)
    (h₂ : N d₂ = a • d₁ + b • d₀) (h₃ : N d₃ = a • d₂ + b • d₁ + c • d₀) :
    N (N d₂) = a ^ 2 • d₀ ∧ N (N (N d₃)) = a ^ 3 • d₀ := by
  constructor
  · rw [h₂, map_add, map_smul, map_smul, h₁, h₀]
    simp [smul_smul, pow_two]
  · simp [h₀, h₁, h₂, h₃, smul_smul, pow_succ, mul_assoc]

private def relativeUnitPower (m : ℕ) [NeZero m] : ℕ → ZMod m × ZMod m
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := relativeUnitPower m n
    (2 * a + 3 * b, a + 2 * b)

theorem relative_unit_at_target_modulus :
    relativeUnitPower 4 4 = (1, 0) ∧ relativeUnitPower 5 3 = (1, 0) ∧
      relativeUnitPower 7 8 = (1, 0) ∧ relativeUnitPower 17 18 = (1, 0) ∧
      relativeUnitPower 97 16 = (1, 0) ∧
      Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 4 3) 8) 18) 16 = 144 := by
  decide

theorem relative_unit_at_control_modulus :
    relativeUnitPower 4 4 = (1, 0) ∧ relativeUnitPower 13 12 = (1, 0) ∧
      relativeUnitPower 23 11 = (1, 0) ∧ Nat.lcm (Nat.lcm 4 12) 11 = 132 := by
  decide

/-- Two surviving periods in the chain are independent as functions of right translates. -/
theorem independent_period_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (x y : V) (a : K) (ha : a ≠ 0) (hx : x ≠ 0)
    (hNₓ : N x = 0) (hNᵧ : N y = a • x) (b c : K) :
    b • x + c • y = 0 ↔ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have hd := congrArg N h
    simp only [map_add, map_smul, map_zero, hNₓ, hNᵧ, smul_zero, zero_add, smul_smul] at hd
    have hc : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hx)).resolve_right ha
    refine ⟨?_, hc⟩
    simpa [hc, hx] using h
  · rintro ⟨rfl, rfl⟩
    simp

/-- Adding closed or first-order terms cannot make the second form closed. -/
theorem corrected_second_form_not_closed {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (d star : V →ₗ[K] W) (hstar : Function.Injective star) (a b c : K) (ha : a ≠ 0)
    (p₀ p₁ p₂ : V) (hp₀ : p₀ ≠ 0)
    (h₀ : d p₀ = 0) (h₁ : d p₁ = a • star p₀) (h₂ : d p₂ = a • star p₁) :
    d (p₂ + b • p₁ + c • p₀) ≠ 0 := by
  intro h
  have hz : a • star (p₁ + b • p₀) = 0 := by
    simpa [h₀, h₁, h₂, smul_add, smul_smul, mul_comm a b] using h
  have hp : p₁ + b • p₀ = 0 :=
    hstar (by simpa using (smul_eq_zero.mp hz).resolve_left ha)
  have hdp := congrArg d hp
  have hs : star p₀ = 0 := by
    have hprod : a • star p₀ = 0 := by simpa [h₀, h₁] using hdp
    exact (smul_eq_zero.mp hprod).resolve_left ha
  exact hp₀ (hstar (by simpa using hs))

end BSD.CongruentToroidalJet

#print axioms BSD.CongruentToroidalJet.relative_norm
#print axioms BSD.CongruentToroidalJet.relative_archimedean_coordinates
#print axioms BSD.CongruentToroidalJet.relative_integral_basis_norm
#print axioms BSD.CongruentToroidalJet.split_prime_norm
#print axioms BSD.CongruentToroidalJet.split_prime_squared_embedding_data
#print axioms BSD.CongruentToroidalJet.split_prime_trace_not_integral
#print axioms BSD.CongruentToroidalJet.relative_norm_of_difference
#print axioms BSD.CongruentToroidalJet.split_prime_strip_margin
#print axioms BSD.CongruentToroidalJet.relative_unit_matrix_determinant
#print axioms BSD.CongruentToroidalJet.cyclotomic_different_norm
#print axioms BSD.CongruentToroidalJet.poisson_conductor_constant
#print axioms BSD.CongruentToroidalJet.poisson_covolume
#print axioms BSD.CongruentToroidalJet.dyadic_representatives_distinct
#print axioms BSD.CongruentToroidalJet.dyadic_gauss_sum
#print axioms BSD.CongruentToroidalJet.rational_cocycle_telescopes
#print axioms BSD.CongruentToroidalJet.unit_indices
#print axioms BSD.CongruentToroidalJet.companion_arithmetic
#print axioms BSD.CongruentToroidalJet.hecke_parameter_difference
#print axioms BSD.CongruentToroidalJet.hecke_chain
#print axioms BSD.CongruentToroidalJet.relative_unit_at_target_modulus
#print axioms BSD.CongruentToroidalJet.relative_unit_at_control_modulus
#print axioms BSD.CongruentToroidalJet.independent_period_pair
#print axioms BSD.CongruentToroidalJet.corrected_second_form_not_closed
