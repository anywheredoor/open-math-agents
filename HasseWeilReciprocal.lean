import BSDEllipticConvergence

/-! A Dirichlet-series reciprocal on the full half-plane of absolute
convergence, for the coefficient function used by the rational BSD target. -/

namespace BSD.HasseWeilReciprocal

open ArithmeticFunction Filter IsDedekindDomain NumberField WeierstrassCurve

private theorem eulerProduct_inverse {ι : Type*} (q : ι → ℕ) [Northcott q]
    (P Q : ι → PowerSeries ℤ) (hP : ∀ i, (P i).constantCoeff = 1)
    (hQ : ∀ i, (Q i).constantCoeff = 1) (hPQ : ∀ i, P i * Q i = 1) :
    eulerProduct (fun i => ofPowerSeries (q i) (P i)) *
      eulerProduct (fun i => ofPowerSeries (q i) (Q i)) = 1 := by
  classical
  let F (i : ι) := ofPowerSeries (q i) (P i)
  let G (i : ι) := ofPowerSeries (q i) (Q i)
  have hF n : ∀ᶠ s : Finset ι in atTop, (∏ i ∈ s, F i) n = eulerProduct F n :=
    tendsTo_eulerProduct_ofPowerSeries q P hP n
  have hG n : ∀ᶠ s : Finset ι in atTop, (∏ i ∈ s, G i) n = eulerProduct G n :=
    tendsTo_eulerProduct_ofPowerSeries q Q hQ n
  ext n
  obtain ⟨s, hs⟩ := ((eventually_all_finset n.divisorsAntidiagonal).2
    fun d _ => (hF d.1).and (hG d.2)).exists
  change (eulerProduct F * eulerProduct G) n = _
  calc
    _ = ((∏ i ∈ s, F i) * ∏ i ∈ s, G i) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      exact Finset.sum_congr rfl fun d hd => by rw [(hs d hd).1, (hs d hd).2]
    _ = (∏ i ∈ s, F i * G i) n := by rw [Finset.prod_mul_distrib]
    _ = (1 : ArithmeticFunction ℤ) n := by
      congr 1
      apply Finset.prod_eq_one
      intro i _
      simp [F, G, ← map_mul, hPQ]

section Local

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve K)

private theorem localPolynomial_constant :
    (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
  rw [Polynomial.constantCoeff_coe]
  unfold localPolynomial
  split_ifs <;> simp

private theorem local_inverse_identity :
    W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
  unfold localPowerSeries
  exact PowerSeries.invOfUnit_mul _ _ (localPolynomial_constant R W)

private theorem localSeries_constant : (W.localPowerSeries R).constantCoeff = 1 := by
  simpa [map_mul, localPolynomial_constant R W] using
    congrArg PowerSeries.constantCoeff (local_inverse_identity R W)

private theorem localPolynomial_bound [Finite (IsLocalRing.ResidueField R)] (n : ℕ) :
    |(((W.localPolynomial R : PowerSeries ℤ).coeff n : ℤ) : ℝ)| ≤
      (2 * Real.sqrt (Nat.card (IsLocalRing.ResidueField R))) ^ n := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  rcases n with _ | _ | _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, localPolynomial_constant R W]
    norm_num
  · have h : (W.localPowerSeries R).coeff 1 +
        (W.localPolynomial R : PowerSeries ℤ).coeff 1 = 0 := by
      simpa [PowerSeries.coeff_one_mul, localPolynomial_constant R W, localSeries_constant R W,
        PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 1) (local_inverse_identity R W)
    have hh : (W.localPolynomial R : PowerSeries ℤ).coeff 1 = -(W.localPowerSeries R).coeff 1 := by
      linarith
    rw [hh, Int.cast_neg, abs_neg, pow_one]
    have hbound := BSDResearch.local_coefficient_hasse (R := R) W 1
    norm_num at hbound
    exact hbound
  · have h : |(((W.localPolynomial R : PowerSeries ℤ).coeff 2 : ℤ) : ℝ)| ≤ (q : ℝ) := by
      rw [Polynomial.coeff_coe]
      unfold localPolynomial
      split_ifs <;> simp [q, Polynomial.coeff_X, Polynomial.coeff_one]
    apply h.trans
    change (q : ℝ) ≤ (2 * Real.sqrt q) ^ 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  · have h : (W.localPolynomial R : PowerSeries ℤ).coeff (n + 3) = 0 := by
      rw [Polynomial.coeff_coe]
      unfold localPolynomial
      split_ifs <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [h, Int.cast_zero, abs_zero]
    positivity

end Local

private abbrev Place := HeightOneSpectrum (𝓞 ℚ)

/-- The coefficients obtained by multiplying the local Euler polynomials,
rather than their inverses, as formal Dirichlet series. -/
noncomputable def reciprocalCoefficients (W : WeierstrassCurve ℚ) : ArithmeticFunction ℤ :=
  eulerProduct fun v : Place => ofPowerSeries v.asIdeal.absNorm
    ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) : PowerSeries ℤ)

theorem coefficients_mul_reciprocal (W : WeierstrassCurve ℚ) :
    W.LFunction * reciprocalCoefficients W = 1 := by
  classical
  let _ : Northcott (fun v : Place => v.asIdeal.absNorm) := by
    simpa only [BSDResearch.local_card_eq_norm] using (BSDResearch.local_card_northcott (K := ℚ))
  unfold LFunction localEulerFactor reciprocalCoefficients
  simp only [BSDResearch.local_card_eq_norm]
  exact eulerProduct_inverse _ _ _ (fun _ => localSeries_constant _ _)
    (fun _ => localPolynomial_constant _ _) (fun _ => local_inverse_identity _ _)

theorem reciprocal_summable (W : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable ((↑) ∘ reciprocalCoefficients W) s := by
  unfold reciprocalCoefficients
  apply BSDResearch.eulerProduct_summable_of_hasse _ (fun _ => localPolynomial_constant _ _) _ hs
  intro v n
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv
  rw [← BSDResearch.local_card_eq_norm v]
  exact localPolynomial_bound _ _ n

/-- The exact Hasse–Weil Dirichlet series is zero-free on `Re(s) > 3/2`. -/
theorem LSeries_mul_reciprocal (W : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 / 2 < s.re) :
    W.LSeries s * LSeries ((↑) ∘ reciprocalCoefficients W) s = 1 := by
  let f : ArithmeticFunction ℂ := W.LFunction
  let g : ArithmeticFunction ℂ := reciprocalCoefficients W
  have hf : LSeriesSummable (⇑f) s := BSDResearch.LSeriesSummable_of_three_halves_lt_re W hs
  have hg : LSeriesSummable (⇑g) s := reciprocal_summable W hs
  have hfg : f * g = 1 := by
    rw [show f * g = (↑(W.LFunction * reciprocalCoefficients W) : ArithmeticFunction ℂ) from
      ArithmeticFunction.intCoe_mul.symm, coefficients_mul_reciprocal, ArithmeticFunction.intCoe_one]
  change LSeries (⇑f) s * LSeries (⇑g) s = 1
  calc
    _ = LSeries (⇑(f * g)) s := (ArithmeticFunction.LSeries_mul' (f := f) (g := g) hf hg).symm
    _ = 1 := by
      have hd : (⇑(1 : ArithmeticFunction ℂ)) = LSeries.delta := ArithmeticFunction.one_eq_delta
      rw [hfg, hd, LSeries_delta, Pi.one_apply]

theorem LSeries_ne_zero (W : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 / 2 < s.re) :
    W.LSeries s ≠ 0 := by
  intro h
  simpa [h] using LSeries_mul_reciprocal W hs

theorem continuation_ne_zero (W : WeierstrassCurve ℚ) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation W L) {s : ℂ} (hs : 3 / 2 < s.re) :
    L s ≠ 0 := by
  rw [hL.2 s hs]
  exact LSeries_ne_zero W hs

/-- The reciprocal Dirichlet series continues as the pointwise inverse of a
meromorphic continuation of the original Hasse–Weil series. -/
theorem reciprocal_continuation (W : WeierstrassCurve ℚ) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation W L) :
    Meromorphic L⁻¹ ∧ ∀ s : ℂ, 3 / 2 < s.re →
      L⁻¹ s = LSeries ((↑) ∘ reciprocalCoefficients W) s := by
  refine ⟨fun z => (hL.1 z).inv, fun s hs => ?_⟩
  change (L s)⁻¹ = _
  rw [hL.2 s hs]
  exact inv_eq_of_mul_eq_one_right (LSeries_mul_reciprocal W hs)

/-- A completion satisfying its weight-two reflection is zero-free outside
the closed strip `1/2 ≤ Re(s) ≤ 3/2`. The completion formula is only used
where the Gamma factor is regular and the Dirichlet series converges. -/
theorem completed_ne_zero_outside_strip (W : WeierstrassCurve ℚ)
    {completed : ℂ → ℂ} {a ε : ℂ}
    (ha : a ≠ 0)
    (hproduct : ∀ s : ℂ, 3 / 2 < s.re → completed s = a ^ s * Complex.Gamma s * W.LSeries s)
    (hreflection : ∀ s : ℂ, completed (2 - s) = ε * completed s) {s : ℂ}
    (hs : s.re < 1 / 2 ∨ 3 / 2 < s.re) : completed s ≠ 0 := by
  have hright (z : ℂ) (hz : 3 / 2 < z.re) : completed z ≠ 0 := by
    rw [hproduct z hz]
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl ha))
      (Complex.Gamma_ne_zero_of_re_pos (by linarith))) (LSeries_ne_zero W hz)
  rcases hs with hleft | hright'
  · intro hz
    have hreflect : 3 / 2 < (2 - s).re := by
      norm_num [Complex.sub_re]
      linarith
    exact hright (2 - s) hreflect (by rw [hreflection, hz, mul_zero])
  · exact hright s hright'

private theorem invGamma_product (s : ℂ) (n : ℕ) :
    (Complex.Gamma s)⁻¹ = (∏ j ∈ Finset.range n, (s + (j : ℂ))) *
      (Complex.Gamma (s + (n : ℂ)))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    calc
      _ = (∏ j ∈ Finset.range n, (s + (j : ℂ))) * (Complex.Gamma (s + (n : ℂ)))⁻¹ := ih
      _ = (∏ j ∈ Finset.range n, (s + (j : ℂ))) *
          ((s + (n : ℂ)) * (Complex.Gamma ((s + (n : ℂ)) + 1))⁻¹) := by
        rw [← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + (n : ℂ))]
      _ = _ := by rw [add_assoc, mul_assoc]

/-- The reciprocal Gamma factor contributes exactly one zero at each
nonpositive integer. -/
theorem reciprocalGamma_order_neg_nat (n : ℕ) :
    analyticOrderAt (fun z : ℂ => (Complex.Gamma z)⁻¹) (-(n : ℂ)) = 1 := by
  let z₀ := -(n : ℂ)
  let U (z : ℂ) := (∏ j ∈ Finset.range n, (z + (j : ℂ))) *
    (Complex.Gamma (z + ((n + 1 : ℕ) : ℂ)))⁻¹
  have hgamma (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) z :=
    Complex.differentiable_one_div_Gamma.analyticAt z
  have hU : AnalyticAt ℂ U z₀ := by
    have hP : AnalyticAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range n, (z + (j : ℂ))) z₀ := by
      fun_prop
    refine hP.mul ?_
    exact (hgamma _).comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z + ((n + 1 : ℕ) : ℂ)) z₀)
  have hUne : U z₀ ≠ 0 := by
    dsimp [U]
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj h
      have hx : (j : ℂ) = (n : ℂ) := by dsimp [z₀] at h; linear_combination h
      have hEq : j = n := Nat.cast_injective hx
      exact (Finset.mem_range.mp hj).ne hEq
    · have harg : z₀ + ((n + 1 : ℕ) : ℂ) = 1 := by dsimp [z₀]; push_cast; ring
      rw [harg, Complex.Gamma_one, inv_one]
      exact one_ne_zero
  have hfun : (fun z : ℂ => (Complex.Gamma z)⁻¹) = (fun z : ℂ => z + (n : ℂ)) * U := by
    funext z
    rw [invGamma_product z (n + 1), Finset.prod_range_succ]
    simp only [Pi.mul_apply, U]
    ring
  have hz : analyticOrderAt (fun z : ℂ => z + (n : ℂ)) z₀ = 1 := by
    simpa only [z₀, sub_neg_eq_add] using (analyticOrderAt_id_sub_const_self (c := -(n : ℂ)))
  change analyticOrderAt (fun z : ℂ => (Complex.Gamma z)⁻¹) z₀ = 1
  rw [hfun, analyticOrderAt_mul (by fun_prop) hU, hz, hU.analyticOrderAt_eq_zero.mpr hUne, add_zero]

/-- Remove the completion by multiplying by entire factors, including at the
poles of Gamma. -/
noncomputable def removeCompletion (a : ℂ) (completed : ℂ → ℂ) : ℂ → ℂ :=
  (fun z => Complex.exp (-(Complex.log a * z))) * (fun z => (Complex.Gamma z)⁻¹) * completed

theorem hasAnalyticContinuation_removeCompletion (W : WeierstrassCurve ℚ)
    {a : ℂ} {completed : ℂ → ℂ} (ha : a ≠ 0) (hentire : ∀ z, AnalyticAt ℂ completed z)
    (hproduct : ∀ z : ℂ, 3 / 2 < z.re → completed z = a ^ z * Complex.Gamma z * W.LSeries z) :
    HasseWeil.HasAnalyticContinuation W (removeCompletion a completed) := by
  refine ⟨fun z => AnalyticAt.mul (AnalyticAt.mul (by fun_prop)
    (Complex.differentiable_one_div_Gamma.analyticAt z)) (hentire z), fun z hz => ?_⟩
  unfold removeCompletion
  simp only [Pi.mul_apply]
  rw [hproduct z hz, Complex.cpow_def_of_ne_zero ha, Complex.exp_neg]
  have hg := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < z.re)
  field_simp [hg, Complex.exp_ne_zero (Complex.log a * z)]

theorem removeCompletion_order_neg_nat (W : WeierstrassCurve ℚ)
    {a ε : ℂ} {completed : ℂ → ℂ} (ha : a ≠ 0) (hentire : ∀ z, AnalyticAt ℂ completed z)
    (hproduct : ∀ z : ℂ, 3 / 2 < z.re → completed z = a ^ z * Complex.Gamma z * W.LSeries z)
    (hreflection : ∀ z : ℂ, completed (2 - z) = ε * completed z) (n : ℕ) :
    analyticOrderAt (removeCompletion a completed) (-(n : ℂ)) = 1 := by
  let z₀ := -(n : ℂ)
  have hscale : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-(Complex.log a * z))) z₀ := by fun_prop
  have hgamma := Complex.differentiable_one_div_Gamma.analyticAt z₀
  have hz : z₀.re < 1 / 2 := by
    simp only [z₀, Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc := completed_ne_zero_outside_strip W ha hproduct hreflection (.inl hz)
  unfold removeCompletion
  rw [analyticOrderAt_mul (hscale.mul hgamma) (hentire z₀), analyticOrderAt_mul hscale hgamma,
    hscale.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _), reciprocalGamma_order_neg_nat,
    (hentire z₀).analyticOrderAt_eq_zero.mpr hc, zero_add, add_zero]

end BSD.HasseWeilReciprocal

#print axioms BSD.HasseWeilReciprocal.coefficients_mul_reciprocal
#print axioms BSD.HasseWeilReciprocal.reciprocal_summable
#print axioms BSD.HasseWeilReciprocal.LSeries_mul_reciprocal
#print axioms BSD.HasseWeilReciprocal.LSeries_ne_zero
#print axioms BSD.HasseWeilReciprocal.continuation_ne_zero
#print axioms BSD.HasseWeilReciprocal.reciprocal_continuation
#print axioms BSD.HasseWeilReciprocal.completed_ne_zero_outside_strip
#print axioms BSD.HasseWeilReciprocal.reciprocalGamma_order_neg_nat
#print axioms BSD.HasseWeilReciprocal.hasAnalyticContinuation_removeCompletion
#print axioms BSD.HasseWeilReciprocal.removeCompletion_order_neg_nat
