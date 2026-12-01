import RegularityDirectionalIntegral

open MeasureTheory Set Breakdown

noncomputable section

namespace ClayNavierStokesRegularity

/-- A scalar slice energy is nonincreasing when its space-integrated derivative is
nonpositive. Integrability in time and space permits the order of integration. -/
theorem integral_sliceEnergy_le_of_derivative {a b : ℝ} (hab : a ≤ b)
    {energy rate : ℝ → Space → ℝ}
    (hcont : ∀ x, ContinuousOn (fun t => energy t x) (Icc a b))
    (hderiv : ∀ x, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => energy s x) (rate t x) t)
    (hline : ∀ x, IntervalIntegrable (fun t => rate t x) volume a b)
    (hprod : Integrable (Function.uncurry rate) ((volume.restrict (Ioc a b)).prod volume))
    (ha : Integrable (energy a)) (hb : Integrable (energy b))
    (hsign : ∀ t ∈ Ioc a b, (∫ x, rate t x) ≤ 0) :
    (∫ x, energy b x) ≤ ∫ x, energy a x := by
  let m : Measure ℝ := volume.restrict (Ioc a b)
  have ht (x : Space) : (∫ t, rate t x ∂m) = energy b x - energy a x := by
    have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hab (hcont x) (hderiv x) (hline x)
    rw [intervalIntegral.integral_of_le hab] at hp
    exact hp
  apply sub_nonpos.mp
  rw [← integral_sub hb ha]
  calc
    _ = ∫ x, ∫ t, rate t x ∂m :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (ht x).symm)
    _ = ∫ t, (∫ x, rate t x) ∂m := (integral_integral_swap hprod).symm
    _ ≤ 0 := integral_nonpos_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hsign t ht)

/-- A uniform spatial integral bound on a compact time interval implies the
product integrability used in the energy balance. -/
theorem integrable_uncurry_of_spatialIntegralBound {a b : ℝ}
    {rate : ℝ → Space → ℝ} {bound : ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry rate)
      ((volume.restrict (Ioc a b)).prod volume))
    (hspace : ∀ t ∈ Ioc a b, Integrable (rate t))
    (hbound : ∀ t ∈ Ioc a b, (∫ x, ‖rate t x‖) ≤ bound) :
    Integrable (Function.uncurry rate) ((volume.restrict (Ioc a b)).prod volume) := by
  let m : Measure ℝ := volume.restrict (Ioc a b)
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hspace t ht
  · refine (integrable_const bound).mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖∫ x, ‖rate t x‖‖ ≤ bound
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact hbound t ht

#print axioms integral_sliceEnergy_le_of_derivative
#print axioms integrable_uncurry_of_spatialIntegralBound

end ClayNavierStokesRegularity
