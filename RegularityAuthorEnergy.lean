import RegularityKineticEnergy
import Breakdown.Uniqueness.DifferenceEstimate
import Breakdown.Uniqueness.LocalEnergy
import Breakdown.Uniqueness.PressureReplace
import Breakdown.Uniqueness.Restrict

open MeasureTheory Set Breakdown
open scoped ENNReal ContDiff

noncomputable section

namespace ClayNavierStokesRegularity

private theorem zeroSolutionOn (T : ℝ) :
    IsSolutionOn T (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨contDiffOn_const, contDiffOn_const, ?_, ?_⟩
  · intro t ht x
    simp [advectionAt, sumSecondPartialsAt, gradientAt, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]
  · intro t ht x
    simp [divergenceAt]

/-- The scalar kinetic-energy estimate follows from the authors' difference
estimate by taking the comparison velocity to be zero. -/
theorem kineticEnergy_le_initial_of_isSolutionOn {T : ℝ} {u : ℝ → Space → Space}
    {p : ℝ → Space → ℝ} (hu : IsSolutionOn T u p) (hE : EnergyBoundedOn T u) :
    ∀ t ∈ Icc 0 T, (∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (‖u 0 x‖ ^ 2) := by
  have hE0 : EnergyBoundedOn T (fun _ _ => 0) := ⟨0, fun _ _ => by simp⟩
  obtain ⟨A, hA⟩ := id hE
  obtain ⟨K, hK⟩ := differenceRHS_le
  let a := Real.sqrt |A|
  have ha : a ^ 2 = |A| := Real.sq_sqrt (abs_nonneg _)
  refine kineticEnergy_le_initial_of_cutoffDerivative hE
    (fun t ht => (hu.contDiff_velocity ht).continuous) ?_ (K := K * (a ^ 2 + a ^ 6)) ?_
  · intro r hr
    simpa only [sub_zero] using continuousOn_cutoffEnergy (zeroSolutionOn T) hu (by linarith : 0 < r)
  · intro r hr t ht
    have hti := Ioo_subset_Icc_self ht
    have hr0 : 0 < r := by linarith
    have hdata : IsDifferenceData a 0 0 (0 : Space → Space) (u t) := by
      refine ⟨⟨hu.contDiff_velocity hti, hu.incompressible t hti, Real.sqrt_nonneg _, ?_⟩,
        contDiff_const, ?_, ?_, ?_⟩
      · rw [ha]
        exact (hA t hti).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
      · intro x
        simp [divergenceAt, Pi.zero_def]
      · intro x
        simp
      · intro x
        simp [Pi.zero_def]
    refine ⟨differenceRHS r 0 (u t), ?_, ?_⟩
    · simpa only [mul_zero, zero_mul, zero_add, add_zero, one_mul] using hK a 0 0 0 (u t) hdata r hr
    · have hD : HasDerivAt (fun τ => cutoffEnergy r (u τ - (fun _ => 0)))
          (differenceRHS r (fun _ => 0) (u t - (fun _ => 0))) t := by
        convert hasDerivAt_cutoffEnergy (zeroSolutionOn T) hu hr0 ht using 1
        rw [integral_pressure_difference (zeroSolutionOn T) hu hE0 hE hr0 ht]
        simp only [differenceRHS, Pi.sub_apply, add_sub_cancel]
      simpa only [← Pi.zero_def, sub_zero] using hD

/-- The kinetic-energy upper bound is uniform across all finite initial intervals. -/
theorem hasBoundedEnergy_of_initialIntervals {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (hu : ∀ T > 0, IsSolutionOn T u p) (hE : ∀ T > 0, EnergyBoundedOn T u) :
    HasBoundedEnergy u := by
  obtain ⟨C, hC⟩ := hE 1 one_pos
  refine ⟨C, fun t ht => ?_⟩
  have hT : 0 < t + 1 := by linarith
  exact (kineticEnergy_le_initial_of_isSolutionOn (hu (t + 1) hT) (hE (t + 1) hT)
    t ⟨ht, by linarith⟩).trans (hC 0 ⟨le_rfl, zero_le_one⟩)

#print axioms kineticEnergy_le_initial_of_isSolutionOn
#print axioms hasBoundedEnergy_of_initialIntervals

end ClayNavierStokesRegularity
