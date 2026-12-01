import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ClayNavierStokesBridge

/-- A rational square comparison suffices for the pinning constant in the
cell system condition. -/
theorem coercivePin_ge_of_square_comparison {pinWeight coercivity bound : ℝ}
    (hcoercivity : 0 < coercivity) (hbound : 0 ≤ bound)
    (hcheck : pinWeight ≤ coercivity * bound ^ 2) :
    Real.sqrt (pinWeight / coercivity) ≤ bound := by
  apply Real.sqrt_le_iff.2
  exact ⟨hbound, (div_le_iff₀ hcoercivity).2 (by simpa only [mul_comm] using hcheck)⟩

/-- Lower rational endpoints for the square root of the weight and for the
mode multiplier turn the cell system's L² coercivity check into a square comparison. -/
theorem coerciveL2_ge_of_lower_endpoints
    {eps epsGrad ratio weight coercivity modeWeight weightRootLower modeWeightLower bound : ℝ}
    (heps : 0 ≤ eps) (hepsGrad : 0 ≤ epsGrad) (hratio : 0 ≤ ratio)
    (hcoercivity : 0 < coercivity) (hbound : 0 ≤ bound)
    (hroot : 0 < weightRootLower) (hweight : weightRootLower ^ 2 ≤ weight)
    (hmodeLower : 0 < modeWeightLower) (hmode : modeWeightLower ≤ modeWeight)
    (hcheck : (1 + eps + epsGrad / weightRootLower) ^ 2 +
      coercivity * (ratio / modeWeightLower) ≤ (bound * coercivity) ^ 2) :
    Real.sqrt ((1 + eps + epsGrad / Real.sqrt weight) ^ 2 / coercivity +
      ratio / modeWeight) / Real.sqrt coercivity ≤ bound := by
  have hweightNonneg : 0 ≤ weight := (sq_nonneg _).trans hweight
  have hrootBound : weightRootLower ≤ Real.sqrt weight :=
    (Real.le_sqrt hroot.le hweightNonneg).2 hweight
  have hepsBound : epsGrad / Real.sqrt weight ≤ epsGrad / weightRootLower :=
    div_le_div_of_nonneg_left hepsGrad hroot hrootBound
  have hratioBound : ratio / modeWeight ≤ ratio / modeWeightLower :=
    div_le_div_of_nonneg_left hratio hmodeLower hmode
  have hsumNonneg : 0 ≤ 1 + eps + epsGrad / Real.sqrt weight := by positivity
  have hleft :
      (1 + eps + epsGrad / Real.sqrt weight) ^ 2 + coercivity * (ratio / modeWeight) ≤
      (bound * coercivity) ^ 2 := by
    refine (add_le_add (pow_le_pow_left₀ hsumNonneg ?_ 2)
      (mul_le_mul_of_nonneg_left hratioBound hcoercivity.le)).trans hcheck
    exact add_le_add (le_refl _) hepsBound
  rw [div_le_iff₀ (Real.sqrt_pos.2 hcoercivity)]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have hsquare : (bound * Real.sqrt coercivity) ^ 2 = bound ^ 2 * coercivity := by
    rw [mul_pow, Real.sq_sqrt hcoercivity.le]
  rw [hsquare]
  calc
    (1 + eps + epsGrad / Real.sqrt weight) ^ 2 / coercivity + ratio / modeWeight =
        ((1 + eps + epsGrad / Real.sqrt weight) ^ 2 + coercivity * (ratio / modeWeight)) /
          coercivity := by
      rw [add_div, mul_comm coercivity, mul_div_cancel_right₀ _ hcoercivity.ne']
    _ ≤ (bound * coercivity) ^ 2 / coercivity :=
      div_le_div_of_nonneg_right hleft hcoercivity.le
    _ = bound ^ 2 * coercivity := by
      rw [mul_pow, pow_two coercivity, ← mul_assoc, mul_div_cancel_right₀ _ hcoercivity.ne']

/-- Combining the size check with the first two smallness checks gives a
necessary upper limit for any enclosed momentum defect. -/
theorem defect_lt_of_certificate_margins {defect l2 margin size sup prefactor shape : ℝ}
    (hmargin : 0 < margin) (hshape : 0 ≤ shape) (hprefactor : 0 ≤ prefactor) (hsup : 0 ≤ sup)
    (hsize : l2 * defect ≤ margin * size)
    (hfirst : 2 * prefactor * sup < 1) (hsecond : 4 * size ^ 2 * shape ≤ sup ^ 2) :
    4 * prefactor * l2 * defect * Real.sqrt shape < margin := by
  have hrad : 2 * size * Real.sqrt shape ≤ sup := by
    apply le_of_sq_le_sq _ hsup
    calc
      (2 * size * Real.sqrt shape) ^ 2 = 4 * size ^ 2 * shape := by
        rw [mul_pow, Real.sq_sqrt hshape]
        ring
      _ ≤ sup ^ 2 := hsecond
  calc
    4 * prefactor * l2 * defect * Real.sqrt shape =
        (4 * prefactor * Real.sqrt shape) * (l2 * defect) := by ring
    _ ≤ (4 * prefactor * Real.sqrt shape) * (margin * size) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (2 * prefactor * margin) * (2 * size * Real.sqrt shape) := by ring
    _ ≤ (2 * prefactor * margin) * sup := mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = margin * (2 * prefactor * sup) := by ring
    _ < margin := by simpa only [mul_one] using mul_lt_mul_of_pos_left hfirst hmargin

/-- The nontriviality check gives a second necessary upper bound on the
enclosed defect relative to the spatial gradient energy of the center. -/
theorem defect_sq_lt_of_certificate_nontrivial {defect l2 margin size weight gradientEnergy : ℝ}
    (hdefect : 0 ≤ defect) (hl2 : 0 ≤ l2) (hmargin : 0 < margin) (hweight : 0 < weight)
    (hsize : l2 * defect ≤ margin * size)
    (hnontrivial : 4 * size ^ 2 / weight < gradientEnergy) :
    4 * (l2 * defect) ^ 2 < margin ^ 2 * (weight * gradientEnergy) := by
  have hD := pow_le_pow_left₀ (mul_nonneg hl2 hdefect) hsize 2
  have hN : 4 * size ^ 2 < weight * gradientEnergy := by
    simpa only [mul_comm gradientEnergy] using (div_lt_iff₀ hweight).1 hnontrivial
  calc
    4 * (l2 * defect) ^ 2 ≤ 4 * (margin * size) ^ 2 := mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = margin ^ 2 * (4 * size ^ 2) := by ring
    _ < margin ^ 2 * (weight * gradientEnergy) := mul_lt_mul_of_pos_left hN (by positivity)

/-- Eliminate the supremum bound from the first and third smallness conditions.
Here `prefactor` is total coercivity times the weight factor, and `cross` is
the period divided by the twist and by total coercivity. -/
theorem size_lt_of_certificate_third_smallness
    {size sup prefactor shape duration cross defectMax : ℝ}
    (hsize : 0 ≤ size) (hsup : 0 < sup) (hprefactor : 0 < prefactor)
    (hshape : 0 ≤ shape) (hduration : 0 ≤ duration) (hdefectMax : 0 ≤ defectMax)
    (hfirst : 2 * prefactor * sup < 1)
    (hthird : 4 * shape * size ^ 2 + 4 * duration * size * defectMax +
      8 * prefactor * cross * size ^ 2 * sup ≤ sup ^ 2) :
    16 * prefactor ^ 2 * ((shape + cross) * size ^ 2 + duration * size * defectMax) < 1 := by
  let t := 2 * prefactor * sup
  let constant := 16 * prefactor ^ 2 * (shape * size ^ 2 + duration * size * defectMax)
  let slope := 16 * prefactor ^ 2 * cross * size ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : 0 ≤ constant := by dsimp [constant]; positivity
  have hnormalized : constant + slope * t ≤ t ^ 2 := by
    dsimp [constant, slope, t]
    calc
      _ = (2 * prefactor) ^ 2 * (4 * shape * size ^ 2 +
          4 * duration * size * defectMax + 8 * prefactor * cross * size ^ 2 * sup) := by ring
      _ ≤ (2 * prefactor) ^ 2 * sup ^ 2 :=
        mul_le_mul_of_nonneg_left hthird (sq_nonneg _)
      _ = _ := by ring
  have hsum : constant + slope ≤ t := by
    have hmul : (constant + slope) * t ≤ t * t := calc
      (constant + slope) * t = constant * t + slope * t := by ring
      _ ≤ constant + slope * t := add_le_add (mul_le_of_le_one_right hc hfirst.le) le_rfl
      _ ≤ t ^ 2 := hnormalized
      _ = t * t := pow_two t
    by_contra! hnot
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hnot ht)
  calc
    _ = constant + slope := by dsimp [constant, slope]; ring
    _ ≤ t := hsum
    _ < 1 := hfirst

/-- Substitute the minimum size required by the momentum defect into the
third smallness bound. The resulting necessary check uses only arithmetic. -/
theorem defect_sq_lt_of_certificate_third_smallness
    {defect defectMax l2 margin size sup prefactor shape duration cross : ℝ}
    (hdefect : 0 ≤ defect) (hdefectMax : defect ≤ defectMax)
    (hl2 : 0 ≤ l2) (hmargin : 0 < margin) (hsup : 0 < sup) (hprefactor : 0 < prefactor)
    (hshape : 0 ≤ shape) (hduration : 0 ≤ duration) (hcross : 0 ≤ cross)
    (hsize : l2 * defect ≤ margin * size)
    (hfirst : 2 * prefactor * sup < 1)
    (hthird : 4 * shape * size ^ 2 + 4 * duration * size * defectMax +
      8 * prefactor * cross * size ^ 2 * sup ≤ sup ^ 2) :
    16 * prefactor ^ 2 * ((shape + cross) * (l2 * defect / margin) ^ 2 +
      duration * (l2 * defect / margin) * defect) < 1 := by
  have hD : 0 ≤ l2 * defect / margin := by positivity
  have hDsize : l2 * defect / margin ≤ size :=
    (div_le_iff₀ hmargin).2 (by simpa only [mul_comm] using hsize)
  have hsize0 : 0 ≤ size := hD.trans hDsize
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hDsize 2) (add_nonneg hshape hcross)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hDsize hduration) hdefectMax hdefect (by positivity)
  have hbound := size_lt_of_certificate_third_smallness hsize0 hsup hprefactor
    hshape hduration (hdefect.trans hdefectMax) hfirst hthird
  exact (mul_le_mul_of_nonneg_left (add_le_add hsq hprod) (by positivity)).trans_lt hbound

#print axioms coercivePin_ge_of_square_comparison
#print axioms coerciveL2_ge_of_lower_endpoints
#print axioms defect_lt_of_certificate_margins
#print axioms defect_sq_lt_of_certificate_nontrivial
#print axioms size_lt_of_certificate_third_smallness
#print axioms defect_sq_lt_of_certificate_third_smallness

end ClayNavierStokesBridge
