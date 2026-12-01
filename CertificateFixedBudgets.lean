import Breakdown.CertCell.StatementDefs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace ClayNavierStokesBridge

open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem

private theorem weight_factor_lower : (3 / 10 : ℝ) ≤ supBoundFactor (39 / 50) := by
  have hw : Real.sqrt (39 / 50 : ℝ) ≤ 221 / 250 := by
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hpi := Real.pi_lt_d4.le
  have hbound : 2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ)) ≤ (10 / 3 : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * (3.1416 : ℝ) * (2 * (221 / 250 : ℝ)) := by gcongr
      _ ≤ _ := by norm_num
  have hroot : Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50 : ℝ))) ≤ (10 / 3 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, hbound⟩
  unfold supBoundFactor
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2
  calc
    _ ≤ (3 / 10 : ℝ) * (10 / 3 : ℝ) := mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ = 1 := by norm_num

/-- The fixed weight and coercivity of Appendix B put an absolute arithmetic
limit on the enclosed defect and the total defect, row, and pin budget. -/
theorem cell_system_fixed_defect_budget {k : ℕ} {C : Type} {nE nM : ℕ}
    {D : CellLayerData k C nE nM} {X : Instance.InstanceData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    {Y : CellLayerEntries D R T} {N : CoerciveNumbers} {B : ReductionEntries k}
    (h : CellSystemCondition D X R T Y N B) {q : Fin k → ℝ} (hq : q ∈ D.cert.params) :
    D.cert.defectBound q < 3 / 1130 ∧
    D.cert.coerciveL2 * D.cert.defectBound q + D.cert.defectRowBound q +
      D.cert.coercivePin * vecNorm (D.cert.targetGap q) < 5 / 113 := by
  let d := D.cert
  have hc := h.certificate
  have hwgt := h.cell.instance_entry.weights
  have hw : d.weight = 39 / 50 := by
    change D.cert.weight = _
    rw [← h.shape_valueSets.weight_const (0 : Space), h.cell.weightFn_eq]
  have hcoer : 0 < D.coercivity := by rw [h.cell.coercivity_eq]; norm_num
  have hweight : 0 < d.weight := h.shape_valueSets.weight_pos
  have hq0 : (0 : Fin k → ℝ) ∈ d.params := by
    refine ⟨?_, ?_⟩
    · intro j hj
      simpa using hc.radius_nonneg j hj
    · simp [sq_nonneg]
  have hmode : 0 < (D.pieces 0).cμ := by
    rw [hwgt.pieces_eq 0 hq0]
    exact hwgt.values.cμ_pos
  have he := h.enclosure_numbers q hq
  have hε : 0 ≤ N.epsSup := by
    refine le_trans (Finset.sum_nonneg fun β _ => ?_) (he.eps_sum_le (0 : Space))
    rw [hwgt.pieces_eq q hq]
    change 0 ≤ (X.weights.eps β).weight.eval X.weights.chart (0 : Space)
    simpa [Instance.ChartScalar.eval, CellCert.GivenFields.chartT, CellCert.GivenFields.heightRatio] using
      (hwgt.values.eps_nonneg β 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hεg : 0 ≤ N.epsGradSup := by
    exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (he.eps_grad_sum_le (0 : Space))
  let a := 1 + N.epsSup + N.epsGradSup / Real.sqrt d.weight
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith [div_nonneg hεg (Real.sqrt_nonneg d.weight)]
  let b := a ^ 2 / D.coercivity + N.ratio / (D.pieces 0).cμ
  have hb : 1 / D.coercivity ≤ b := by
    dsimp [b]
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    linarith [div_le_div_of_nonneg_right ha2 hcoer.le, div_nonneg he.ratio_nonneg hmode.le]
  have hLfactor : (50 / 3 : ℝ) ≤ Real.sqrt b / Real.sqrt D.coercivity := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hcoer)).2
    refine (Real.le_sqrt (by positivity) ((by positivity : 0 ≤ 1 / D.coercivity).trans hb)).2 ?_
    calc
      _ = 1 / D.coercivity := by rw [mul_pow, Real.sq_sqrt hcoer.le, h.cell.coercivity_eq]; norm_num
      _ ≤ _ := hb
  have hL : (50 / 3 : ℝ) ≤ d.coerciveL2 := hLfactor.trans h.coerciveL2_ge
  have hμ : 1 - d.transferLoss ≤ 1 := by
    exact sub_le_self _ (mul_nonneg (add_nonneg hc.coerciveL2_nonneg hc.rowBound_nonneg)
      hc.gapSize_nonneg)
  have hC : (50 / 3 : ℝ) ≤ d.coerciveTotal := calc
    _ ≤ d.coerciveL2 := hL
    _ ≤ d.coerciveL2 + d.rowBound := le_add_of_nonneg_right hc.rowBound_nonneg
    _ ≤ (1 - d.transferLoss) * d.coerciveTotal := hc.coerciveTotal_ge
    _ ≤ _ := mul_le_of_le_one_left hc.coerciveTotal_pos.le hμ
  let K := d.coerciveTotal * supBoundFactor d.weight
  have hK : (5 : ℝ) ≤ K := by
    have hF : (3 / 10 : ℝ) ≤ supBoundFactor d.weight := by rw [hw]; exact weight_factor_lower
    calc
      _ = (50 / 3 : ℝ) * (3 / 10) := by norm_num
      _ ≤ K := mul_le_mul hC hF (by norm_num) hc.coerciveTotal_pos.le
  let P := d.periodMax / d.twist
  let shape := (1 / d.weight + 2 * P * d.formBound) +
    2 * P * (d.actuatorBound / d.multiplierWeight) + 2 * P / d.coerciveTotal
  have hPeriod : 0 < d.periodMax :=
    (h.shape_valueSets.period_pos q hq).trans_le (hc.period_le q hq)
  have hP : 0 ≤ P := div_nonneg hPeriod.le (by positivity)
  have hform : 0 ≤ d.formBound := (add_nonneg hc.modelFormBound_nonneg hc.formShift_nonneg).trans hc.formBound_ge
  have hshape : (113 / 100 : ℝ) ^ 2 ≤ shape := calc
    _ ≤ 1 / d.weight := by rw [hw]; norm_num
    _ ≤ shape := by
      dsimp [shape]
      linarith [show 0 ≤ 2 * P * d.formBound by positivity,
        show 0 ≤ 2 * P * (d.actuatorBound / d.multiplierWeight) by
          exact mul_nonneg (by positivity) (div_nonneg hc.actuatorBound_nonneg hc.multiplierWeight_pos.le),
        show 0 ≤ 2 * P / d.coerciveTotal by exact div_nonneg (by positivity) hc.coerciveTotal_pos.le]
  have hshape0 : 0 ≤ shape := (sq_nonneg _).trans hshape
  have hsqrt : (113 / 100 : ℝ) ≤ Real.sqrt shape := (Real.le_sqrt (by norm_num) hshape0).2 hshape
  have hS : 2 * d.sizeBound * Real.sqrt shape ≤ d.supBound := by
    apply le_of_sq_le_sq _ hc.supBound_pos.le
    calc
      _ = 4 * d.sizeBound ^ 2 * shape := by rw [mul_pow, Real.sq_sqrt hshape0]; ring
      _ ≤ _ := hc.small_second
  have hsize0 : 0 ≤ d.sizeBound := hc.sizeBound_nonneg
  have hSsmall : (113 / 5 : ℝ) * d.sizeBound < 1 := calc
    _ = (2 * (5 : ℝ)) * (2 * d.sizeBound * (113 / 100 : ℝ)) := by ring
    _ ≤ (2 * K) * (2 * d.sizeBound * Real.sqrt shape) := by gcongr
    _ ≤ (2 * K) * d.supBound := mul_le_mul_of_nonneg_left hS (by linarith)
    _ < 1 := by simpa only [K, mul_assoc] using hc.small_first
  have hcost : d.coerciveL2 * d.defectBound q + d.defectRowBound q +
      d.coercivePin * vecNorm (d.targetGap q) < 5 / 113 := calc
    _ ≤ (1 - d.transferLoss) * d.sizeBound := hc.size q hq
    _ ≤ d.sizeBound := mul_le_of_le_one_left hc.sizeBound_nonneg hμ
    _ < _ := by linarith
  refine ⟨?_, hcost⟩
  have hraw : (50 / 3 : ℝ) * d.defectBound q ≤ d.coerciveL2 * d.defectBound q :=
    mul_le_mul_of_nonneg_right hL (hc.defect_nonneg q hq).1
  have hpin : 0 ≤ d.coercivePin * vecNorm (d.targetGap q) :=
    mul_nonneg hc.coercivePin_nonneg (Real.sqrt_nonneg _)
  linarith [(hc.defect_nonneg q hq).2]

/-- The same arithmetic controls the actual residual norm and the pin gap. -/
theorem cell_system_fixed_residual_and_pin {k : ℕ} {C : Type} {nE nM : ℕ}
    {D : CellLayerData k C nE nM} {X : Instance.InstanceData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    {Y : CellLayerEntries D R T} {N : CoerciveNumbers} {B : ReductionEntries k}
    (h : CellSystemCondition D X R T Y N B) {q : Fin k → ℝ} (hq : q ∈ D.cert.params) :
    periodNorm (D.cert.defect q) < 3 / 1130 ∧ vecNorm (D.cert.targetGap q) < 5 / 14577 := by
  have hbudget := cell_system_fixed_defect_budget h hq
  have hnonneg := h.certificate.defect_nonneg q hq
  constructor
  · unfold periodNorm
    have hsquared := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (h.certificate.defect_l2 q hq)
    calc
      _ ≤ Real.sqrt (D.cert.defectBound q ^ 2) := Real.sqrt_le_sqrt hsquared
      _ = D.cert.defectBound q := Real.sqrt_sq hnonneg.1
      _ < _ := hbudget.1
  · have hsqrt : (129 : ℝ) ≤ Real.sqrt (D.pinWeight / D.coercivity) := by
      rw [h.cell.pinWeight_eq, h.cell.coercivity_eq]
      exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have hpin := hsqrt.trans h.coercivePin_ge
    have hnorm : 0 ≤ vecNorm (D.cert.targetGap q) := Real.sqrt_nonneg _
    have hprod := mul_le_mul_of_nonneg_right hpin hnorm
    have hdefect := mul_nonneg h.certificate.coerciveL2_nonneg hnonneg.1
    linarith [hbudget.2, hnonneg.2]

#print axioms cell_system_fixed_defect_budget
#print axioms cell_system_fixed_residual_and_pin

end ClayNavierStokesBridge
