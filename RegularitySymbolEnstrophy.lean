import Breakdown.Uniqueness.RegCurveAuxPointwise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Real Breakdown Breakdown.Freq Breakdown.SmoothFlow
open scoped ENNReal Topology

noncomputable section

namespace ClayNavierStokesRegularity

private theorem frequency_enstrophy_le {T : ℝ} (hT : 0 < T) {F : ℝ → Space → CSpace}
    (hVar : IsVarConstSymbol F 0 T) (ξ : Space)
    (hN : ContinuousOn (fun t => nonlinSymbol (F t) ξ) (Icc 0 T)) :
    ENNReal.ofReal (‖ξ‖ ^ 2) * ‖F T ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖ξ‖ ^ 2) * ‖F 0 ξ‖ₑ ^ 2 +
        ∫⁻ s in Icc 0 T, ‖nonlinSymbol (F s) ξ‖ₑ ^ 2 := by
  let n := fun t => nonlinSymbol (F t) ξ
  let c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
  let E := fun t => ‖ξ‖ ^ 2 * ‖F t ξ‖ ^ 2
  let g := fun t => ‖ξ‖ ^ 2 * (2 * (-c * ‖F t ξ‖ ^ 2 + inner ℝ (F t ξ) (n t)))
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s => F s ξ)
      ((-c) • F t ξ + n t) (Icc 0 T) t := by
    have h := hasDerivWithinAt_apply_of_varConst hT hVar hN ht
    convert h using 1
    rw [← Complex.coe_smul]
    simp [c, n]
  have hcont : ContinuousOn (fun t => F t ξ) (Icc 0 T) :=
    fun t ht => (hD t ht).continuousWithinAt
  have hEc : ContinuousOn E (Icc 0 T) := continuousOn_const.mul (hcont.norm.pow 2)
  have hgc : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_const.mul (hcont.norm.pow 2)).add (hcont.inner hN)))
  have hNc : ContinuousOn (fun t => ‖n t‖ ^ 2) (Icc 0 T) := hN.norm.pow 2
  have hED (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (g t) (Icc 0 T) t := by
    simpa only [E, g, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] using
      (hD t ht).norm_sq.const_mul (‖ξ‖ ^ 2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hEc
    (fun t ht => ((hED t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) (hgc.intervalIntegrable_of_Icc hT.le)
  have hpoint (t : ℝ) : g t ≤ ‖n t‖ ^ 2 := by
    have hinner := mul_le_mul_of_nonneg_left (real_inner_le_norm (F t ξ) (n t))
      (show 0 ≤ 2 * ‖ξ‖ ^ 2 by positivity)
    have hπ : 0 ≤ 8 * π ^ 2 - 1 := by nlinarith [Real.pi_gt_three]
    have hdiss := mul_nonneg hπ (sq_nonneg (‖ξ‖ ^ 2 * ‖F t ξ‖))
    have hsq := sq_nonneg (‖ξ‖ ^ 2 * ‖F t ξ‖ - ‖n t‖)
    dsimp [g, c]
    nlinarith only [hinner, hdiss, hsq]
  have hI := intervalIntegral.integral_mono_on (μ := volume) hT.le (hgc.intervalIntegrable_of_Icc hT.le)
    (hNc.intervalIntegrable_of_Icc hT.le) (fun t _ => hpoint t)
  have hreal : E T ≤ E 0 + ∫ s in (0 : ℝ)..T, ‖n s‖ ^ 2 := by linarith
  have hn (s : ℝ) : ‖n s‖ₑ ^ 2 = ENNReal.ofReal (‖n s‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have he (s : ℝ) : ENNReal.ofReal (‖ξ‖ ^ 2) * ‖F s ξ‖ₑ ^ 2 = ENNReal.ofReal (E s) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  change _ ≤ _ + ∫⁻ s in Icc 0 T, ‖n s‖ₑ ^ 2
  simp only [he, hn]
  have hConvert : ∫⁻ s in Icc 0 T, ENNReal.ofReal (‖n s‖ ^ 2) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..T, ‖n s‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hNc.integrableOn_Icc (ae_of_all _ fun _ => sq_nonneg _)]
  rw [hConvert,
    ← ENNReal.ofReal_add (by dsimp [E]; positivity)
      (intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A frequencywise Young inequality absorbs the derivative in the nonlinear
energy pairing before the integration in space and time. -/
theorem homNormSq_one_le_initial_add_nonlin {T : ℝ} (hT : 0 < T) {F : ℝ → Space → CSpace}
    (hInitial : AEStronglyMeasurable (F 0) volume) (hVar : IsVarConstSymbol F 0 T)
    (hTime : ∀ ξ, ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 T))
    (hJoint : AEMeasurable (fun p : ℝ × Space => ‖nonlinSymbol (F p.1) p.2‖ₑ)
      ((volume.restrict (Icc 0 T)).prod volume)) :
    homNormSq 1 (F T) ≤ homNormSq 1 (F 0) +
      ∫⁻ s in Icc 0 T, ∫⁻ ξ, ‖nonlinSymbol (F s) ξ‖ₑ ^ 2 := by
  have hN := hJoint.pow_const 2
  have hM : AEMeasurable (fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ 2) * ‖F 0 ξ‖ₑ ^ 2) volume :=
    (continuous_norm.pow 2).measurable.ennreal_ofReal.aemeasurable.mul (hInitial.enorm.pow_const 2)
  unfold homNormSq
  norm_num only [Nat.reduceMul]
  rw [lintegral_lintegral_swap (f := fun s ξ => ‖nonlinSymbol (F s) ξ‖ₑ ^ 2) hN,
    ← lintegral_add_left' hM]
  exact lintegral_mono fun ξ => frequency_enstrophy_le hT hVar ξ (hTime ξ)

theorem le_mul_exp_of_integral_bound {T A K : ℝ} {z : ℝ → ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hz : ContinuousOn z (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, z t ≤ A + ∫ s in (0 : ℝ)..t, K * z s) :
    ∀ t ∈ Icc 0 T, z t ≤ A * Real.exp (K * t) := by
  let J := fun t => A + ∫ s in (0 : ℝ)..t, K * z s
  let g := fun t => J t * Real.exp (-K * t)
  have hzK : ContinuousOn (fun s => K * z s) (Icc 0 T) := continuousOn_const.mul hz
  have hzInt : IntegrableOn (fun s => K * z s) (uIcc (0 : ℝ) T) volume := by
    rw [uIcc_of_le hT]
    exact hzK.integrableOn_Icc
  have hJc : ContinuousOn J (Icc 0 T) := by
    refine continuousOn_const.add ?_
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval hzInt
  have hg : ContinuousOn g (Icc 0 T) :=
    hJc.mul ((continuous_const.mul continuous_id).rexp.continuousOn)
  have hD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt J (K * z t) t := by
    have hsub := Icc_subset_Icc (le_rfl : (0 : ℝ) ≤ 0) ht.2.le
    have hI : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, K * z s) (K * z t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hzK.mono hsub).intervalIntegrable_of_Icc ht.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hzK.mono Ioo_subset_Icc_self) t ht)
        (hzK.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact hI.const_add A
  have hG : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg
      (f' := fun t => (K * z t) * Real.exp (-K * t) + J t * (Real.exp (-K * t) * (-K))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hExp : HasDerivAt (fun x : ℝ => Real.exp (-K * x)) (Real.exp (-K * t) * (-K)) t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-K)).exp
      exact ((hD t ht).mul hExp).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hle : z t ≤ J t := h t (Ioo_subset_Icc_self ht)
      nlinarith only [mul_nonneg (mul_nonneg hK (Real.exp_pos (-K * t)).le) (sub_nonneg.2 hle)]
  intro t ht
  have hA : g t ≤ A := by simpa [g, J] using hG ⟨le_rfl, hT⟩ ht ht.1
  have hEq : g t * Real.exp (K * t) = J t := by
    dsimp [g]
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  refine (h t ht).trans ?_
  change J t ≤ _
  rw [← hEq]
  exact mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

/-- The homogeneous enstrophy remains uniformly finite on a half-open lifespan
when squared nonlinear forcing is bounded by a fixed multiple of enstrophy. -/
theorem homNormSq_one_bounded_of_nonlin_control {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {F : ℝ → Space → CSpace} (hInitial : AEStronglyMeasurable (F 0) volume)
    (hFin : ∀ t ∈ Ico 0 T, homNormSq 1 (F t) < ⊤)
    (hCont : ∀ b ∈ Ioo 0 T, ContinuousOn (fun t => (homNormSq 1 (F t)).toReal) (Icc 0 b))
    (hVar : ∀ b ∈ Ioo 0 T, IsVarConstSymbol F 0 b)
    (hTime : ∀ b ∈ Ioo 0 T, ∀ ξ, ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 b))
    (hJoint : ∀ b ∈ Ioo 0 T, AEMeasurable (fun p : ℝ × Space => ‖nonlinSymbol (F p.1) p.2‖ₑ)
      ((volume.restrict (Icc 0 b)).prod volume))
    (hNonlin : ∀ t ∈ Ico 0 T,
      (∫⁻ ξ, ‖nonlinSymbol (F t) ξ‖ₑ ^ 2) ≤ ENNReal.ofReal K * homNormSq 1 (F t)) :
    ∀ t ∈ Ico 0 T, homNormSq 1 (F t) ≤
      ENNReal.ofReal ((homNormSq 1 (F 0)).toReal * Real.exp (K * T)) := by
  let z := fun t => (homNormSq 1 (F t)).toReal
  have hReal (t : ℝ) (ht : t ∈ Ico 0 T) : homNormSq 1 (F t) = ENNReal.ofReal (z t) :=
    (ENNReal.ofReal_toReal (hFin t ht).ne).symm
  have hI (t : ℝ) (ht : t ∈ Ico 0 T) : z t ≤ z 0 + ∫ s in (0 : ℝ)..t, K * z s := by
    rcases eq_or_lt_of_le ht.1 with ht0 | hp
    · rw [← ht0, intervalIntegral.integral_same, add_zero]
    have hti : t ∈ Ioo 0 T := ⟨hp, ht.2⟩
    have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have hE := homNormSq_one_le_initial_add_nonlin hp hInitial (hVar t hti) (hTime t hti) (hJoint t hti)
    have hInt : ContinuousOn (fun s => K * z s) (Icc 0 t) :=
      continuousOn_const.mul (hCont t hti)
    have hInt0 (s : ℝ) : 0 ≤ K * z s := mul_nonneg hK ENNReal.toReal_nonneg
    have hCompare : ∫⁻ s in Icc 0 t, ∫⁻ ξ, ‖nonlinSymbol (F s) ξ‖ₑ ^ 2 ≤
        ∫⁻ s in Icc 0 t, ENNReal.ofReal (K * z s) := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
      have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      rw [ENNReal.ofReal_mul hK, ← hReal s hsT]
      exact hNonlin s hsT
    have hToReal : ∫⁻ s in Icc 0 t, ENNReal.ofReal (K * z s) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..t, K * z s) := by
      rw [intervalIntegral.integral_of_le hp.le, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hInt.integrableOn_Icc (ae_of_all _ hInt0)]
    have hE' := hE.trans (add_le_add (le_refl _) (hCompare.trans_eq hToReal))
    have hPos := intervalIntegral.integral_nonneg (μ := volume) hp.le (fun s _ => hInt0 s)
    rw [hReal t ht, hReal 0 h0T, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hPos] at hE'
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hPos)).1 hE'
  intro t ht
  have hb : (t + T) / 2 ∈ Ioo 0 T := by
    have ht0 := ht.1
    have htT := ht.2
    constructor <;> linarith
  have htb : t ∈ Icc 0 ((t + T) / 2) := ⟨ht.1, by linarith [ht.2]⟩
  have hB := le_mul_exp_of_integral_bound hb.1.le hK (hCont _ hb)
    (fun s hs => hI s ⟨hs.1, hs.2.trans_lt hb.2⟩) t htb
  rw [hReal t ht]
  exact ENNReal.ofReal_le_ofReal (hB.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2.le hK)) ENNReal.toReal_nonneg))

#print axioms homNormSq_one_le_initial_add_nonlin
#print axioms le_mul_exp_of_integral_bound
#print axioms homNormSq_one_bounded_of_nonlin_control

end ClayNavierStokesRegularity
