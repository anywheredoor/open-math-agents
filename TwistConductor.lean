import Mathlib

/-! Conductor growth in the functional equation for complex twists of rational
elliptic-curve L-functions. The absolute value of the uncompleted functional
equation has the form `‖Fₙ(1+x)‖ = C(x) Qₙ^(-x) ‖Gₙ(1-x)‖`. This file records
what this identity permits as the conductors grow. -/

namespace BSD.TwistConductor

open Filter Set
open scoped Topology

/-- Boundedness at the reflected point forces decay on the right of the center. -/
theorem tendsto_zero_of_bounded_reflection
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {x C : ℝ} (hx : 0 < x)
    (hC : 0 ≤ C) {a b : ℕ → ℂ}
    (heq : ∀ᶠ n in atTop, ‖a n‖ = C * Q n ^ (-x) * ‖b n‖)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, ‖b n‖ ≤ M) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  have hmajor : Tendsto (fun n => (C * Q n ^ (-x)) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_mul] using
      (((tendsto_rpow_neg_atTop hx).comp hQ).const_mul C).mul_const M
  apply squeeze_zero_norm' _ hmajor
  filter_upwards [heq, hM, hQ.eventually (eventually_ge_atTop (0 : ℝ))] with n he hn hqn
  rw [he]
  exact mul_le_mul_of_nonneg_left hn (mul_nonneg hC (Real.rpow_nonneg hqn _))

/-- A nonzero limit at a fixed point to the right forces the uncompleted
reflected values to diverge in modulus. -/
theorem reflected_norm_tendsto_atTop_of_nonzero_limit
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {x C : ℝ} (hx : 0 < x)
    (hC : 0 < C) {a b : ℕ → ℂ} {v : ℝ} (hv : 0 < v)
    (heq : ∀ᶠ n in atTop, ‖a n‖ = C * Q n ^ (-x) * ‖b n‖)
    (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 v)) :
    Tendsto (fun n => ‖b n‖) atTop atTop := by
  have hc : 0 < v / 2 / C := div_pos (half_pos hv) hC
  have hpow : Tendsto (fun n => Q n ^ x) atTop atTop := (tendsto_rpow_atTop hx).comp hQ
  have ht : Tendsto (fun n => v / 2 / C * Q n ^ x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr hpow
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [heq, ha.eventually (Ioi_mem_nhds (half_lt_self hv)),
    hQ.eventually (eventually_gt_atTop (0 : ℝ))] with n he hl hqn
  have hpos : 0 < Q n ^ x := Real.rpow_pos_of_pos hqn _
  have hratio : ‖b n‖ = ‖a n‖ / C * Q n ^ x := by
    rw [he, Real.rpow_neg hqn.le]
    field_simp [hC.ne', hpos.ne']
  rw [hratio]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show v / 2 < ‖a n‖ from hl).le hC.le) hpos.le

/-- In a fixed neighborhood of the center, right-side pointwise convergence
and reflected pointwise boundedness force an analytic limit germ to be zero. -/
theorem analytic_limit_germ_zero
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    {F G : ℕ → ℂ → ℂ} {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1)
    (C : ℝ → ℝ) (hC : ∀ x, 0 < x → x < δ → 0 ≤ C x)
    (heq : ∀ x : ℝ, 0 < x → x < δ → ∀ᶠ n in atTop,
      ‖F n (1 + x)‖ = C x * Q n ^ (-x) * ‖G n (1 - x)‖)
    (hbound : ∀ x : ℝ, 0 < x → x < δ → ∃ M : ℝ, ∀ᶠ n in atTop, ‖G n (1 - x)‖ ≤ M)
    (hlim : ∀ x : ℝ, 0 < x → x < δ → Tendsto (fun n => F n (1 + x)) atTop (𝓝 (L (1 + x)))) :
    ∀ᶠ z in 𝓝 (1 : ℂ), L z = 0 := by
  have hright (x : ℝ) (hx : 0 < x) (hxδ : x < δ) : L (1 + x) = 0 :=
    tendsto_nhds_unique (hlim x hx hxδ)
      (tendsto_zero_of_bounded_reflection hQ hx (hC x hx hxδ) (heq x hx hxδ) (hbound x hx hxδ))
  have hnear : Tendsto (fun x : ℝ => (1 : ℂ) + x) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun x : ℝ => (1 : ℂ) + x) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hpos : 0 < x := hx
      have hnonzero : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      exact mem_compl_singleton_iff.mpr (by simpa using hnonzero)
  apply hL.eventually_eq_zero_or_eventually_ne_zero.resolve_right
  intro hne
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hnear.eventually hne, self_mem_nhdsWithin, hlt] with x hnz hx hxδ
    exact hnz (hright x hx hxδ)
  exact (inferInstance : (𝓝[>] (0 : ℝ)).NeBot).ne (eventually_false_iff_eq_bot.mp this)

/-- Balancing each scale by its own conductor removes the exponential factor
at a reflected pair of points separated from the center by `u / log Q`. -/
theorem balanced_reflection_on_log_scale
    {Q C : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (u : ℝ) {a b : ℕ → ℂ}
    (heq : ∀ᶠ n in atTop, ‖a n‖ = C n * Q n ^ (-(u / Real.log (Q n))) * ‖b n‖) :
    ∀ᶠ n in atTop, Real.exp (u / 2) * ‖a n‖ = C n * (Real.exp (-u / 2) * ‖b n‖) := by
  filter_upwards [heq, hQ.eventually (eventually_gt_atTop (1 : ℝ))] with n he hn
  have hn' : 0 < Q n := zero_lt_one.trans hn
  have hp : Q n ^ (-(u / Real.log (Q n))) = Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hn']
    congr 1
    field_simp [(Real.log_pos hn).ne']
  rw [he, hp]
  calc
    _ = C n * ((Real.exp (u / 2) * Real.exp (-u)) * ‖b n‖) := by ring
    _ = _ := by rw [← Real.exp_add, show u / 2 + -u = -u / 2 by ring]

/-- On the shrinking `1 / log Q` scale, conjugate-side limits of equal nonzero
modulus still cannot match a nonzero Taylor monomial for the untwisted function.
The gamma-factor quotient is represented by `C`, which tends to one. -/
theorem no_equal_nonzero_modulus_limits_on_log_scale
    {Q C : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (hC : Tendsto C atTop (𝓝 1))
    {u : ℝ} (hu : 0 < u) {a b : ℕ → ℂ} {v : ℝ} (hv : 0 < v)
    (heq : ∀ᶠ n in atTop, ‖a n‖ = C n * Q n ^ (-(u / Real.log (Q n))) * ‖b n‖)
    (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 v))
    (hb : Tendsto (fun n => ‖b n‖) atTop (𝓝 v)) : False := by
  have hp : ∀ᶠ n in atTop, Q n ^ (-(u / Real.log (Q n))) = Real.exp (-u) := by
    filter_upwards [hQ.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
    have hn' : 0 < Q n := zero_lt_one.trans hn
    rw [Real.rpow_def_of_pos hn']
    congr 1
    field_simp [(Real.log_pos hn).ne']
  have h := (hC.mul_const (Real.exp (-u))).mul hb
  have hresult : Tendsto (fun n => ‖a n‖) atTop (𝓝 (Real.exp (-u) * v)) := by
    simpa only [one_mul] using h.congr' (by
      filter_upwards [heq, hp] with n he hn
      rw [he, hn])
  have he := tendsto_nhds_unique ha hresult
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have : Real.exp (-u) * v < v := by simpa using mul_lt_mul_of_pos_right hlt hv
  exact this.ne he.symm

end BSD.TwistConductor

#print axioms BSD.TwistConductor.analytic_limit_germ_zero
#print axioms BSD.TwistConductor.reflected_norm_tendsto_atTop_of_nonzero_limit
#print axioms BSD.TwistConductor.balanced_reflection_on_log_scale
#print axioms BSD.TwistConductor.no_equal_nonzero_modulus_limits_on_log_scale
