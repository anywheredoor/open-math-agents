import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2

/-! A fixed sequence of finite tests for the weight-two Mellin moments used in
the higher-rank rational Birch and Swinnerton-Dyer reduction. -/

namespace BSD.MellinDiagonal

open Filter MeasureTheory Set
open scoped Topology BigOperators
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2

def denominator (j cutoff : ℕ) : ℕ := (cutoff + 1) ^ (j + 5)

noncomputable def mesh (j cutoff : ℕ) : ℝ := (denominator j cutoff : ℝ)⁻¹

noncomputable def grid (j cutoff i : ℕ) : ℝ := 1 + (i : ℝ) * mesh j cutoff

noncomputable def moment (a : ℕ → ℝ) (α : ℝ) (j : ℕ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), (Real.log t) ^ j *
    ∑' n : ℕ, a n * Real.exp (-(α * ((n : ℝ) + 1)) * t)

noncomputable def approximation (a : ℕ → ℝ) (α : ℝ) (j cutoff : ℕ) : ℝ :=
  ∑ n ∈ Finset.range cutoff, a n *
    ∑ i ∈ Finset.range (cutoff * denominator j cutoff),
      mesh j cutoff * ((Real.log (grid j cutoff i)) ^ j *
        Real.exp (-(α * ((n : ℝ) + 1)) * grid j cutoff (i + 1)))

noncomputable def error (α : ℝ) (j cutoff : ℕ) : ℝ :=
  let B := (j.factorial : ℝ) * (2 / α) ^ (j + 1)
  let q := Real.exp (-α / 2)
  let T := (cutoff : ℝ) + 1
  B * q ^ cutoff / (1 - q) + 2 / T + T ^ 4 * B * Real.exp (-α * T / 2)

private theorem mesh_pos (j cutoff : ℕ) : 0 < mesh j cutoff := by
  unfold mesh denominator
  positivity

private theorem grid_end (j cutoff : ℕ) :
    grid j cutoff (cutoff * denominator j cutoff) = (cutoff : ℝ) + 1 := by
  unfold grid mesh
  push_cast
  have h : (denominator j cutoff : ℝ) ≠ 0 := by unfold denominator; positivity
  rw [mul_assoc, mul_inv_cancel₀ h, mul_one, add_comm]

theorem approximation_error (a : ℕ → ℝ) {α : ℝ} (hα : 0 < α)
    (ha : ∀ n : ℕ, |a n| ≤ ((n : ℝ) + 1) ^ 3) {j : ℕ} (hj : 2 ≤ j) (cutoff : ℕ) :
    |moment a α j - approximation a α j cutoff| ≤ error α j cutoff := by
  let T : ℝ := (cutoff : ℝ) + 1
  let B : ℝ := (j.factorial : ℝ) * (2 / α) ^ (j + 1)
  let q : ℝ := Real.exp (-α / 2)
  let W : ℝ := ∑ n ∈ Finset.range cutoff, |a n|
  have hT : 1 ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) cutoff]
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hW : W ≤ T ^ 4 := calc
    _ ≤ ∑ _n ∈ Finset.range cutoff, T ^ 3 := by
      apply Finset.sum_le_sum
      intro n hn
      apply (ha n).trans
      have hn' : (n : ℝ) ≤ cutoff := by exact_mod_cast (Finset.mem_range.mp hn).le
      dsimp [T]
      gcongr
    _ = (cutoff : ℝ) * T ^ 3 := by simp
    _ ≤ T ^ 4 := by
      rw [show T ^ 4 = T * T ^ 3 from pow_succ' T 3]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hTpos.le _)
      change (cutoff : ℝ) ≤ (cutoff : ℝ) + 1
      linarith
  have hmesh : mesh j cutoff = (T ^ (j + 5))⁻¹ := by simp [mesh, denominator, T]
  have hlog : (Real.log T) ^ j ≤ T ^ j :=
    pow_le_pow_left₀ (Real.log_nonneg hT) (Real.log_le_self hTpos.le) j
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrectangle : T ^ 4 * (2 * mesh j cutoff * (Real.log T) ^ j) ≤ 2 / T := by
    calc
      _ ≤ T ^ 4 * (2 * mesh j cutoff * T ^ j) := by
        gcongr
        exact mul_nonneg (by norm_num) (mesh_pos j cutoff).le
      _ = 2 / T := by
        rw [hmesh, pow_add]
        field_simp
  have hbound := discrete_moment_error a α hα ha j cutoff (cutoff * denominator j cutoff)
    hj (mesh_pos j cutoff)
  change |moment a α j - approximation a α j cutoff| ≤ B * q ^ cutoff / (1 - q) +
    W * (2 * mesh j cutoff * (Real.log (grid j cutoff (cutoff * denominator j cutoff))) ^ j +
      B * Real.exp (-α * grid j cutoff (cutoff * denominator j cutoff) / 2)) at hbound
  rw [grid_end] at hbound
  change |moment a α j - approximation a α j cutoff| ≤ B * q ^ cutoff / (1 - q) +
    2 / T + T ^ 4 * B * Real.exp (-α * T / 2)
  refine hbound.trans ?_
  calc
    _ ≤ B * q ^ cutoff / (1 - q) +
        T ^ 4 * (2 * mesh j cutoff * (Real.log T) ^ j + B * Real.exp (-α * T / 2)) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hW ?_)
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mesh_pos j cutoff).le)
        (pow_nonneg (Real.log_nonneg hT) _)) (mul_nonneg hB (Real.exp_pos _).le)
    _ ≤ _ := by rw [mul_add, mul_assoc (T ^ 4) B]; linarith only [hrectangle]

theorem error_tendsto_zero {α : ℝ} (hα : 0 < α) (j : ℕ) :
    Tendsto (error α j) atTop (𝓝 0) := by
  let B : ℝ := (j.factorial : ℝ) * (2 / α) ^ (j + 1)
  let q : ℝ := Real.exp (-α / 2)
  let T (k : ℕ) : ℝ := (k : ℝ) + 1
  let c : ℝ := α / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Tendsto (fun k : ℕ => B * q ^ k / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq).const_mul B).div_const (1 - q)
  have hrecip : Tendsto (fun k : ℕ => 2 / T k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hT).const_mul 2
  have hscaled : Tendsto (fun k : ℕ => c * T k) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr hT
  have hdecay : Tendsto (fun k : ℕ => (T k) ^ 4 * B * Real.exp (-α * T k / 2)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hscaled).const_mul (B / c ^ 4)
    simp only [mul_zero] at h
    refine h.congr fun k => ?_
    change B / c ^ 4 * ((c * T k) ^ 4 * Real.exp (-(c * T k))) = _
    rw [show -(c * T k) = -α * T k / 2 by dsimp [c]; ring, mul_pow]
    field_simp [hc.ne']
  change Tendsto (fun k : ℕ => B * q ^ k / (1 - q) + 2 / T k +
    (T k) ^ 4 * B * Real.exp (-α * T k / 2)) atTop (𝓝 0)
  simpa only [zero_add] using (hgeom.add hrecip).add hdecay

/-- Once the exact moment is nonzero, every sufficiently large diagonal test gives a strict
certificate. A zero moment cannot give a strict certificate at any cutoff. -/
theorem moment_ne_zero_iff_eventually_certificate (a : ℕ → ℝ) {α : ℝ} (hα : 0 < α)
    (ha : ∀ n : ℕ, |a n| ≤ ((n : ℝ) + 1) ^ 3) {j : ℕ} (hj : 2 ≤ j) :
    moment a α j ≠ 0 ↔ ∀ᶠ cutoff in atTop, error α j cutoff < |approximation a α j cutoff| := by
  constructor
  · intro h
    have habs := abs_pos.mpr h
    filter_upwards [(error_tendsto_zero hα j).eventually
      (gt_mem_nhds (half_pos habs))] with cutoff hsmall
    have hb := approximation_error a hα ha hj cutoff
    have ht := abs_sub_le (moment a α j) (approximation a α j cutoff) 0
    simp only [sub_zero] at ht
    change error α j cutoff < |moment a α j| / 2 at hsmall
    linarith only [hb, ht, hsmall]
  · intro h hzero
    obtain ⟨cutoff, hc⟩ := h.exists
    have hb := approximation_error a hα ha hj cutoff
    rw [hzero, zero_sub, abs_neg] at hb
    exact (not_lt_of_ge hb) hc

theorem moment_ne_zero_iff_certificate (a : ℕ → ℝ) {α : ℝ} (hα : 0 < α)
    (ha : ∀ n : ℕ, |a n| ≤ ((n : ℝ) + 1) ^ 3) {j : ℕ} (hj : 2 ≤ j) :
    moment a α j ≠ 0 ↔ ∃ cutoff : ℕ, error α j cutoff < |approximation a α j cutoff| := by
  refine ⟨fun h => ((moment_ne_zero_iff_eventually_certificate a hα ha hj).mp h).exists, ?_⟩
  rintro ⟨cutoff, certificate⟩ hzero
  have hb := approximation_error a hα ha hj cutoff
  rw [hzero, zero_sub, abs_neg] at hb
  exact (not_lt_of_ge hb) certificate

/-- The finite tests detect a central derivative of the completed function in the parity
allowed by its functional equation. -/
theorem completed_derivative_ne_zero_iff_certificate
    (E : WeierstrassCurve.Affine ℚ) {α : ℝ} (hα : 0 < α) {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hFourier : ∀ t : ℝ, 0 < t → (P.f t).re =
      ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t))
    {j : ℕ} (hj : 2 ≤ j) :
    iteratedDeriv j P.Λ 1 ≠ 0 ↔ (1 + P.ε * (-1 : ℂ) ^ j) ≠ 0 ∧
      ∃ cutoff : ℕ, error α j cutoff <
        |approximation (fun n => (E.LFunction (n + 1) : ℝ)) α j cutoff| := by
  let a (n : ℕ) : ℝ := E.LFunction (n + 1)
  have ha (n : ℕ) : |a n| ≤ ((n : ℝ) + 1) ^ 3 := by
    calc
      _ ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := elliptic_coefficient_bound E (n + 1)
      _ ≤ _ := by
        push_cast
        exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide)
  have hTail : (∫ t in Ioi (1 : ℝ), Real.log t ^ j • P.f t) = (moment a α j : ℂ) := by
    unfold moment
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (show 1 < t from ht)
    apply Complex.ext
    · rw [Complex.smul_re, Complex.ofReal_re, hFourier t ht0]
      rfl
    · rw [Complex.smul_im, Complex.ofReal_im, hReal t ht0, smul_zero]
  rw [central_derivative_eq_tail_logMoment hP hk hSelf j, hTail, mul_ne_zero_iff,
    Complex.ofReal_ne_zero, moment_ne_zero_iff_certificate a hα ha hj]

/-- A local nonvanishing completion factor preserves the central order. With a double
central zero, the tests for derivative orders two through the rational rank detect
exactly the proposed upper bound on analytic rank. -/
theorem order_le_rank_iff_certificate
    (E : WeierstrassCurve.Affine ℚ) {α : ℝ} (hα : 0 < α) {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hFourier : ∀ t : ℝ, 0 < t → (P.f t).re =
      ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t))
    {L G : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hG : AnalyticAt ℂ G 1) (hG₁ : G 1 ≠ 0)
    (hprod : P.Λ =ᶠ[𝓝 (1 : ℂ)] G * L)
    (hvanish : ∀ j < 2, iteratedDeriv j L 1 = 0) :
    analyticOrderAt L 1 ≤ (Module.finrank ℤ E.Point : ℕ∞) ↔
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ Module.finrank ℤ E.Point ∧ (1 + P.ε * (-1 : ℂ) ^ j) ≠ 0 ∧
        ∃ cutoff : ℕ, error α j cutoff <
          |approximation (fun n => (E.LFunction (n + 1) : ℝ)) α j cutoff| := by
  have hΛ : AnalyticAt ℂ P.Λ 1 := hP.differentiable_Λ.analyticAt 1
  have hord : analyticOrderAt P.Λ 1 = analyticOrderAt L 1 := by
    rw [analyticOrderAt_congr hprod, analyticOrderAt_mul hG hL,
      hG.analyticOrderAt_eq_zero.mpr hG₁, zero_add]
  have hlow : ∀ j < 2, iteratedDeriv j P.Λ 1 = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp
    rw [hord]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hL).mpr hvanish
  let r : ℕ := Module.finrank ℤ E.Point
  rw [← hord]
  constructor
  · intro bound
    by_contra! noCertificate
    have vanish : (↑(r + 1) : ℕ∞) ≤ analyticOrderAt P.Λ 1 := by
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mpr
      intro j hj
      by_cases small : j < 2
      · exact hlow j small
      · by_contra nonzero
        obtain ⟨hparity, cutoff, hcert⟩ := (completed_derivative_ne_zero_iff_certificate E hα hP hk hSelf
          hReal hFourier (by omega)).mp nonzero
        exact (not_le_of_gt hcert) (noCertificate j (by omega) (by omega) hparity cutoff)
    exact (not_lt_of_ge bound) ((by exact_mod_cast Nat.lt_succ_self r :
      (r : ℕ∞) < (↑(r + 1) : ℕ∞)).trans_le vanish)
  · rintro ⟨j, hj, hr, hparity, hcert⟩
    have hn := (completed_derivative_ne_zero_iff_certificate E hα hP hk hSelf
      hReal hFourier hj).mpr ⟨hparity, hcert⟩
    apply le_of_not_gt
    intro above
    have hstep : (↑(j + 1) : ℕ∞) ≤ analyticOrderAt P.Λ 1 := by
      have hlt : (j : ℕ∞) < analyticOrderAt P.Λ 1 := lt_of_le_of_lt (by exact_mod_cast hr) above
      rw [Nat.cast_add, Nat.cast_one]
      exact (ENat.add_one_le_iff (show (j : ℕ∞) ≠ ⊤ by simp)).mpr hlt
    exact hn ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp hstep j (Nat.lt_succ_self j))

/-- After a double central zero, rank equality holds exactly when every test below the
rational rank is inconclusive in the allowed parity and a test at the rank is strict. -/
theorem order_eq_rank_iff_certificates
    (E : WeierstrassCurve.Affine ℚ) {α : ℝ} (hα : 0 < α) {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hFourier : ∀ t : ℝ, 0 < t → (P.f t).re =
      ∑' n : ℕ, (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t))
    {L G : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hG : AnalyticAt ℂ G 1) (hG₁ : G 1 ≠ 0)
    (hprod : P.Λ =ᶠ[𝓝 (1 : ℂ)] G * L)
    (hvanish : ∀ j < 2, iteratedDeriv j L 1 = 0) :
    let r := Module.finrank ℤ E.Point
    let a (n : ℕ) : ℝ := E.LFunction (n + 1)
    analyticOrderAt L 1 = (r : ℕ∞) ↔
      (∀ j : ℕ, 2 ≤ j → j < r → (1 + P.ε * (-1 : ℂ) ^ j) ≠ 0 →
        ∀ cutoff : ℕ, |approximation a α j cutoff| ≤ error α j cutoff) ∧
      (2 ≤ r ∧ (1 + P.ε * (-1 : ℂ) ^ r) ≠ 0 ∧
        ∃ cutoff : ℕ, error α r cutoff < |approximation a α r cutoff|) := by
  intro r a
  have hΛ : AnalyticAt ℂ P.Λ 1 := hP.differentiable_Λ.analyticAt 1
  have hord : analyticOrderAt P.Λ 1 = analyticOrderAt L 1 := by
    rw [analyticOrderAt_congr hprod, analyticOrderAt_mul hG hL,
      hG.analyticOrderAt_eq_zero.mpr hG₁, zero_add]
  have hlow : ∀ j < 2, iteratedDeriv j P.Λ 1 = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp
    rw [hord]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hL).mpr hvanish
  have hcertificate (j : ℕ) (hj : 2 ≤ j) :=
    completed_derivative_ne_zero_iff_certificate E hα hP hk hSelf hReal hFourier hj
  rw [← hord, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hΛ]
  constructor
  · rintro ⟨hbelow, hleading⟩
    have hr : 2 ≤ r := Nat.le_of_not_gt (fun h => hleading (hlow r h))
    refine ⟨?_, hr, (hcertificate r hr).mp hleading⟩
    intro j hj hjr hparity cutoff
    exact le_of_not_gt (fun h => (hcertificate j hj).mpr ⟨hparity, cutoff, h⟩ (hbelow j hjr))
  · rintro ⟨hbelow, hr, hparity, hleading⟩
    refine ⟨?_, (hcertificate r hr).mpr ⟨hparity, hleading⟩⟩
    intro j hjr
    by_cases small : j < 2
    · exact hlow j small
    · by_contra nonzero
      obtain ⟨hparity, cutoff, hcert⟩ := (hcertificate j (Nat.le_of_not_gt small)).mp nonzero
      exact (not_le_of_gt hcert) (hbelow j (Nat.le_of_not_gt small) hjr hparity cutoff)

/-- An entire continuation witnesses the weak BSD proposition precisely when its own
central analytic order is the rank. The existential meromorphic representative in the
upstream statement cannot change this order. -/
theorem weakBSD_iff_order_eq_rank (E : WeierstrassCurve.Affine ℚ) {L : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      analyticOrderAt L 1 = (Module.finrank ℤ E.Point : ℕ∞) := by
  have hLm := hL.hasMeromorphicContinuation
  have hOrder : WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ) := by
    refine ⟨?_, fun h => ⟨L, hLm, h⟩⟩
    rintro ⟨F, hF, hFOrder⟩
    rwa [meromorphicOrderAt_congr (hLm.unique hF 1)]
  rw [hOrder, (hL.1 1).meromorphicOrderAt_eq]
  change (analyticOrderAt L 1).map (Nat.cast : ℕ → ℤ) =
    (((Module.finrank ℤ E.Point : ℕ) : ℤ) : WithTop ℤ) ↔ _
  rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ) (Module.finrank ℤ E.Point), ENat.map_natCast_inj]

/-- Shrinking real enclosures eventually detect the first nonzero Taylor coefficient.
Every preceding coefficient remains enclosed by an interval containing zero. -/
theorem first_certified_coefficient_eventually {C : ℕ → ℝ} {lo hi : ℕ → ℕ → ℝ} {r : ℕ}
    (hzero : ∀ k < r, C k = 0) (hleading : C r ≠ 0)
    (hbounds : ∀ n k, lo n k ≤ C k ∧ C k ≤ hi n k)
    (hwidth : Tendsto (fun n => hi n r - lo n r) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, r ≤ n ∧ (0 < lo n r ∨ hi n r < 0) ∧
      ∀ k < r, lo n k ≤ 0 ∧ 0 ≤ hi n k := by
  have hsmall := (tendsto_order.1 hwidth).2 |C r| (abs_pos.2 hleading)
  filter_upwards [hsmall, eventually_ge_atTop r] with n hn hnr
  refine ⟨hnr, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hleading with hneg | hpos
    · right
      rw [abs_of_neg hneg] at hn
      linarith only [hn, (hbounds n r).1]
    · left
      rw [abs_of_pos hpos] at hn
      linarith only [hn, (hbounds n r).2]
  · intro k hk
    simpa only [hzero k hk] using hbounds n k

end BSD.MellinDiagonal

#print axioms BSD.MellinDiagonal.approximation_error
#print axioms BSD.MellinDiagonal.error_tendsto_zero
#print axioms BSD.MellinDiagonal.order_le_rank_iff_certificate
#print axioms BSD.MellinDiagonal.order_eq_rank_iff_certificates
#print axioms BSD.MellinDiagonal.weakBSD_iff_order_eq_rank
#print axioms BSD.MellinDiagonal.first_certified_coefficient_eventually
