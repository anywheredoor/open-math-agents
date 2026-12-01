import Mathlib

/-! The sign pattern of the Mellin kernel for 234446.a1 and any finite
prefix of its Fourier coefficients leave the second central moment undetermined
unless one imposes an additional arithmetic constraint. -/

namespace BSD.MellinPerturbation

open MeasureTheory Set

private theorem integral_pos_of_continuous_nonneg {g : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ Ioi (1 : ℝ)) (hgu : 0 < g u)
    (hc : ContinuousOn g (Ioi 1)) (hi : IntegrableOn g (Ioi 1))
    (hn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t) :
    0 < ∫ t in Ioi (1 : ℝ), g t := by
  let s := Ioi (1 : ℝ) ∩ g ⁻¹' Ioi (0 : ℝ)
  have hs : IsOpen s := hc.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hm : 0 < volume s := hs.measure_pos volume ⟨u, hu, hgu⟩
  have hsub : s ⊆ Function.support g ∩ Ioi (1 : ℝ) := by
    rintro t ⟨ht, hp⟩
    exact ⟨ne_of_gt hp, ht⟩
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := 1))] with t ht
    exact hn t ht
  exact (setIntegral_pos_iff_support_of_nonneg_ae hae hi).mpr (hm.trans_le (measure_mono hsub))

private theorem integrable_mul_of_abs_le_one {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 1)) (hh : Continuous h)
    (hb : ∀ t > (1 : ℝ), |h t| ≤ 1) :
    IntegrableOn (fun t => h t * g t) (Ioi 1) := by
  refine hg.abs.mono' (hh.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb t ht)

private noncomputable def q (α t : ℝ) : ℝ := Real.exp (-(α * t))

private theorem q_pos (α t : ℝ) : 0 < q α t := Real.exp_pos _

private theorem q_anti {α : ℝ} (hα : 0 < α) : StrictAnti (q α) := by
  intro s t hst
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hst hα))

private theorem q_le_one {α t : ℝ} (hα : 0 < α) (ht : 1 < t) : q α t ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le (by linarith)))

private theorem continuous_q (α : ℝ) : Continuous (q α) := by
  unfold q
  fun_prop

private noncomputable def shape (α x y : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  q α t ^ m * ((q α t - q α x) * (q α t - q α y))

private theorem continuous_shape (α x y : ℝ) (m : ℕ) :
    Continuous (shape α x y m) := by
  exact ((continuous_q α).pow m).mul
    (((continuous_q α).sub continuous_const).mul ((continuous_q α).sub continuous_const))

private theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

private theorem shape_bounded {α x y : ℝ} (hα : 0 < α) (hx : 1 < x) (hy : 1 < y)
    (m : ℕ) {t : ℝ} (ht : 1 < t) : |shape α x y m t| ≤ 1 := by
  rw [shape, abs_mul, abs_mul, abs_pow, abs_of_pos (q_pos α t)]
  have hb (v : ℝ) (hv : 1 < v) : |q α t - q α v| ≤ 1 :=
    abs_sub_le_one (q_pos α t).le (q_le_one hα ht) (q_pos α v).le (q_le_one hα hv)
  have hp := pow_le_one₀ (q_pos α t).le (q_le_one hα ht) (n := m)
  exact mul_le_one₀ hp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_one₀ (hb x hx) (abs_nonneg _) (hb y hy))

/-- There is a perturbation polynomial in the Fourier parameter with an arbitrarily
large power of that parameter as a factor. It preserves the zeroth moment, keeps the
signs of the kernel for sufficiently small perturbations, and changes the weighted
moment by a nonzero amount. -/
theorem polynomial_preserves_mass_and_changes_moment {f w : ℝ → ℝ} {α x y u : ℝ}
    (hα : 0 < α) (hx : 1 < x) (hxy : x < y) (hyu : y < u)
    (hf : ContinuousOn f (Ioi 1)) (hw : ContinuousOn w (Ioi 1))
    (hmono : StrictMonoOn w (Ioi 1))
    (hleft : ∀ t ∈ Ioi (1 : ℝ), t ≤ x → 0 ≤ f t)
    (hmiddle : ∀ t : ℝ, x ≤ t → t ≤ y → f t ≤ 0)
    (hright : ∀ t : ℝ, y ≤ t → 0 ≤ f t) (hu : 0 < f u)
    (h0 : IntegrableOn f (Ioi 1))
    (h1 : IntegrableOn (fun t => w t * f t) (Ioi 1)) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < Real.exp (-α) ∧
      let H (t : ℝ) := Real.exp (-(α * t)) ^ m *
        ((Real.exp (-(α * t)) - Real.exp (-(α * x))) *
          (Real.exp (-(α * t)) - Real.exp (-(α * y)))) * (Real.exp (-(α * t)) - c)
      (∀ t > (1 : ℝ), |H t| ≤ 1) ∧
      (∫ t in Ioi (1 : ℝ), H t * f t) = 0 ∧
      (∫ t in Ioi (1 : ℝ), H t * (w t * f t)) < 0 := by
  let a := shape α x y m
  let g (t : ℝ) := a t * f t
  have hy := hx.trans hxy
  have hu' : u ∈ Ioi (1 : ℝ) := hy.trans hyu
  have hgc : ContinuousOn g (Ioi 1) := (continuous_shape α x y m).continuousOn.mul hf
  have hgi : IntegrableOn g (Ioi 1) :=
    integrable_mul_of_abs_le_one h0 (continuous_shape α x y m) (fun _ => shape_bounded hα hx hy m)
  have hgn (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ g t := by
    have ha := pow_nonneg (q_pos α t).le m
    change 0 ≤ (q α t ^ m * ((q α t - q α x) * (q α t - q α y))) * f t
    rw [mul_assoc]
    apply mul_nonneg ha
    by_cases htx : t ≤ x
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (q_anti hα |>.antitone htx))
        (sub_nonneg.mpr (q_anti hα |>.antitone (htx.trans hxy.le)))) (hleft t ht htx)
    · by_cases hty : t ≤ y
      · have hxt := (lt_of_not_ge htx).le
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (q_anti hα |>.antitone hxt))
            (sub_nonneg.mpr (q_anti hα |>.antitone hty))) (hmiddle t hxt hty)
      · have hyt := (lt_of_not_ge hty).le
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (q_anti hα |>.antitone (hxy.le.trans hyt)))
          (sub_nonpos.mpr (q_anti hα |>.antitone hyt))) (hright t hyt)
  have hgp (t : ℝ) (ht : y < t) (hft : 0 < f t) : 0 < g t := by
    exact mul_pos (mul_pos (pow_pos (q_pos α t) m)
      (mul_pos_of_neg_of_neg (sub_neg.mpr (q_anti hα (hxy.trans ht)))
        (sub_neg.mpr (q_anti hα ht)))) hft
  let A := ∫ t in Ioi (1 : ℝ), g t
  let B := ∫ t in Ioi (1 : ℝ), q α t * g t
  have hA : 0 < A := integral_pos_of_continuous_nonneg hu' (hgp u hyu hu) hgc hgi hgn
  have hqi : IntegrableOn (fun t => q α t * g t) (Ioi 1) :=
    integrable_mul_of_abs_le_one hgi (continuous_q α) (fun t ht => by
      simpa only [abs_of_pos (q_pos α t)] using q_le_one hα ht)
  have hB : 0 < B := integral_pos_of_continuous_nonneg hu' (mul_pos (q_pos α u) (hgp u hyu hu))
    ((continuous_q α).continuousOn.mul hgc) hqi (fun t ht => mul_nonneg (q_pos α t).le (hgn t ht))
  have hBA : B < q α 1 * A := by
    have hi : IntegrableOn (fun t => (q α 1 - q α t) * g t) (Ioi 1) := by
      have he : (fun t => (q α 1 - q α t) * g t) =
          (fun t => q α 1 * g t) - (fun t => q α t * g t) := by
        funext t
        exact sub_mul _ _ _
      rw [he]
      exact (hgi.const_mul (q α 1)).sub hqi
    have hp : 0 < ∫ t in Ioi (1 : ℝ), (q α 1 - q α t) * g t :=
      integral_pos_of_continuous_nonneg hu'
      (mul_pos (sub_pos.mpr (q_anti hα hu')) (hgp u hyu hu))
      ((continuousOn_const.sub (continuous_q α).continuousOn).mul hgc) hi
      (fun t ht => mul_nonneg (sub_nonneg.mpr ((q_anti hα).antitone ht.le)) (hgn t ht))
    simp_rw [sub_mul] at hp
    rw [integral_sub (hgi.const_mul _) hqi, integral_const_mul] at hp
    exact sub_pos.mp hp
  let c := B / A
  have hc : 0 < c := div_pos hB hA
  have hc' : c < q α 1 := (div_lt_iff₀ hA).mpr hBA
  let H (t : ℝ) := a t * (q α t - c)
  have hH : Continuous H := (continuous_shape α x y m).mul
    ((continuous_q α).sub continuous_const)
  have hbound (t : ℝ) (ht : 1 < t) : |H t| ≤ 1 := by
    have hcb : c ≤ 1 := hc'.le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by simpa using hα.le)))
    rw [show H t = a t * (q α t - c) by rfl, abs_mul]
    exact mul_le_one₀ (shape_bounded hα hx hy m ht) (abs_nonneg _)
      (abs_sub_le_one (q_pos α t).le (q_le_one hα ht) hc.le hcb)
  have hmass : (∫ t in Ioi (1 : ℝ), H t * f t) = 0 := by
    calc
      _ = ∫ t in Ioi (1 : ℝ), q α t * g t - c * g t := by
        congr 1
        funext t
        dsimp only [H, g]
        ring
      _ = B - c * A := by rw [integral_sub hqi (hgi.const_mul _), integral_const_mul]
      _ = 0 := by simp only [c, div_mul_cancel₀ _ hA.ne', sub_self]
  let t₀ := -(Real.log c) / α
  have hqt : q α t₀ = c := by
    have he : -(α * t₀) = Real.log c := by dsimp [t₀]; field_simp
    rw [q, he, Real.exp_log hc]
  have ht₀ : t₀ ∈ Ioi (1 : ℝ) := by
    by_contra h
    have hle : t₀ ≤ 1 := le_of_not_gt (fun ht => h ht)
    exact (not_le_of_gt hc') (hqt ▸ (q_anti hα).antitone hle)
  let d (t : ℝ) := -((w t - w t₀) * (q α t - c)) * g t
  have hdc : ContinuousOn d (Ioi 1) := by
    exact (((hw.sub continuousOn_const).mul
      ((continuous_q α).continuousOn.sub continuousOn_const)).neg).mul hgc
  have hd_eq (t : ℝ) : d t = w t₀ * (H t * f t) - H t * (w t * f t) := by
    dsimp only [d, H, g]
    ring
  have hHi := integrable_mul_of_abs_le_one h0 hH hbound
  have hHwi := integrable_mul_of_abs_le_one h1 hH hbound
  have hdi : IntegrableOn d (Ioi 1) := by
    rw [funext hd_eq]
    exact (hHi.const_mul (w t₀)).sub hHwi
  have hdn (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ d t := by
    apply mul_nonneg _ (hgn t ht)
    rw [neg_nonneg, ← hqt]
    by_cases h : t ≤ t₀
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono.monotoneOn ht ht₀ h))
        (sub_nonneg.mpr ((q_anti hα).antitone h))
    · have ht' := (lt_of_not_ge h).le
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmono.monotoneOn ht₀ ht ht'))
        (sub_nonpos.mpr ((q_anti hα).antitone ht'))
  have hdp (t : ℝ) (ht : y < t) (hne : t ≠ t₀) (hg' : 0 < f t) : 0 < d t := by
    have ht' : t ∈ Ioi (1 : ℝ) := hy.trans ht
    apply mul_pos _ (hgp t ht hg')
    rw [neg_pos, ← hqt]
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hmono ht' ht₀ h))
        (sub_pos.mpr (q_anti hα h))
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (hmono ht₀ ht' h))
        (sub_neg.mpr (q_anti hα h))
  have hpos : 0 < ∫ t in Ioi (1 : ℝ), d t := by
    have hopen : IsOpen (Ioi y ∩ f ⁻¹' Ioi 0) :=
      (hf.mono (fun _ ht => hy.trans ht)).isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hnon : (Ioi y ∩ f ⁻¹' Ioi 0).Nonempty := ⟨u, hyu, hu⟩
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ Ioi y ∩ f ⁻¹' Ioi 0, t ≠ t₀ := by
      by_contra! h
      have hsingle : Ioi y ∩ f ⁻¹' Ioi 0 = {t₀} := by
        apply Subset.antisymm (fun t ht => h t ht)
        obtain ⟨v, hv⟩ := hnon
        exact singleton_subset_iff.mpr (h v hv ▸ hv)
      exact not_isOpen_singleton t₀ (hsingle ▸ hopen)
    exact integral_pos_of_continuous_nonneg (hy.trans ht.1) (hdp t ht.1 hne ht.2) hdc hdi hdn
  have hmoment : (∫ t in Ioi (1 : ℝ), H t * (w t * f t)) < 0 := by
    simp_rw [hd_eq] at hpos
    rw [integral_sub (hHi.const_mul _) hHwi, integral_const_mul, hmass, mul_zero, zero_sub,
      neg_pos] at hpos
    exact hpos
  exact ⟨c, hc, by simpa [q] using hc', hbound, hmass, hmoment⟩

theorem multiplier_positive {H ε : ℝ} (hH : |H| ≤ 1) (hε : |ε| < 1) :
    0 < 1 + ε * H := by
  have hprod : |ε * H| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg ε) hH).trans_lt hε
  exact by linarith [(abs_lt.mp hprod).1]

theorem integral_perturbation {f H : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1))
    (hH : Continuous H) (hbound : ∀ t > (1 : ℝ), |H t| ≤ 1) (ε : ℝ) :
    (∫ t in Ioi (1 : ℝ), (1 + ε * H t) * f t) =
      (∫ t in Ioi (1 : ℝ), f t) + ε * (∫ t in Ioi (1 : ℝ), H t * f t) := by
  simp_rw [add_mul, one_mul, mul_assoc]
  rw [integral_add hf ((integrable_mul_of_abs_le_one hf hH hbound).const_mul ε),
    integral_const_mul]

/-- The correction can leave an arbitrarily long initial segment of the
Fourier expansion unchanged. -/
theorem coeff_perturbation {R : Type*} [CommRing R]
    (F P : PowerSeries R) {n m : ℕ} (hn : n < m) :
    PowerSeries.coeff n (F * (1 + PowerSeries.X ^ m * P)) = PowerSeries.coeff n F := by
  have he : F * (1 + PowerSeries.X ^ m * P) = F + PowerSeries.X ^ m * (F * P) := by ring
  rw [he, map_add, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hn), add_zero]

/-- The perturbation can preserve the initial coefficients and the functional
equation while failing a specific Euler product identity farther out. -/
theorem perturbation_breaks_hecke_product {F P : PowerSeries ℝ} {p : ℕ}
    (hp : 2 < p) (hF0 : PowerSeries.constantCoeff F = 0)
    (hF1 : PowerSeries.coeff 1 F = 1) (hP : PowerSeries.constantCoeff P ≠ 0)
    (hHecke : PowerSeries.coeff (2 * p) F =
      PowerSeries.coeff 2 F * PowerSeries.coeff p F) :
    let G := F * (1 + PowerSeries.X ^ (2 * p - 1) * P)
    PowerSeries.coeff (2 * p) G ≠ PowerSeries.coeff 2 G * PowerSeries.coeff p G := by
  let m := 2 * p - 1
  let G := F * (1 + PowerSeries.X ^ m * P)
  have hn : 2 * p - m = 1 := by dsimp [m]; omega
  have h2 : PowerSeries.coeff 2 G = PowerSeries.coeff 2 F :=
    coeff_perturbation F P (by dsimp [m]; omega)
  have hp' : PowerSeries.coeff p G = PowerSeries.coeff p F :=
    coeff_perturbation F P (by dsimp [m]; omega)
  have hchange : PowerSeries.coeff (2 * p) G =
      PowerSeries.coeff (2 * p) F + PowerSeries.constantCoeff P := by
    have he : G = F + PowerSeries.X ^ m * (F * P) := by dsimp [G]; ring
    rw [he, map_add, PowerSeries.coeff_X_pow_mul', if_pos (by dsimp [m]; omega), hn,
      PowerSeries.coeff_one_mul, hF0, hF1, mul_zero, one_mul, add_zero]
  change PowerSeries.coeff (2 * p) G ≠ _
  rw [hchange, h2, hp', ← hHecke]
  exact fun h => hP (by linarith)

theorem log_sq_strictMonoOn : StrictMonoOn (fun t : ℝ => Real.log t ^ 2) (Ioi 1) := by
  intro a ha b _ hab
  exact pow_lt_pow_left₀ (Real.log_lt_log (zero_lt_one.trans ha) hab)
    (Real.log_nonneg ha.le) (by decide)

/-- A real Fourier correction with any prescribed order of vanishing at the
cusp preserves the central value and every real kernel zero on the folded
integration interval. Its second central moment varies with nonzero slope. -/
theorem second_moment_varies_at_fixed_mass_and_zeros {f : ℝ → ℝ} {α x y u : ℝ}
    (hα : 0 < α) (hx : 1 < x) (hxy : x < y) (hyu : y < u)
    (hf : ContinuousOn f (Ioi 1))
    (hleft : ∀ t ∈ Ioi (1 : ℝ), t ≤ x → 0 ≤ f t)
    (hmiddle : ∀ t : ℝ, x ≤ t → t ≤ y → f t ≤ 0)
    (hright : ∀ t : ℝ, y ≤ t → 0 ≤ f t) (hu : 0 < f u)
    (h0 : IntegrableOn f (Ioi 1))
    (h2 : IntegrableOn (fun t => Real.log t ^ 2 * f t) (Ioi 1)) (m : ℕ) :
    ∃ c Δ : ℝ, Δ < 0 ∧
      let H (t : ℝ) := Real.exp (-(α * t)) ^ m *
        ((Real.exp (-(α * t)) - Real.exp (-(α * x))) *
          (Real.exp (-(α * t)) - Real.exp (-(α * y)))) * (Real.exp (-(α * t)) - c)
      ∀ ε : ℝ, |ε| < 1 →
        let g (t : ℝ) := (1 + ε * H t) * f t
        (∀ t > (1 : ℝ), 0 < 1 + ε * H t) ∧
        (∫ t in Ioi (1 : ℝ), g t) = (∫ t in Ioi (1 : ℝ), f t) ∧
        (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * g t) =
          (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * f t) + ε * Δ := by
  have hlog : ContinuousOn (fun t : ℝ => Real.log t ^ 2) (Ioi 1) :=
    (Real.continuousOn_log.mono fun _ ht =>
      mem_compl_singleton_iff.mpr ((zero_lt_one.trans ht).ne')).pow 2
  obtain ⟨c, _, _, hc⟩ := polynomial_preserves_mass_and_changes_moment
    hα hx hxy hyu hf hlog log_sq_strictMonoOn hleft hmiddle hright hu h0 h2 m
  let H (t : ℝ) := shape α x y m t * (q α t - c)
  obtain ⟨hb, hm, hd⟩ := hc
  have hH : Continuous H := (continuous_shape α x y m).mul
    ((continuous_q α).sub continuous_const)
  refine ⟨c, _, hd, fun ε hε => ⟨fun t ht => multiplier_positive (hb t ht) hε, ?_, ?_⟩⟩
  · change (∫ t in Ioi (1 : ℝ), (1 + ε * H t) * f t) = _
    rw [integral_perturbation h0 hH hb, show (∫ t in Ioi (1 : ℝ), H t * f t) = 0 from hm,
      mul_zero, add_zero]
  · change (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * ((1 + ε * H t) * f t)) =
      (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * f t) +
        ε * (∫ t in Ioi (1 : ℝ), H t * (Real.log t ^ 2 * f t))
    simp_rw [mul_left_comm (Real.log _ ^ 2)]
    exact integral_perturbation h2 hH hb ε

section FunctionalEquation

open Filter Asymptotics

private noncomputable def symmetricMultiplier (H : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  1 + ε * H (max t (1 / t))

private theorem symmetricMultiplier_inv (H : ℝ → ℝ) (ε t : ℝ) :
    symmetricMultiplier H ε (1 / t) = symmetricMultiplier H ε t := by
  simp only [symmetricMultiplier, one_div, inv_inv, max_comm t⁻¹]

private theorem symmetricMultiplier_of_gt {H : ℝ → ℝ} {ε t : ℝ} (ht : 1 < t) :
    symmetricMultiplier H ε t = 1 + ε * H t := by
  have hi : 1 / t ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_one.trans ht), one_mul]
    exact ht.le
  rw [symmetricMultiplier, max_eq_left (hi.trans ht.le)]

private theorem continuous_symmetricMultiplier {H : ℝ → ℝ} (hH : Continuous H) (ε : ℝ) :
    ContinuousOn (symmetricMultiplier H ε) (Ioi 0) := by
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ ht => ne_of_gt ht
  have hmax : ContinuousOn (fun t : ℝ => max t (1 / t)) (Ioi 0) :=
    continuousOn_id.sup hinv
  exact continuousOn_const.add (continuousOn_const.mul
    (hH.comp_continuousOn hmax))

private theorem rapidlyDecaying_perturbation {H : ℝ → ℝ} {ε : ℝ}
    (hb : ∀ t > (1 : ℝ), |H t| ≤ 1) (hε : |ε| < 1)
    {g : ℝ → ℂ} {r : ℝ} (hg : g =O[atTop] (· ^ r)) :
    (fun t => symmetricMultiplier H ε t • g t) =O[atTop] (· ^ r) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hg
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with t ht hgt
  have hb' : |ε * H t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb t hgt)).trans hε.le
  have hm : |symmetricMultiplier H ε t| ≤ 2 := by
    rw [symmetricMultiplier_of_gt hgt]
    calc
      _ ≤ |(1 : ℝ)| + |ε * H t| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  calc
    _ = |symmetricMultiplier H ε t| * ‖g t‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * ‖g t‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by norm_num)

/-- Extend the perturbation by inversion symmetry. This preserves the exact
functional equation with the original weight and sign. -/
noncomputable def perturbPair (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hf : ContinuousOn P.f (Ioi 0)) (hg : ContinuousOn P.g (Ioi 0))
    {H : ℝ → ℝ} (hH : Continuous H) (hb : ∀ t > (1 : ℝ), |H t| ≤ 1)
    {ε : ℝ} (hε : |ε| < 1) : WeakFEPair ℂ where
  f t := symmetricMultiplier H ε t • P.f t
  g t := symmetricMultiplier H ε t • P.g t
  k := P.k
  ε := P.ε
  f₀ := 0
  g₀ := 0
  hf_int := ((continuous_symmetricMultiplier hH ε).smul hf).locallyIntegrableOn measurableSet_Ioi
  hg_int := ((continuous_symmetricMultiplier hH ε).smul hg).locallyIntegrableOn measurableSet_Ioi
  hk := P.hk
  hε := P.hε
  h_feq t ht := by
    rw [symmetricMultiplier_inv, P.h_feq t ht, smul_comm]
  hf_top r := by
    simpa only [sub_zero] using rapidlyDecaying_perturbation hb hε (hP.hf_top r)
  hg_top r := by
    have hgt : P.g =O[atTop] (· ^ r) := by
      simpa only [hP.hg₀, sub_zero] using P.hg_top r
    simpa only [sub_zero] using rapidlyDecaying_perturbation hb hε hgt

theorem perturbPair_strong (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hf : ContinuousOn P.f (Ioi 0)) (hg : ContinuousOn P.g (Ioi 0))
    {H : ℝ → ℝ} (hH : Continuous H) (hb : ∀ t > (1 : ℝ), |H t| ≤ 1)
    {ε : ℝ} (hε : |ε| < 1) :
    IsStrongFEPair (perturbPair P hP hf hg hH hb hε) :=
  ⟨rfl, rfl⟩

theorem perturbPair_f_of_gt (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hf : ContinuousOn P.f (Ioi 0)) (hg : ContinuousOn P.g (Ioi 0))
    {H : ℝ → ℝ} (hH : Continuous H) (hb : ∀ t > (1 : ℝ), |H t| ≤ 1)
    {ε t : ℝ} (hε : |ε| < 1) (ht : 1 < t) :
    (perturbPair P hP hf hg hH hb hε).f t = (1 + ε * H t) • P.f t := by
  exact congrArg (· • P.f t) (symmetricMultiplier_of_gt ht)

end FunctionalEquation

end BSD.MellinPerturbation

#print axioms BSD.MellinPerturbation.polynomial_preserves_mass_and_changes_moment
#print axioms BSD.MellinPerturbation.integral_perturbation
#print axioms BSD.MellinPerturbation.coeff_perturbation
#print axioms BSD.MellinPerturbation.perturbation_breaks_hecke_product
#print axioms BSD.MellinPerturbation.second_moment_varies_at_fixed_mass_and_zeros
#print axioms BSD.MellinPerturbation.perturbPair_strong
#print axioms BSD.MellinPerturbation.perturbPair_f_of_gt
