import Breakdown.Uniqueness.Basic

/-! # The initial time boundary of the whole-space Navier–Stokes equation -/

open scoped ContDiff Pointwise Topology
open Breakdown Filter Set

namespace NavierStokesTimeBoundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def halfSpace (E : Type*) : Set (ℝ × E) :=
  Ici 0 ×ˢ univ

private theorem uniqueDiffOn_halfSpace : UniqueDiffOn ℝ (halfSpace E) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- Smoothness on all finite initial intervals implies smoothness on the full half-space. -/
theorem smoothOnHalfSpace_of_initialIntervals {u : ℝ × E → F}
    (h : ∀ T > 0, ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ u (Ici 0 ×ˢ univ) := by
  intro z hz
  have hz0 : 0 ≤ z.1 := hz.1
  have hz1 : z.1 < z.1 + 1 := by linarith
  have hT : 0 < z.1 + 1 := lt_of_le_of_lt hz0 hz1
  refine (h (z.1 + 1) hT z ⟨⟨hz0, hz1.le⟩, mem_univ _⟩).congr_set ?_
  filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hz1] with w hw
  apply propext
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hw.le⟩, h.2⟩⟩

private theorem spaceDerivative_eq {u : ℝ × E → F} (h : ContDiffOn ℝ ∞ u (halfSpace E))
    {t : ℝ} (ht : 0 ≤ t) (x : E) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => u (t, y)) x v =
      iteratedFDerivWithin ℝ n u (halfSpace E) (t, x) (fun i => (0, v i)) := by
  let a : ℝ × E := (t, 0)
  let g := ContinuousLinearMap.inr ℝ ℝ E
  let shifted : Set (ℝ × E) := Ici (-t) ×ˢ univ
  let w := fun z : ℝ × E => u (a + z)
  have hdiff : UniqueDiffOn ℝ shifted := (uniqueDiffOn_Ici (-t)).prod uniqueDiffOn_univ
  have hpre : g ⁻¹' shifted = univ := by
    ext y
    simp [g, shifted, ht]
  have hshift : MapsTo (a + ·) shifted (halfSpace E) := by
    intro z hz
    have hzt : -t ≤ z.1 := hz.1
    exact ⟨show 0 ≤ t + z.1 by linarith, mem_univ _⟩
  have htranslate : a +ᵥ shifted = halfSpace E := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hshift hy
    · intro hz
      have hz0 : 0 ≤ z.1 := hz.1
      refine ⟨z - a, ⟨show -t ≤ z.1 - t by linarith, mem_univ _⟩, ?_⟩
      change a + (z - a) = z
      abel
  have hw : ContDiffOn ℝ ∞ w shifted :=
    h.comp (contDiff_const.add contDiff_id).contDiffOn hshift
  have hx : g x ∈ shifted := by rw [← mem_preimage, hpre]; exact mem_univ _
  have hchain := g.iteratedFDerivWithin_comp_right hw hdiff
    (hpre.symm ▸ uniqueDiffOn_univ) hx (i := n) (WithTop.coe_le_coe.2 le_top)
  rw [hpre, iteratedFDerivWithin_univ] at hchain
  have hv := congrArg (fun d : E [×n]→L[ℝ] F => d v) hchain
  simpa [w, Function.comp_def, g, a, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_comp_add_left, htranslate] using hv

private theorem temporalDerivative_eq {u : ℝ × E → F} (h : ContDiffOn ℝ ∞ u (halfSpace E))
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun t => u (t, x)) (Ici 0) t =
      fderivWithin ℝ u (halfSpace E) (t, x) (1, 0) := by
  have htime : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hm : MapsTo (fun t : ℝ => (t, x)) (Ici 0) (halfSpace E) :=
    fun _ ht => ⟨ht, mem_univ _⟩
  have hx : (t, x) ∈ halfSpace E := ⟨ht, mem_univ _⟩
  have hderiv := ((h (t, x) hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  exact (hderiv.comp_hasDerivWithinAt t htime.hasDerivWithinAt hm).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem continuousOn_timeSection {u : ℝ × E → F} (h : ContinuousOn u (halfSpace E))
    (x : E) : ContinuousOn (fun t => u (t, x)) (Ici 0) :=
  h.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht, mem_univ _⟩

private theorem continuousOn_spatialFDeriv {u : ℝ × E → F} (h : ContDiffOn ℝ ∞ u (halfSpace E))
    (x : E) : ContinuousOn (fun t => fderiv ℝ (fun y => u (t, y)) x) (Ici 0) := by
  have hc := continuousOn_timeSection (h.continuousOn_fderivWithin uniqueDiffOn_halfSpace (by norm_num)) x
  have hin : ContinuousOn (fun _ : ℝ => ContinuousLinearMap.inr ℝ ℝ E) (Ici 0) :=
    continuousOn_const
  refine (hc.clm_comp hin).congr ?_
  intro t ht
  ext w
  have hd := spaceDerivative_eq h ht x 1 fun _ => w
  have hdiff := uniqueDiffOn_halfSpace (E := E) (t, x) ⟨ht, mem_univ _⟩
  simpa only [iteratedFDeriv_one_apply, iteratedFDerivWithin_one_apply hdiff,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hd

private theorem continuousOn_spatialDerivative {u : ℝ × E → F}
    (h : ContDiffOn ℝ ∞ u (halfSpace E)) (x : E) (n : ℕ) (v : Fin n → E) :
    ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => u (t, y)) x v) (Ici 0) := by
  have hc := continuousOn_timeSection (h.continuousOn_iteratedFDerivWithin (m := n)
    (WithTop.coe_le_coe.2 le_top) uniqueDiffOn_halfSpace) x
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × E) F (fun i => (0, v i))
  exact (ev.continuous.comp_continuousOn hc).congr fun _ ht => spaceDerivative_eq h ht x n v

private theorem continuousOn_temporalDerivative {u : ℝ × E → F}
    (h : ContDiffOn ℝ ∞ u (halfSpace E)) (x : E) :
    ContinuousOn (fun t => derivWithin (fun s => u (s, x)) (Ici 0) t) (Ici 0) := by
  have hc := continuousOn_timeSection (h.continuousOn_fderivWithin uniqueDiffOn_halfSpace (by norm_num)) x
  exact (hc.clm_apply (g := fun _ => (1, 0)) continuousOn_const).congr fun _ ht =>
    temporalDerivative_eq h x ht

omit [NormedSpace ℝ F] in
private theorem eqOn_nonnegative_of_positive {f g : ℝ → F}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) (h : EqOn f g (Ioi 0)) :
    EqOn f g (Ici 0) := by
  intro t ht
  have hc : ContinuousWithinAt (f - g) (Ioi 0) t :=
    ((hf.sub hg) t ht).mono Ioi_subset_Ici_self
  exact sub_eq_zero.mp (hc.eq_const_of_mem_closure (closure_Ioi (0 : ℝ) ▸ ht)
    fun s hs => sub_eq_zero.mpr (h hs))

private theorem continuousOn_momentumTerms (ν : ℝ) {u : ℝ → Space → Space}
    {p : ℝ → Space → ℝ}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (halfSpace Space))
    (hP : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (halfSpace Space))
    (x : Space) :
    ContinuousOn (fun t => derivWithin (fun s => u s x) (Ici 0) t + advectionAt (u t) x) (Ici 0) ∧
    ContinuousOn (fun t => ν • sumSecondPartialsAt (u t) x - gradientAt (p t) x) (Ici 0) := by
  have hu := continuousOn_timeSection hU.continuousOn x
  have hu' := continuousOn_spatialFDeriv hU x
  have hp' := continuousOn_spatialFDeriv hP x
  have hadv : ContinuousOn (fun t => advectionAt (u t) x) (Ici 0) :=
    hu'.clm_apply hu
  have hLap : ContinuousOn (fun t => sumSecondPartialsAt (u t) x) (Ici 0) :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_spatialDerivative hU x 2 ![unitVector i, unitVector i]
  have hgrad : ContinuousOn (fun t => gradientAt (p t) x) (Ici 0) :=
    continuousOn_finsetSum _ fun i _ =>
      (hp'.clm_apply (g := fun _ => unitVector i) continuousOn_const).smul continuousOn_const
  exact ⟨(continuousOn_temporalDerivative hU x).add hadv, (hLap.const_smul ν).sub hgrad⟩

/-- The interior momentum equation extends to the initial time by the right derivative. -/
theorem momentum_nonnegative {ν : ℝ} {u₀ : Space → Space} {u : ℝ → Space → Space}
    {p : ℝ → Space → ℝ} (h : IsSmoothSolution ν u₀ u p) (x : Space) :
    ∀ t ≥ 0, derivWithin (fun s => u s x) (Ici 0) t + advectionAt (u t) x =
      ν • sumSecondPartialsAt (u t) x - gradientAt (p t) x := by
  obtain ⟨hl, hr⟩ := continuousOn_momentumTerms ν h.smooth_velocity h.smooth_pressure x
  refine fun t ht => eqOn_nonnegative_of_positive hl hr ?_ ht
  intro s hs
  change derivWithin (fun t => u t x) (Ici 0) s + advectionAt (u s) x =
    ν • sumSecondPartialsAt (u s) x - gradientAt (p s) x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds (show 0 < s from hs))]
  exact h.momentum s hs x

/-- The divergence condition extends through the initial time. -/
theorem divergence_nonnegative {ν : ℝ} {u₀ : Space → Space} {u : ℝ → Space → Space}
    {p : ℝ → Space → ℝ} (h : IsSmoothSolution ν u₀ u p) (x : Space) :
    ∀ t ≥ 0, divergenceAt (u t) x = 0 := by
  have hu' := continuousOn_spatialFDeriv h.smooth_velocity x
  have hdiv : ContinuousOn (fun t => divergenceAt (u t) x) (Ici 0) :=
    continuousOn_finsetSum _ fun i _ =>
      (EuclideanSpace.proj i).continuous.comp_continuousOn
        (hu'.clm_apply (g := fun _ => unitVector i) continuousOn_const)
  exact fun t ht => eqOn_nonnegative_of_positive hdiv continuousOn_const
    (fun s hs => h.incompressible s hs x) ht

/-- One velocity and pressure pair satisfying the classical equation on every finite
initial interval is a whole-space unit-viscosity solution. -/
theorem smoothSolution_of_initialIntervals {u₀ : Space → Space}
    {u : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (h : ∀ T > 0, IsSolutionOn T u p) (hu₀ : ∀ x, u 0 x = u₀ x) :
    IsSmoothSolution 1 u₀ u p where
  smooth_velocity := smoothOnHalfSpace_of_initialIntervals fun T hT => (h T hT).smooth_velocity
  smooth_pressure := smoothOnHalfSpace_of_initialIntervals fun T hT => (h T hT).smooth_pressure
  initial := hu₀
  momentum t ht x := by
    have hlt : t < t + 1 := by linarith
    simpa only [one_smul] using (h (t + 1) (ht.trans hlt)).momentum t ⟨ht, hlt⟩ x
  incompressible t ht x := by
    have hlt : t < t + 1 := by linarith
    exact (h (t + 1) (ht.trans hlt)).incompressible t ⟨ht.le, hlt.le⟩ x

/-- Compatible smoothness on compact initial intervals gives smoothness before a
finite endpoint. -/
theorem smoothOnInitialIco_of_initialIntervals {a : ℝ} {u : ℝ × E → F}
    (h : ∀ T ∈ Ioo 0 a, ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ u (Ico 0 a ×ˢ univ) := by
  intro z hz
  have hz0 : 0 ≤ z.1 := hz.1.1
  have hza : z.1 < a := hz.1.2
  let T := (z.1 + a) / 2
  have hzt : z.1 < T := by dsimp [T]; linarith
  have hta : T < a := by dsimp [T]; linarith
  refine (h T ⟨hz0.trans_lt hzt, hta⟩ z ⟨⟨hz0, hzt.le⟩, mem_univ _⟩).congr_set ?_
  filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hzt] with w hw
  apply propext
  exact ⟨fun h => ⟨⟨h.1.1, hw.trans hta⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, hw.le⟩, h.2⟩⟩

private noncomputable def initialIntervalTime (T t : ℝ) : ℝ :=
  let w := Real.smoothTransition (2 * t / T - 1)
  (1 - w) * t + w * (T / 2)

private theorem initialIntervalTime_eq {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ≤ T / 2) :
    initialIntervalTime T t = t := by
  have hw : 2 * t / T - 1 ≤ 0 := by
    have h := (div_le_iff₀ hT).2 (show 2 * t ≤ 1 * T by linarith)
    linarith
  simp [initialIntervalTime, Real.smoothTransition.zero_of_nonpos hw]

private theorem initialIntervalTime_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    initialIntervalTime T t ∈ Icc 0 T := by
  by_cases h : t ≤ T
  · let w := Real.smoothTransition (2 * t / T - 1)
    have hw0 : 0 ≤ w := Real.smoothTransition.nonneg _
    have hw1 : w ≤ 1 := Real.smoothTransition.le_one _
    change 0 ≤ (1 - w) * t + w * (T / 2) ∧ (1 - w) * t + w * (T / 2) ≤ T
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) ht)
        (mul_nonneg hw0 (div_nonneg hT.le (by norm_num)))
    · calc
        (1 - w) * t + w * (T / 2) ≤ (1 - w) * T + w * T :=
          add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw1))
            (mul_le_mul_of_nonneg_left (by linarith) hw0)
        _ = T := by ring
  · have hw : 1 ≤ 2 * t / T - 1 := by
      have h' := (le_div_iff₀ hT).2 (show 2 * T ≤ 2 * t by linarith [le_of_not_ge h])
      linarith
    simp only [initialIntervalTime, Real.smoothTransition.one_of_one_le hw, sub_self,
      zero_mul, one_mul, zero_add]
    exact ⟨by linarith, by linarith⟩

private theorem contDiff_initialIntervalTime (T : ℝ) :
    ContDiff ℝ ∞ (initialIntervalTime T) := by
  let w := fun t : ℝ => Real.smoothTransition (2 * t / T - 1)
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const)
  exact ((contDiff_const.sub hw).mul contDiff_id).add (hw.mul contDiff_const)

private theorem initialIntervalTime_derivWithin {T : ℝ} (hT : 0 < T) (u : ℝ → F)
    {t : ℝ} (ht : t < T / 2) :
    derivWithin (fun s => u (initialIntervalTime T s)) (Ici 0) t = derivWithin u (Ici 0) t := by
  have heq : (fun s => u (initialIntervalTime T s)) =ᶠ[𝓝 t] u := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [initialIntervalTime_eq hT (show s ≤ T / 2 from hs.le)]
  exact heq.derivWithin_eq_of_nhds

/-- The right-time equation on the half-open part of one finite classical interval. -/
theorem momentum_on_initialInterval {T : ℝ} (hT : 0 < T) {u : ℝ → Space → Space}
    {p : ℝ → Space → ℝ} (h : IsSolutionOn T u p) (x : Space) {t : ℝ} (ht : t ∈ Ico 0 T) :
    derivWithin (fun s => u s x) (Ici 0) t + advectionAt (u t) x =
      sumSecondPartialsAt (u t) x - gradientAt (p t) x := by
  rcases ht.1.eq_or_lt with heq | ht0
  · subst t
    let U := fun t => u (initialIntervalTime T t)
    let P := fun t => p (initialIntervalTime T t)
    have hmap : MapsTo (fun z : ℝ × Space => (initialIntervalTime T z.1, z.2))
        (halfSpace Space) (Icc 0 T ×ˢ univ) :=
      fun z hz => ⟨initialIntervalTime_mem hT hz.1, mem_univ z.2⟩
    have hchange := ((contDiff_initialIntervalTime T).comp contDiff_fst).prodMk
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Space → Space))
    have hU : ContDiffOn ℝ ∞ (fun z : ℝ × Space => U z.1 z.2) (halfSpace Space) := by
      change ContDiffOn ℝ ∞ ((fun z : ℝ × Space => u z.1 z.2) ∘
        (fun z : ℝ × Space => (initialIntervalTime T z.1, z.2))) (halfSpace Space)
      exact h.smooth_velocity.comp hchange.contDiffOn hmap
    have hP : ContDiffOn ℝ ∞ (fun z : ℝ × Space => P z.1 z.2) (halfSpace Space) := by
      change ContDiffOn ℝ ∞ ((fun z : ℝ × Space => p z.1 z.2) ∘
        (fun z : ℝ × Space => (initialIntervalTime T z.1, z.2))) (halfSpace Space)
      exact h.smooth_pressure.comp hchange.contDiffOn hmap
    obtain ⟨hl, hr⟩ := continuousOn_momentumTerms 1 hU hP x
    have hhalf : 0 < T / 2 := by positivity
    have hm (s : ℝ) (hs : s < T / 2) :
        derivWithin (fun τ => U τ x) (Ici 0) s + advectionAt (U s) x =
            (1 : ℝ) • sumSecondPartialsAt (U s) x - gradientAt (P s) x ↔
        derivWithin (fun τ => u τ x) (Ici 0) s + advectionAt (u s) x =
            sumSecondPartialsAt (u s) x - gradientAt (p s) x := by
      dsimp only [U, P]
      rw [initialIntervalTime_derivWithin hT (fun τ => u τ x) hs,
        initialIntervalTime_eq hT hs.le, one_smul]
    apply (hm 0 hhalf).mp
    have hzero : (0 : ℝ) ∈ Ici (0 : ℝ) := show (0 : ℝ) ≤ 0 from le_rfl
    have hsub : Ioo 0 (T / 2) ⊆ Ici 0 := fun _ hs => hs.1.le
    have hcont := ((hl.sub hr) 0 hzero).mono hsub
    have hclos : 0 ∈ closure (Ioo 0 (T / 2)) := by
      rw [closure_Ioo hhalf.ne]
      exact ⟨le_rfl, hhalf.le⟩
    have hclosed := hcont.eq_const_of_mem_closure (c := 0) hclos fun s hs => by
      simp only [Pi.sub_apply, sub_eq_zero]
      apply (hm s hs.2).mpr
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)]
      exact h.momentum s ⟨hs.1, hs.2.trans (by linarith)⟩ x
    simpa only [Pi.sub_apply, sub_eq_zero] using hclosed
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht0)]
    exact h.momentum t ⟨ht0, ht.2⟩ x

#print axioms smoothOnHalfSpace_of_initialIntervals
#print axioms momentum_nonnegative
#print axioms divergence_nonnegative
#print axioms smoothSolution_of_initialIntervals
#print axioms smoothOnInitialIco_of_initialIntervals
#print axioms momentum_on_initialInterval

end NavierStokesTimeBoundary
