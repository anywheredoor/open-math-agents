import Mathlib

/-! A bound for the derivative of the even Mellin remainder in the squared
variable isolates all possible zeros of the completed function near the centre. -/

namespace BSD.MellinZeroIsolation

open Set

/-- Absolute summability at unit radius gives a uniform derivative estimate
for the tail starting at degree two on every smaller disc. -/
theorem power_series_tail_derivative {c : ℕ → ℂ} (hc : Summable (fun n => ‖c n‖))
    {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    ∃ d : ℂ, HasDerivAt (fun u : ℂ => ∑' n : ℕ, c n * u ^ (n + 2)) d w ∧
      ‖d‖ ≤ (2 * ‖w‖) * ∑' n : ℕ, ‖c n‖ := by
  let g (n : ℕ) (u : ℂ) := c n * u ^ (n + 2)
  let g' (n : ℕ) (u : ℂ) := c n * (↑(n + 2) * u ^ (n + 1))
  have hfactor (n : ℕ) : ((n : ℝ) + 2) * (1 / 2) ^ n ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, ← mul_assoc, mul_right_comm]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ih
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterm (n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1 / 2) :
      ‖g' n u‖ ≤ (2 * ‖u‖) * ‖c n‖ := by
    calc
      ‖g' n u‖ = (‖c n‖ * ‖u‖) * (((n : ℝ) + 2) * ‖u‖ ^ n) := by
        change ‖c n * (↑(n + 2) * u ^ (n + 1))‖ = _
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat,
          pow_succ]
        ring
      _ ≤ (‖c n‖ * ‖u‖) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu n)
          (by positivity)).trans (hfactor n)
      _ = _ := by ring
  let ball := Metric.ball (0 : ℂ) (1 / 2)
  have hmem (u : ℂ) : u ∈ ball ↔ ‖u‖ < 1 / 2 := by
    simp [ball, Metric.mem_ball, dist_zero_right]
  have hg (n : ℕ) (u : ℂ) (_ : u ∈ ball) : HasDerivAt (g n) (g' n u) u := by
    simpa [g, g', Nat.add_sub_assoc] using
      (((hasDerivAt_id u).fun_pow (n + 2)).const_mul (c n))
  have hdom (n : ℕ) (u : ℂ) (hu : u ∈ ball) : ‖g' n u‖ ≤ ‖c n‖ := by
    refine (hterm n u ((hmem u).mp hu).le).trans ?_
    apply mul_le_of_le_one_left (norm_nonneg _)
    linarith [(hmem u).mp hu]
  have h0 : Summable (fun n => g n 0) := by
    simp [g]
  refine ⟨∑' n, g' n w, hasDerivAt_tsum_of_isPreconnected hc Metric.isOpen_ball
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected hg hdom ((hmem 0).mpr (by norm_num))
    h0 ((hmem w).mpr hw), ?_⟩
  have hs : Summable (fun n => ‖g' n w‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hdom n w ((hmem w).mpr hw))
  calc
    _ ≤ ∑' n, ‖g' n w‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, (2 * ‖w‖) * ‖c n‖ := hs.tsum_le_tsum (fun n => hterm n w hw.le) (hc.mul_left _)
    _ = _ := tsum_mul_left

theorem norm_secant_lower_bound {J J' : ℂ → ℂ} {B : ℂ} {ρ C : ℝ}
    (hderiv : ∀ w, ‖w‖ ≤ ρ → HasDerivAt J (J' w) w)
    (hbound : ∀ w, ‖w‖ ≤ ρ → ‖J' w - B‖ ≤ C)
    {x y : ℂ} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    (‖B‖ - C) * ‖y - x‖ ≤ ‖J y - J x‖ := by
  let E := fun w : ℂ => J w - B * w
  have hmem : ∀ w : ℂ, w ∈ Metric.closedBall (0 : ℂ) ρ ↔ ‖w‖ ≤ ρ := by
    intro w
    simp [Metric.mem_closedBall, dist_zero_right]
  have hE : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      HasDerivWithinAt E (J' w - B) (Metric.closedBall 0 ρ) w := by
    intro w hw
    have hlin : HasDerivAt (fun u : ℂ => B * u) B w := by
      simpa using (hasDerivAt_id w).const_mul B
    exact ((hderiv w ((hmem w).mp hw)).sub hlin).hasDerivWithinAt
  have hLip := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hE (fun w hw => hbound w ((hmem w).mp hw)) ((hmem x).mpr hx) ((hmem y).mpr hy)
  have htriangle : ‖B‖ * ‖y - x‖ ≤ ‖J y - J x‖ + ‖E y - E x‖ := by
    rw [← norm_mul]
    have heq : B * (y - x) = (J y - J x) - (E y - E x) := by
      dsimp [E]
      ring
    rw [heq]
    exact norm_sub_le _ _
  rw [sub_mul]
  linarith

theorem injOn_of_derivative_bound {J J' : ℂ → ℂ} {B : ℂ} {ρ C : ℝ}
    (hderiv : ∀ w, ‖w‖ ≤ ρ → HasDerivAt J (J' w) w)
    (hbound : ∀ w, ‖w‖ ≤ ρ → ‖J' w - B‖ ≤ C) (hstrict : C < ‖B‖) :
    InjOn J {w | ‖w‖ ≤ ρ} := by
  intro x hx y hy hxy
  have hsec := norm_secant_lower_bound hderiv hbound hx hy
  rw [hxy, sub_self, norm_zero] at hsec
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right hsec (sub_pos.mpr hstrict)))).symm

/-- Once one root in the disc is exhibited, these are all the roots of J(z²)
there. This includes the case of a root at the centre. -/
theorem zeros_of_square_comp {J J' : ℂ → ℂ} {B z₀ : ℂ} {ρ C : ℝ}
    (hderiv : ∀ w, ‖w‖ ≤ ρ → HasDerivAt J (J' w) w)
    (hbound : ∀ w, ‖w‖ ≤ ρ → ‖J' w - B‖ ≤ C) (hstrict : C < ‖B‖)
    (hz₀ : ‖z₀‖ ^ 2 ≤ ρ) (hzero : J (z₀ ^ 2) = 0)
    {z : ℂ} (hz : ‖z‖ ^ 2 ≤ ρ) : J (z ^ 2) = 0 ↔ z = z₀ ∨ z = -z₀ := by
  constructor
  · intro hw
    have hsq := injOn_of_derivative_bound hderiv hbound hstrict
      (show z ^ 2 ∈ {w | ‖w‖ ≤ ρ} by simpa only [Set.mem_ofPred_eq, norm_pow] using hz)
      (show z₀ ^ 2 ∈ {w | ‖w‖ ≤ ρ} by simpa only [Set.mem_ofPred_eq, norm_pow] using hz₀)
      (hw.trans hzero.symm)
    have hfac : (z - z₀) * (z + z₀) = 0 := by
      rw [show (z - z₀) * (z + z₀) = z ^ 2 - z₀ ^ 2 by ring, hsq, sub_self]
    exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · rintro (rfl | rfl)
    · exact hzero
    · simpa only [neg_sq] using hzero

/-- A noncentral zero in the disc is simple for the completed function z²J(z²). -/
theorem completed_zero_simple {J J' : ℂ → ℂ} {B z : ℂ} {C : ℝ}
    (hJ : AnalyticAt ℂ J (z ^ 2)) (hderiv : HasDerivAt J (J' (z ^ 2)) (z ^ 2))
    (hbound : ‖J' (z ^ 2) - B‖ ≤ C) (hstrict : C < ‖B‖)
    (hz : z ≠ 0) (hzero : J (z ^ 2) = 0) :
    analyticOrderAt (fun t : ℂ => t ^ 2 * J (t ^ 2)) z = 1 := by
  have hnz : J' (z ^ 2) ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at hbound
    exact (not_le_of_gt hstrict) hbound
  have hsquare : HasDerivAt (fun t : ℂ => t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id z).fun_pow 2
  have hproduct := hsquare.fun_mul (hderiv.comp z hsquare)
  have h : AnalyticAt ℂ (fun t : ℂ => t ^ 2 * J (t ^ 2)) z := by fun_prop
  apply h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [hzero])
  have hformula : deriv (fun t : ℂ => t ^ 2 * J (t ^ 2)) z =
      z ^ 2 * (J' (z ^ 2) * (2 * z)) := by
    simpa only [Function.comp_apply, hzero, mul_zero, zero_add] using hproduct.deriv
  rw [hformula]
  exact mul_ne_zero (pow_ne_zero 2 hz)
    (mul_ne_zero hnz (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hz))

/-- At the centre the order is four exactly when the constant squared-variable
coefficient vanishes, provided that the linear coefficient is nonzero. -/
theorem completed_central_order {J : ℂ → ℂ} (hJ : AnalyticAt ℂ J 0)
    (hderiv : deriv J 0 ≠ 0) :
    analyticOrderAt (fun t : ℂ => t ^ 2 * J (t ^ 2)) 0 =
      if J 0 = 0 then 4 else 2 := by
  let square : ℂ → ℂ := (id : ℂ → ℂ) ^ 2
  have hs₀ : square 0 = 0 := by simp [square]
  have hs : AnalyticAt ℂ square 0 := by dsimp [square]; fun_prop
  have hJs : AnalyticAt ℂ J (square 0) := hs₀.symm ▸ hJ
  have hsOrder : analyticOrderAt square 0 = 2 := by
    rw [show square = (id : ℂ → ℂ) ^ 2 from rfl,
      analyticOrderAt_pow (show AnalyticAt ℂ (id : ℂ → ℂ) 0 by fun_prop),
      analyticOrderAt_id]
    decide
  change analyticOrderAt (square * (J ∘ square)) 0 = _
  rw [analyticOrderAt_mul hs (hJs.comp hs), hJs.analyticOrderAt_comp hs, hs₀]
  have hsub : (fun t => square t - (0 : ℂ)) = square := by ext t; exact sub_zero _
  rw [hsub, hsOrder]
  split_ifs with hz
  · rw [hJ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hderiv]
    decide
  · rw [hJ.analyticOrderAt_eq_zero.mpr hz]
    decide

/-- Squaring the radius 10⁻⁴⁴⁰ leaves ample room for the derivative estimate
from a total Taylor tail of at most 10³⁰. -/
theorem numerical_derivative_bound {C b : ℝ} (hC : C ≤ 10 ^ 30)
    (hb : 1 / (10 : ℝ) ^ 6 ≤ b) :
    2 * (1 / (10 : ℝ) ^ 880) * C < b := by
  have hpow : (10 : ℝ) ^ 37 ≤ 10 ^ 880 := by
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have hlarge : 2 * (10 : ℝ) ^ 36 < 10 ^ 880 := by
    refine lt_of_lt_of_le ?_ hpow
    rw [show (10 : ℝ) ^ 37 = 10 ^ 36 * 10 from pow_succ _ _,
      mul_comm ((10 : ℝ) ^ 36) 10]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hC (by positivity)) ?_
  refine lt_of_lt_of_le ?_ hb
  rw [mul_one_div, div_mul_eq_mul_div]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rwa [mul_assoc, ← pow_add, one_mul]

set_option exponentiation.threshold 600 in
/-- The cubic distance inequality on the Fricke arc transfers a bound on
the completed derivative to the incomplete Mellin root. -/
theorem fricke_mellin_root_bound {t B : ℝ} (hgap : 80 * |t| ^ 3 ≤ 3 * |B|)
    (hB : |B| < 1 / (10 : ℝ) ^ 500) : |t| < 1 / (10 : ℝ) ^ 167 := by
  by_contra! h
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (10 : ℝ) ^ 167) h 3
  have hc : 3 * (1 / (10 : ℝ) ^ 500) ≤ 80 * (1 / (10 : ℝ) ^ 167) ^ 3 := by norm_num
  linarith only [hc, hB, hgap, mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 80)]

/-- An imaginary quadratic point near the Fricke midpoint has large
discriminant if its primitive quadratic differs from that of the midpoint. -/
theorem fricke_quadratic_discriminant_gap {N a c : ℕ} {delta : ℝ}
    (ha : 0 < a) (hdifferent : N * c ≠ a)
    (hratio : (1 / 2 : ℝ) < (N : ℝ) * c / a)
    (hclose : |(N : ℝ) * c / a - 1| < delta) :
    2 < (N : ℝ) * delta ^ 2 * (4 * a * c) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hd : 0 < delta := (abs_nonneg _).trans_lt hclose
  have hnum : (N : ℤ) * c - a ≠ 0 := by
    intro h
    apply hdifferent
    exact_mod_cast sub_eq_zero.mp h
  have hgap : (1 : ℝ) ≤ |(N : ℝ) * c - a| := by exact_mod_cast Int.one_le_abs hnum
  have hid : |(N : ℝ) * c / a - 1| * a = |(N : ℝ) * c - a| := by
    rw [show (N : ℝ) * c / a - 1 = ((N : ℝ) * c - a) / a by field_simp [haR.ne'],
      abs_div, abs_of_pos haR, div_mul_cancel₀ _ haR.ne']
  have hA : (1 : ℝ) < delta * a :=
    hgap.trans_lt (hid ▸ mul_lt_mul_of_pos_right hclose haR)
  have hsq : (1 : ℝ) < (delta * a) ^ 2 := by
    exact one_lt_pow₀ hA (by decide)
  have hloc : (1 / 2 : ℝ) * a < (N : ℝ) * c := (lt_div_iff₀ haR).mp hratio
  calc
    2 < 2 * (delta * a) ^ 2 := by linarith only [hsq]
    _ = (4 * a * delta ^ 2) * ((1 / 2 : ℝ) * a) := by ring
    _ < (4 * a * delta ^ 2) * ((N : ℝ) * c) :=
      mul_lt_mul_of_pos_left hloc (mul_pos (mul_pos (by norm_num) haR) (sq_pos_of_pos hd))
    _ = _ := by ring

end BSD.MellinZeroIsolation

#print axioms BSD.MellinZeroIsolation.power_series_tail_derivative
#print axioms BSD.MellinZeroIsolation.norm_secant_lower_bound
#print axioms BSD.MellinZeroIsolation.zeros_of_square_comp
#print axioms BSD.MellinZeroIsolation.completed_zero_simple
#print axioms BSD.MellinZeroIsolation.completed_central_order
#print axioms BSD.MellinZeroIsolation.numerical_derivative_bound
#print axioms BSD.MellinZeroIsolation.fricke_mellin_root_bound
#print axioms BSD.MellinZeroIsolation.fricke_quadratic_discriminant_gap
