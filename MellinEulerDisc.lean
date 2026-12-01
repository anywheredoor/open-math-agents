import Mathlib

/-! Inequalities used to isolate the central cluster from the Euler-product
point, and the limiting alternatives for its logarithmic derivatives. -/

namespace BSD.MellinEulerDisc

open Filter Set
open scoped Topology

theorem re_lower_of_tail_bound {u tail : ℂ} {B C radius eta P : ℝ}
    (hC : 0 ≤ C) (hu : -eta ≤ u.re) (htail : ‖tail‖ ≤ P - B - C * radius) :
    2 * B + C * (radius - eta) - P ≤
      ((B : ℂ) + (C : ℂ) * u + tail).re := by
  have htailRe : -(P - B - C * radius) ≤ tail.re :=
    (neg_le_neg ((Complex.abs_re_le_norm tail).trans htail)).trans (neg_abs_le _)
  have hlinear := mul_le_mul_of_nonneg_left hu hC
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  linarith

theorem bound_zero_of_positive_real_part {u P : ℂ} {A b : ℝ} (hb : 0 < b) (hP : b ≤ P.re)
    (hzero : (A : ℂ) + u * P = 0) : ‖u‖ ≤ |A| / b := by
  have hvalue : u * P = -(A : ℂ) := by linear_combination hzero
  have hnorm : ‖u‖ * ‖P‖ = |A| := by
    simpa only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hvalue
  apply (le_div_iff₀ hb).mpr
  rw [← hnorm]
  exact mul_le_mul_of_nonneg_left
    (hP.trans ((le_abs_self _).trans (Complex.abs_re_le_norm P))) (norm_nonneg u)

/-- A central pole and one nearby pole give three distinct asymptotics for
the logarithmic derivatives whenever the remaining contribution decays. -/
theorem logarithmic_coefficients_limits {S : ℕ → ℝ} {rate : ℝ} (hrate : 0 ≤ rate)
    (herr : Tendsto (fun n => S n - (1 + rate ^ n)) atTop (𝓝 0)) :
    (rate = 1 → Tendsto S atTop (𝓝 2)) ∧
    (rate < 1 → Tendsto S atTop (𝓝 1)) ∧
    (1 < rate → Tendsto S atTop atTop) := by
  have hsum : (fun n => (1 + rate ^ n) + (S n - (1 + rate ^ n))) = S := by
    funext n
    ring
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  constructor
  · intro ht
    have hp : Tendsto (fun n : ℕ => rate ^ n) atTop (𝓝 1) := by simp [ht]
    have ha := (hconst.add hp).add herr
    rw [hsum] at ha
    norm_num at ha
    exact ha
  constructor
  · intro ht
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hrate ht
    have ha := (hconst.add hp).add herr
    rw [hsum] at ha
    simpa using ha
  · intro ht
    refine tendsto_atTop.2 fun target => ?_
    have hgrow := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt ht)) target
    have hnear : ∀ᶠ n in atTop, -1 < S n - (1 + rate ^ n) :=
      herr.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [hgrow, hnear] with n hlarge hclose
    linarith

/-- A symmetric two-coordinate form has eigenvalues `d + b` and `d - b`. -/
theorem two_coordinate_form_nonneg_iff {d b : ℝ} :
    (∀ x y : ℝ, 0 ≤ d * (x ^ 2 + y ^ 2) + 2 * b * x * y) ↔ |b| ≤ d := by
  constructor
  · intro h
    have hplus := h 1 1
    have hminus := h 1 (-1)
    norm_num at hplus hminus
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hb x y
    have hplus : 0 ≤ (d + b) / 2 := by linarith [(abs_le.mp hb).1]
    have hminus : 0 ≤ (d - b) / 2 := by linarith [(abs_le.mp hb).2]
    calc
      0 ≤ (d + b) / 2 * (x + y) ^ 2 + (d - b) / 2 * (x - y) ^ 2 :=
        add_nonneg (mul_nonneg hplus (sq_nonneg _)) (mul_nonneg hminus (sq_nonneg _))
      _ = _ := by ring

/-- Uniformly bounded errors can hide a growing geometric term over finitely
many indices, but cannot keep all the two-coordinate forms nonnegative. -/
theorem positivity_tests_iff_leading_zero {b : ℕ → ℝ} {leading growth error diagonal : ℝ}
    (hg : 1 < growth) (hdiag : error ≤ diagonal)
    (herr : ∀ n, |b n - leading * growth ^ n| ≤ error) :
    (∀ n, ∀ x y : ℝ, 0 ≤ diagonal * (x ^ 2 + y ^ 2) + 2 * b n * x * y) ↔ leading = 0 := by
  constructor
  · intro hform
    by_contra hnz
    have hpos := abs_pos.mpr hnz
    obtain ⟨n, hn⟩ := ((tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hg))
      ((diagonal + error + 1) / |leading|)).exists
    have hlarge : diagonal + error + 1 ≤ growth ^ n * |leading| :=
      (div_le_iff₀ hpos).mp hn
    have hbounded : |b n| ≤ diagonal := two_coordinate_form_nonneg_iff.mp (hform n)
    have hsum : |leading * growth ^ n| ≤ |leading * growth ^ n - b n| + |b n| := by
      simpa only [sub_add_cancel] using abs_add_le (leading * growth ^ n - b n) (b n)
    rw [abs_sub_comm (leading * growth ^ n) (b n), abs_mul,
      abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ growth) _)] at hsum
    nlinarith [herr n]
  · intro hz n
    apply two_coordinate_form_nonneg_iff.mpr
    exact (by simpa only [hz, zero_mul, sub_zero] using herr n : |b n| ≤ error).trans hdiag

/-- The explicit rescaling and diagonal of the Euler-point tests, with the
error from a radius-five-quarters zero exclusion. -/
theorem euler_positivity_iff_rate_one {S : ℕ → ℝ} {rate : ℝ} (hr : 99 / 100 < rate)
    (herr : ∀ n : ℕ, |S (n + 1) - (1 + rate ^ (n + 1))| ≤ 10 ^ 17 * (4 / 5) ^ n) :
    (∀ n : ℕ, ∀ x y : ℝ, 0 ≤ 10 ^ 18 * (x ^ 2 + y ^ 2) +
      2 * ((9 / 8) ^ n * (S (n + 2) - S (n + 1))) * x * y) ↔ rate = 1 := by
  let b (n : ℕ) := (9 / 8 : ℝ) ^ n * (S (n + 2) - S (n + 1))
  let e (n : ℕ) := S (n + 1) - (1 + rate ^ (n + 1))
  have hfactor (n : ℕ) : b n - ((rate - 1) * rate) * ((9 / 8) * rate) ^ n =
      (9 / 8 : ℝ) ^ n * (e (n + 1) - e n) := by
    dsimp [b, e]
    simp only [pow_succ, mul_pow]
    ring
  have hbound (n : ℕ) : |b n - ((rate - 1) * rate) * ((9 / 8) * rate) ^ n| ≤
      2 * (10 : ℝ) ^ 17 := by
    have hscale : 0 ≤ (9 / 8 : ℝ) ^ n := by positivity
    have htri : |e (n + 1) - e n| ≤ |e (n + 1)| + |e n| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e (n + 1)) (-e n)
    rw [hfactor, abs_mul, abs_of_nonneg hscale]
    calc
      _ ≤ (9 / 8 : ℝ) ^ n * (|e (n + 1)| + |e n|) := mul_le_mul_of_nonneg_left htri hscale
      _ ≤ (9 / 8 : ℝ) ^ n * (10 ^ 17 * (4 / 5) ^ (n + 1) + 10 ^ 17 * (4 / 5) ^ n) :=
        mul_le_mul_of_nonneg_left (add_le_add (herr _) (herr _)) hscale
      _ = (9 / 5 : ℝ) * 10 ^ 17 * (9 / 10) ^ n := by
        rw [show (9 / 10 : ℝ) = (9 / 8) * (4 / 5) by norm_num, mul_pow, pow_succ (4 / 5 : ℝ)]
        ring
      _ ≤ _ := by
        have hp : (9 / 10 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
  exact (positivity_tests_iff_leading_zero (b := b) (by linarith) (by norm_num) hbound).trans
    ⟨fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith)),
      fun h => by simp [h]⟩

/-- Bounds on the positive crossover of two successive prime-power weights,
given integration by parts and strict log-convexity of the moments. -/
theorem crossover_bounds {m a previous current next : ℝ} (hprevious : 0 < previous)
    (hcurrent : 0 < current)
    (hrec : next = (m + 1 / 2) * current + a ^ 2 / 4 * previous)
    (heq : next = (m + 1) * current)
    (hlower : (m - 1 / 2) * previous < current)
    (hconvex : current ^ 2 < previous * next) :
    2 * m - 1 < a ^ 2 ∧ a ^ 2 < 2 * (m + 1) := by
  have ha : a ^ 2 * previous = 2 * current := by
    rw [heq] at hrec
    nlinarith [hrec]
  have hupper : current < (m + 1) * previous := by
    refine lt_of_mul_lt_mul_right ?_ hcurrent.le
    rw [heq] at hconvex
    nlinarith [hconvex]
  constructor
  · refine lt_of_mul_lt_mul_right ?_ hprevious.le
    rw [ha]
    nlinarith [hlower]
  · refine lt_of_mul_lt_mul_right ?_ hprevious.le
    rw [ha]
    nlinarith [hupper]

private theorem strip_square_bound {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  norm_num at h ⊢
  exact h

private theorem re_one_sub_square (z : ℂ) : (1 - z ^ 2).re = 1 - (z.re ^ 2 - z.im ^ 2) := by
  simp only [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re]

private theorem normSq_one_sub_square (z : ℂ) : Complex.normSq (1 - z ^ 2) =
    (1 - (z.re ^ 2 - z.im ^ 2)) ^ 2 + 4 * z.re ^ 2 * z.im ^ 2 := by
  rw [Complex.normSq_apply, re_one_sub_square]
  simp only [pow_two, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

/-- A zero in the weight-two critical strip outside the Euler-point disk
has a squared coordinate with uniformly negative real part. -/
theorem distant_zero_square_re {z : ℂ} (hx : |z.re| ≤ 1 / 2) (hout : 5 / 4 < ‖1 - z ^ 2‖) :
    (z ^ 2).re < -(1 / 10) := by
  have hx2 := strip_square_bound hx
  have him := sq_nonneg z.im
  by_contra h
  have hu : -(1 / 10 : ℝ) ≤ z.re ^ 2 - z.im ^ 2 := by
    simpa only [not_lt, pow_two, Complex.mul_re] using h
  have hy2 : z.im ^ 2 ≤ 7 / 20 := by linarith
  have hleft : 0 ≤ 1 - (z.re ^ 2 - z.im ^ 2) := by linarith
  have hright : 1 - (z.re ^ 2 - z.im ^ 2) ≤ 11 / 10 := by linarith
  have hsq := pow_le_pow_left₀ hleft hright 2
  have hcross : 4 * z.re ^ 2 * z.im ^ 2 ≤ z.im ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [hx2] : 4 * z.re ^ 2 ≤ 1) him).trans_eq (one_mul _)
  have hsmall : ‖1 - z ^ 2‖ ^ 2 ≤ 39 / 25 := by
    rw [Complex.sq_norm, normSq_one_sub_square]
    nlinarith [hsq, hcross, hy2]
  have hlarge := pow_lt_pow_left₀ hout (by norm_num : (0 : ℝ) ≤ 5 / 4) (by decide : 2 ≠ 0)
  nlinarith

/-- A positive Euler-point term bounds the reciprocal square of the
imaginary height of a zero. -/
theorem reciprocal_square_re_lower {z : ℂ} (hx : |z.re| ≤ 1 / 2) :
    (3 / 5 : ℝ) / (1 + z.im ^ 2) ≤ ((1 - z ^ 2)⁻¹).re := by
  have hx2 := strip_square_bound hx
  have him := sq_nonneg z.im
  have hr : 0 < (1 - z ^ 2).re := by rw [re_one_sub_square]; linarith
  have hne : 1 - z ^ 2 ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hr
    exact (lt_irrefl _ hr)
  have hnorm : Complex.normSq (1 - z ^ 2) ≤ (5 / 4) * (1 + z.im ^ 2) ^ 2 := by
    rw [normSq_one_sub_square]
    have hsq := pow_le_pow_left₀
      (by rw [re_one_sub_square] at hr; exact hr.le : 0 ≤ 1 - (z.re ^ 2 - z.im ^ 2))
      (by linarith [sq_nonneg z.re] : 1 - (z.re ^ 2 - z.im ^ 2) ≤ 1 + z.im ^ 2) 2
    have hcross := mul_le_mul_of_nonneg_right (by linarith [hx2] : 4 * z.re ^ 2 ≤ 1) him
    nlinarith [hsq, hcross, sq_nonneg (z.im ^ 2 - 1)]
  rw [Complex.inv_re, div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr hne)]
  calc
    _ ≤ (3 / 5 : ℝ) * ((5 / 4) * (1 + z.im ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = ((3 / 4 : ℝ) * (1 + z.im ^ 2)) * (1 + z.im ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [re_one_sub_square]
      linarith

/-- The larger centered disk leaves every other zero far into the left half
of the squared coordinate. -/
theorem large_disc_square_re {z : ℂ} (hx : |z.re| ≤ 1 / 2)
    (hout : 11 / 4 < ‖z ^ 2‖) : (z ^ 2).re < -(9 / 4) := by
  have hx2 := strip_square_bound hx
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at hout
  simp only [pow_two, Complex.mul_re]
  nlinarith

/-- The boundary lower bound in one polynomial reduction step. On the
unit circle the reversal and the original polynomial have the same norm. -/
theorem schur_boundary_step {q reversal : ℂ} {a b bound : ℝ}
    (hreversal : ‖reversal‖ = ‖q‖) (hab : |b| < |a|)
    (hbound : bound ≤ ‖(a : ℂ) * q - (b : ℂ) * reversal‖) :
    bound / (|a| + |b|) ≤ ‖q‖ := by
  have hpositive : 0 < |a| + |b| := by linarith [abs_nonneg b]
  apply (div_le_iff₀ hpositive).mpr
  calc
    bound ≤ ‖(a : ℂ) * q - (b : ℂ) * reversal‖ := hbound
    _ ≤ ‖(a : ℂ) * q‖ + ‖(b : ℂ) * reversal‖ := norm_sub_le _ _
    _ = ‖q‖ * (|a| + |b|) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hreversal]
      ring

/-- The compactly supported kernel is small and summably bounded on
every zero outside the enlarged disk. -/
theorem compact_kernel_bounds {z : ℂ} {numerator : ℝ}
    (hout : 11 / 4 < ‖z ^ 2‖) (hnum : numerator ≤ 5 / 2) :
    numerator / (4 * ‖z ^ 2‖) < 5 / 22 ∧
      numerator / (4 * ‖z ^ 2‖) ≤ 1 / (1 + z.im ^ 2) := by
  have hu : 0 < ‖z ^ 2‖ := by linarith
  have hy : z.im ^ 2 ≤ ‖z ^ 2‖ := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re]
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 1 + z.im ^ 2)
    linarith

/-- The cutoff that balances the Gaussian prime tail with the remote zeros. -/
theorem gaussian_cutoff_exponent {T L : ℝ} (hT : 0 < T) :
    let Y := (1 + Real.sqrt 10) * T + L
    Y / 2 - Y ^ 2 / (4 * T) = -(9 / 4) * T - Real.sqrt 10 / 2 * L - L ^ 2 / (4 * T) := by
  dsimp
  have hs : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  calc
    _ = (1 - (Real.sqrt 10) ^ 2) / 4 * T - Real.sqrt 10 / 2 * L - L ^ 2 / (4 * T) := by
      field_simp [hT.ne']
      ring
    _ = _ := by rw [hs]; ring

/-- A displaced real squared zero has a uniform separation from the
central response, including when the displacement is negative. -/
theorem gaussian_displaced_zero_gap {T u : ℝ} (hT : 1 ≤ T) (hu : |u| ≤ 1) :
    |u| / 2 ≤ |Real.exp (T * u) - 1| := by
  rcases le_total 0 u with h | h
  · have hscale := mul_le_mul_of_nonneg_right hT h
    have he := Real.add_one_le_exp (T * u)
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    linarith
  · have hv : 0 ≤ -u := neg_nonneg.mpr h
    have hvone : -u ≤ 1 := by simpa only [abs_of_nonpos h] using hu
    have hscale := mul_le_mul_of_nonneg_right hT hv
    have he : 1 + -u ≤ Real.exp (T * -u) := by
      linarith only [Real.add_one_le_exp (T * -u), hscale]
    have hmul : 1 ≤ (1 - (-u) / 2) * (1 + -u) := by
      nlinarith only [mul_nonneg hv (show 0 ≤ 1 - (-u) by linarith)]
    have hprod : 1 ≤ (1 - (-u) / 2) * Real.exp (T * -u) :=
      hmul.trans (mul_le_mul_of_nonneg_left he (by linarith))
    have hexp : Real.exp (T * u) ≤ 1 - (-u) / 2 := by
      rw [show T * u = -(T * -u) by ring, Real.exp_neg, inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr hprod
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    linarith

/-- The geometric Fourier tail at a retained Mellin quadrature node. -/
theorem adaptive_fourier_tail_factor {S w : ℝ} (hS : 1 ≤ S) (hw : 0 < w) (hhead : w ≤ 2 * S) :
    (2 * S / w + 1) * (1 + 1 / w) + 1 / w ^ 2 ≤ 13 * S ^ 2 / w ^ 2 := by
  have hSnonneg : 0 ≤ S := by linarith
  have hwsq : w ^ 2 ≤ (2 * S) ^ 2 := by
    exact (sq_le_sq₀ hw.le (by positivity)).mpr hhead
  have hlin := mul_le_mul_of_nonneg_left hhead (show 0 ≤ 2 * S + 1 by linarith)
  have hSsq : S ≤ S ^ 2 := by nlinarith [mul_nonneg hSnonneg (sub_nonneg.mpr hS)]
  have hSone : 1 ≤ S ^ 2 := hS.trans hSsq
  calc
    _ = (w ^ 2 + (2 * S + 1) * w + (2 * S + 1)) / w ^ 2 := by
      field_simp [hw.ne']
      ring
    _ ≤ _ := (div_le_div_iff_of_pos_right (sq_pos_of_pos hw)).mpr (by nlinarith)

/-- The reciprocal records each zero in a bounded sector with summable
mass controlled by the real logarithmic derivative at the Euler point. -/
theorem reciprocal_strip_mass {z : ℂ} (hx : |z.re| ≤ 1 / 2) :
    ‖(1 - z ^ 2)⁻¹‖ ≤ 4 / 3 ∧
      ‖(1 - z ^ 2)⁻¹‖ ≤ (20 / 9 : ℝ) * ((1 - z ^ 2)⁻¹).re := by
  have hden : (3 / 4 : ℝ) * (1 + z.im ^ 2) ≤ ‖1 - z ^ 2‖ := by
    calc
      (3 / 4 : ℝ) * (1 + z.im ^ 2) ≤ (1 - z ^ 2).re := by
        rw [re_one_sub_square]
        linarith [strip_square_bound hx, sq_nonneg z.im]
      _ ≤ |(1 - z ^ 2).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hpos : 0 < ‖1 - z ^ 2‖ := lt_of_lt_of_le (by positivity) hden
  have hupper : ‖(1 - z ^ 2)⁻¹‖ ≤ (4 / 3 : ℝ) / (1 + z.im ^ 2) := by
    rw [norm_inv, inv_eq_one_div]
    apply (div_le_div_iff₀ hpos (by positivity)).mpr
    linarith
  constructor
  · apply hupper.trans
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg z.im]
  · calc
      _ ≤ _ := hupper
      _ = (20 / 9 : ℝ) * ((3 / 5 : ℝ) / (1 + z.im ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_square_re_lower hx) (by norm_num)

/-- At the specified widths, a point can be omitted by at most one
of the separated slopes. -/
theorem disjoint_slit_slopes {n a b s t : ℝ} (hn : 0 < n) (ha : 1 / (3 * n) < a)
    (hst : 1 / (4 * n) ≤ |s - t|) (hs : |b - s * a| < 1 / (100 * n ^ 2))
    (ht : |b - t * a| < 1 / (100 * n ^ 2)) : False := by
  have ha' : 0 < a := (by positivity : 0 < 1 / (3 * n)).trans ha
  have hl : 1 / (12 * n ^ 2) < |s - t| * a := by
    calc
      _ = (1 / (4 * n)) * (1 / (3 * n)) := by ring
      _ < (1 / (4 * n)) * a := mul_lt_mul_of_pos_left ha (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hst ha'.le
  have hu : |s - t| * a < 2 / (100 * n ^ 2) := by
    calc
      |s - t| * a = |(s - t) * a| := by rw [abs_mul, abs_of_pos ha']
      _ = |(b - t * a) - (b - s * a)| := by congr 1 <;> ring
      _ ≤ |b - t * a| + |b - s * a| := abs_sub _ _
      _ < _ := (add_lt_add ht hs).trans_eq (by ring)
  have hc : (2 : ℝ) / (100 * n ^ 2) < 1 / (12 * n ^ 2) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_pos_of_pos hn]
  exact (not_lt_of_ge hc.le) (hl.trans hu)

/-- A finite set of candidates with a strict majority in a given interval
forces any median to belong to that interval. -/
theorem median_in_good_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ} {m lo hi : ℝ} {good below above : Finset ι}
    (hg : ∀ i ∈ good, lo ≤ f i ∧ f i ≤ hi)
    (hb : ∀ i ∈ below, f i ≤ m) (ha : ∀ i ∈ above, m ≤ f i)
    (hgb : Fintype.card ι < good.card + below.card)
    (hga : Fintype.card ι < good.card + above.card) : lo ≤ m ∧ m ≤ hi := by
  constructor
  · by_contra h
    have hd : Disjoint good below := Finset.disjoint_left.mpr fun i hig hib =>
      h ((hg i hig).1.trans (hb i hib))
    have hs := (good ∪ below).card_le_univ
    rw [Finset.card_union_of_disjoint hd] at hs
    exact (not_lt_of_ge hs) hgb
  · by_contra h
    have hd : Disjoint good above := Finset.disjoint_left.mpr fun i hig hia =>
      h ((ha i hia).trans (hg i hig).2)
    have hs := (good ∪ above).card_le_univ
    rw [Finset.card_union_of_disjoint hd] at hs
    exact (not_lt_of_ge hs) hga

end BSD.MellinEulerDisc

#print axioms BSD.MellinEulerDisc.re_lower_of_tail_bound
#print axioms BSD.MellinEulerDisc.bound_zero_of_positive_real_part
#print axioms BSD.MellinEulerDisc.logarithmic_coefficients_limits
#print axioms BSD.MellinEulerDisc.two_coordinate_form_nonneg_iff
#print axioms BSD.MellinEulerDisc.positivity_tests_iff_leading_zero
#print axioms BSD.MellinEulerDisc.euler_positivity_iff_rate_one
#print axioms BSD.MellinEulerDisc.crossover_bounds
#print axioms BSD.MellinEulerDisc.distant_zero_square_re
#print axioms BSD.MellinEulerDisc.reciprocal_square_re_lower
#print axioms BSD.MellinEulerDisc.large_disc_square_re
#print axioms BSD.MellinEulerDisc.schur_boundary_step
#print axioms BSD.MellinEulerDisc.compact_kernel_bounds
#print axioms BSD.MellinEulerDisc.gaussian_cutoff_exponent
#print axioms BSD.MellinEulerDisc.gaussian_displaced_zero_gap
#print axioms BSD.MellinEulerDisc.adaptive_fourier_tail_factor
#print axioms BSD.MellinEulerDisc.reciprocal_strip_mass
#print axioms BSD.MellinEulerDisc.disjoint_slit_slopes
#print axioms BSD.MellinEulerDisc.median_in_good_interval
