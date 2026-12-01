import Mathlib

/-! Two computations relevant to the proposed spectral proof of rational BSD.
The claimed height-dependent conjugacy fails for a non-torsion point and its
double. The symmetric Cesàro cutoff diverges on both sides of the center. -/

namespace BSD.SpectralAudit

open Filter
open scoped Topology

private noncomputable def torus (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, a⁻¹]

private theorem trace_torus (a : ℝ) : (torus a).trace = a + a⁻¹ := by
  simp [torus, Fin.sum_univ_two]

private theorem torus_mul (a b : ℝ) : torus a * torus b = torus (a * b) := by
  rw [torus, torus, Matrix.diagonal_mul_diagonal]
  unfold torus
  congr 1
  funext i
  fin_cases i <;> simp [mul_inv_rev, mul_comm]

private theorem trace_eq_of_conjugate {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (S : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (h : A = (S : Matrix (Fin 2) (Fin 2) ℝ) * B *
      (↑S⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) : A.trace = B.trace := by
  rw [h]
  calc
    _ = ((↑S⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * ((↑S : Matrix (Fin 2) (Fin 2) ℝ) * B)).trace :=
      Matrix.trace_mul_comm _ _
    _ = B.trace := by rw [← mul_assoc]; simp

private theorem eq_or_inv_of_trace {a b : ℝ} (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : b = a ∨ b = a⁻¹ := by
  have hfactor : (b - a) * (b - a⁻¹) = 0 := by
    by_cases ha : a = 0
    · subst a
      simp only [zero_add, inv_zero] at h
      have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
      have hf := congrArg (b * ·) h
      simp only [mul_zero, mul_add, hb'] at hf
      nlinarith [sq_nonneg b]
    · calc
        _ = b * ((b + b⁻¹) - (a + a⁻¹)) := by field_simp; ring
        _ = 0 := by rw [← h, sub_self, mul_zero]
  simpa only [sub_eq_zero] using mul_eq_zero.mp hfactor

/-- A point of positive canonical height and its double have heights `h`
and `4*h`. Their sum has height `9*h`. The claimed torus conjugacy is
incompatible with these scalings, even over the reals. -/
theorem height_torus_conjugacy_impossible
    {h a b c : ℝ} (hh : 0 < h) (hc : c ≠ 0)
    (ha : Real.log |a| = 2 * h) (hb : Real.log |b| = 2 * (4 * h))
    (hcc : Real.log |c| = 2 * (9 * h))
    (S : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    torus c ≠ (S : Matrix (Fin 2) (Fin 2) ℝ) * (torus a * torus b) *
      (↑S⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro heq
  have ha' : a ≠ 0 := by rintro rfl; norm_num at ha; linarith
  have hb' : b ≠ 0 := by rintro rfl; norm_num at hb; linarith
  have htr := trace_eq_of_conjugate S heq
  rw [torus_mul, trace_torus, trace_torus] at htr
  have hlog : Real.log (a * b) = 10 * h := by
    rw [Real.log_mul ha' hb', ← Real.log_abs a, ← Real.log_abs b, ha, hb]
    ring
  rw [Real.log_abs] at hcc
  rcases eq_or_inv_of_trace hc htr.symm with hca | hca
  · rw [hca, hlog] at hcc
    linarith
  · rw [hca, Real.log_inv, hlog] at hcc
    linarith

/-- The symmetric cutoff in logarithmic coordinates, for a noncentral exponent. -/
noncomputable def cesaro (a T : ℝ) : ℝ :=
  (Real.exp (a * T) - Real.exp (-a * T)) / (a * T)

private theorem cesaro_pos_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (cesaro a) atTop atTop := by
  have hscale : Tendsto (fun T : ℝ => a * T) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  have hpos : Tendsto (fun t : ℝ => Real.exp t / t) atTop atTop := by
    simpa using (Real.tendsto_exp_div_pow_atTop 1)
  have hneg : Tendsto (fun t : ℝ => Real.exp (-t) / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  have hd : Tendsto (fun t : ℝ => Real.exp t / t + -(Real.exp (-t) / t)) atTop atTop :=
    hpos.atTop_add (by simpa only [neg_zero] using hneg.neg)
  have heq : cesaro a =
      (fun t : ℝ => Real.exp t / t + -(Real.exp (-t) / t)) ∘ (fun T : ℝ => a * T) := by
    funext T
    simp only [Function.comp_apply, cesaro, neg_mul, sub_eq_add_neg, add_div, neg_div]
  rw [heq]
  exact hd.comp hscale

/-- Equation (351) in the preprint gives the wrong limit for a negative exponent. -/
theorem cesaro_limit_nonneutral {a : ℝ} (ha : a ≠ 0) : Tendsto (cesaro a) atTop atTop := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have heq : cesaro a = cesaro (-a) := by
      funext T
      rw [cesaro, cesaro, neg_neg, neg_mul, div_neg]
      ring
    rw [heq]
    exact cesaro_pos_limit (neg_pos.mpr hneg)
  · exact cesaro_pos_limit hpos

/-- At a good prime, the Frobenius polynomial of the Tate module does not
vanish at the cyclotomic eigenvalue. Consequently an equivariant linear map
to the cyclotomic line must be zero. -/
theorem no_frobenius_equivariant_linear_functional
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p a : K} (heval : p ^ 2 - a * p + p ≠ 0)
    (F : V →ₗ[K] V) (hF : ∀ v, F (F v) - a • F v + p • v = 0)
    (φ : V →ₗ[K] K) (hφ : ∀ v, φ (F v) = p * φ v) :
    φ = 0 := by
  ext v
  have hh := congrArg φ (hF v)
  simp only [map_add, map_sub, map_smul, hφ, smul_eq_mul, map_zero] at hh
  have hz : (p ^ 2 - a * p + p) * φ v = 0 := by
    linear_combination hh
  exact (mul_eq_zero.mp hz).resolve_left heval

end BSD.SpectralAudit

#print axioms BSD.SpectralAudit.height_torus_conjugacy_impossible
#print axioms BSD.SpectralAudit.cesaro_limit_nonneutral
#print axioms BSD.SpectralAudit.no_frobenius_equivariant_linear_functional
