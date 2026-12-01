import Mathlib

/-! Weight-two pullback to the level used for the Euler-factor comparison for
234446.a1. The construction checks both the transformation law and cusps. -/

namespace BSD.MellinModularPullback

open Matrix Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups Pointwise

private noncomputable def scaling (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ where
  val := !![(p : ℝ), 0; 0, 1]
  inv := !![(p : ℝ)⁻¹, 0; 0, 1]
  val_inv := by
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hn]
  inv_val := by
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hn]

private theorem scaling_conj (N p : ℕ) (hp : 0 < p) :
    (Gamma0 (N * p) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaling p hp)⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  intro A hA
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    inv_inv, ConjAct.toConjAct_smul]
  change A ∈ (Gamma0 (N * p)).map (mapGL ℝ) at hA
  obtain ⟨γ, hγ, rfl⟩ := hA
  change ((γ 1 0 : ℤ) : ZMod (N * p)) = 0 at hγ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨v, hv⟩ := hγ
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    !![γ 0 0, (p : ℤ) * γ 0 1; (N : ℤ) * v, γ 1 1]
  have hdet : B.det = 1 := by
    have hγd : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.property
    rw [Matrix.det_fin_two, hv, Nat.cast_mul] at hγd
    norm_num [B, Matrix.det_fin_two]
    linear_combination hγd
  change scaling p hp * (mapGL ℝ γ) * (scaling p hp)⁻¹ ∈ (Gamma0 N).map (mapGL ℝ)
  refine ⟨⟨B, hdet⟩, ?_, ?_⟩
  · change ((B 1 0 : ℤ) : ZMod N) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨v, rfl⟩
  · apply (eq_mul_inv_iff_mul_eq).2
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (B.map (Int.cast : ℤ → ℝ) * !![(p : ℝ), 0; 0, 1]) i j =
      (!![(p : ℝ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.map_apply, hv, Nat.cast_mul]
    all_goals ring

private theorem gamma0_of_dvd {N M : ℕ} (h : N ∣ M) :
    (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  intro A hA
  change A ∈ (Gamma0 M).map (mapGL ℝ) at hA
  obtain ⟨γ, hγ, rfl⟩ := hA
  change ((γ 1 0 : ℤ) : ZMod M) = 0 at hγ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  change mapGL ℝ γ ∈ (Gamma0 N).map (mapGL ℝ)
  refine ⟨γ, ?_, rfl⟩
  change ((γ 1 0 : ℤ) : ZMod N) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (show (N : ℤ) ∣ (M : ℤ) from by exact_mod_cast h).trans hγ

private def restrictCusp {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ' ≤ Γ) (f : CuspForm Γ k) : CuspForm Γ' k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (h hg)
  holo' := f.holo'
  zero_at_cusps' hc := by
    obtain ⟨g, hg, hgp, hgc⟩ := hc
    exact f.zero_at_cusps' ⟨g, h hg, hgp, hgc⟩

@[simp] private theorem restrictCusp_value {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ' ≤ Γ) (f : CuspForm Γ k) (z : ℍ) : restrictCusp h f z = f z := rfl

/-- Pull back a form to level N times p by the diagonal matrix with entries p and 1. -/
noncomputable def weightTwoPullback {N p : ℕ} (hp : 0 < p)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    CuspForm (Gamma0 (N * p) : Subgroup (GL (Fin 2) ℝ)) 2 :=
  restrictCusp (scaling_conj N p hp) (CuspForm.translate f (scaling p hp))

theorem weightTwoPullback_value {N p : ℕ} (hp : 0 < p)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (z : ℍ) :
    weightTwoPullback hp f z = (p : ℂ) * f (scaling p hp • z) := by
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] scaling p hp) z = _
  simp [ModularForm.slash_apply, σ, hp, UpperHalfPlane.denom, scaling, mul_comm]

/-- The oldform whose centered Mellin transform is the Euler-factor
comparison at 2. For the test curve take N = 234446. -/
noncomputable def secondOldform {N : ℕ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    CuspForm (Gamma0 (N * 4) : Subgroup (GL (Fin 2) ℝ)) 2 :=
  restrictCusp (gamma0_of_dvd (show N ∣ N * 4 from ⟨4, rfl⟩)) f -
    (2 : ℂ) • restrictCusp (gamma0_of_dvd (show N * 2 ∣ N * 4 from ⟨2, by omega⟩))
      (weightTwoPullback (p := 2) (by decide) f) +
    weightTwoPullback (p := 4) (by decide) f

theorem secondOldform_value {N : ℕ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (z : ℍ) :
    secondOldform f z = f z - 4 * f (scaling 2 (by decide) • z) +
      4 * f (scaling 4 (by decide) • z) := by
  simp [secondOldform, weightTwoPullback_value, smul_eq_mul]
  ring

/-- The form recovered from the balanced bad-prime relabeling of all
additive test functions along auxiliary-prime towers. -/
noncomputable def balancedBadPrimeOldform {N : ℕ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    CuspForm (Gamma0 (N * 4) : Subgroup (GL (Fin 2) ℝ)) 2 :=
  (33 / 4 : ℂ) • restrictCusp (gamma0_of_dvd (show N ∣ N * 4 from ⟨4, rfl⟩)) f -
    (4 : ℂ) • restrictCusp (gamma0_of_dvd (show N * 2 ∣ N * 4 from ⟨2, by omega⟩))
      (weightTwoPullback (p := 2) (by decide) f) +
    weightTwoPullback (p := 4) (by decide) f

theorem balancedBadPrimeOldform_value {N : ℕ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (z : ℍ) :
    balancedBadPrimeOldform f z = (33 / 4 : ℂ) * f z - 8 * f (scaling 2 (by decide) • z) +
      4 * f (scaling 4 (by decide) • z) := by
  simp [balancedBadPrimeOldform, weightTwoPullback_value, smul_eq_mul]
  ring

private theorem scaling_coe_smul {p : ℕ} (hp : 0 < p) (z : ℍ) :
    (↑(scaling p hp • z) : ℂ) = (p : ℂ) * (z : ℂ) := by
  have hdet : 0 < (scaling p hp).det.val := by
    simp [GeneralLinearGroup.det, scaling, Matrix.det_fin_two, hp]
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, scaling]

/-- The weight-four form whose central Mellin value gives the logarithmic
Mellin convolution at a rational shift. -/
noncomputable def weightFourProduct {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    CuspForm (Gamma0 (N * a * b) : Subgroup (GL (Fin 2) ℝ)) 4 :=
  let fa := restrictCusp (gamma0_of_dvd (show N * a ∣ N * a * b from ⟨b, rfl⟩))
    (weightTwoPullback ha f)
  let fb := restrictCusp (gamma0_of_dvd (show N * b ∣ N * a * b from ⟨a, by ac_rfl⟩))
    (weightTwoPullback hb f)
  ((a : ℂ) * (b : ℂ))⁻¹ • fa.mulModularForm (ModularFormClass.modularForm fb)

theorem weightFourProduct_value {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (z : ℍ) :
    weightFourProduct ha hb f z = f (scaling a ha • z) * f (scaling b hb • z) := by
  change ((a : ℂ) * (b : ℂ))⁻¹ * (weightTwoPullback ha f z * weightTwoPullback hb f z) = _
  rw [weightTwoPullback_value, weightTwoPullback_value]
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

/-- The point of height y on the positive imaginary axis. -/
def imaginaryPoint (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(y : ℂ) * Complex.I, by simpa using hy⟩

/-- At height y/2, the raised-level form divided by 2 gives the centered
second-difference kernel of the original form at height y. -/
theorem secondOldform_imaginaryPoint {N : ℕ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) {y : ℝ} (hy : 0 < y) :
    (1 / 2 : ℂ) * secondOldform f (imaginaryPoint (y / 2) (half_pos hy)) =
      (1 / 2 : ℂ) * f (imaginaryPoint (y / 2) (half_pos hy)) -
        2 * f (imaginaryPoint y hy) +
        2 * f (imaginaryPoint (2 * y) (mul_pos two_pos hy)) := by
  have h2 : scaling 2 (by decide) • imaginaryPoint (y / 2) (half_pos hy) =
      imaginaryPoint y hy := by
    apply UpperHalfPlane.ext
    rw [scaling_coe_smul]
    simp only [imaginaryPoint, UpperHalfPlane.coe_mk, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have h4 : scaling 4 (by decide) • imaginaryPoint (y / 2) (half_pos hy) =
      imaginaryPoint (2 * y) (mul_pos two_pos hy) := by
    apply UpperHalfPlane.ext
    rw [scaling_coe_smul]
    simp only [imaginaryPoint, UpperHalfPlane.coe_mk, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  rw [secondOldform_value, h2, h4]
  ring

/-- The divisors obtained by multiplication by `N` omit the divisor `1`.
This gives strict positivity of the weight-two Eisenstein difference at indices divisible by `N`. -/
theorem sigma_one_mul_strict {N n : ℕ} (hN : 1 < N) (hn : 0 < n) :
    N * ArithmeticFunction.sigma 1 n < ArithmeticFunction.sigma 1 (N * n) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
  have hNpos : 0 < N := by omega
  have hprod : N * n ≠ 0 := (Nat.mul_pos hNpos hn).ne'
  let S := n.divisors.image (N * ·)
  have hsum : ∑ d ∈ S, d = N * ∑ d ∈ n.divisors, d := by
    unfold S
    rw [Finset.sum_image]
    · exact (Finset.mul_sum ..).symm
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hNpos hab
  have hsubset : insert 1 S ⊆ (N * n).divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hprod⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left N (Nat.mem_divisors.mp he).1, hprod⟩
  have hone : 1 ∉ S := by
    intro hd
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hd
    have hepos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hn
    nlinarith
  have hbound : ∑ d ∈ insert 1 S, d ≤ ∑ d ∈ (N * n).divisors, d :=
    Finset.sum_le_sum_of_subset hsubset
  rw [Finset.sum_insert hone, hsum] at hbound
  omega

private theorem sq_dvd_power_remainder {R : Type*} [CommRing R] (d : R) (m : ℕ) :
    d ^ 2 ∣ (1 + d) ^ m - 1 - (m : R) * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(1 + d) * c + (m : R), ?_⟩
    calc
      _ = (1 + d) * ((1 + d) ^ m - 1 - (m : R) * d) + (m : R) * d ^ 2 := by
        rw [pow_succ, Nat.cast_succ]
        ring
      _ = _ := by rw [hc]; ring

/-- Lifting a congruence to one to arbitrarily high prime-power precision by taking powers. -/
theorem pow_congruence_to_one {R : Type*} [CommRing R] (p : ℕ) (x : R)
    (hx : (p : R) ∣ x - 1) (n : ℕ) : (p : R) ^ (n + 1) ∣ x ^ (p ^ n) - 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let d := (p : R) ^ (n + 1) * c
    have heq : x ^ (p ^ n) = 1 + d := by
      dsimp [d]
      linear_combination hc
    have hsq : (p : R) ^ (n + 2) ∣ d ^ 2 := by
      refine ⟨(p : R) ^ n * c ^ 2, ?_⟩
      dsimp [d]
      rw [mul_pow, ← pow_mul, show (n + 1) * 2 = n + 2 + n by omega, pow_add, mul_assoc]
    have hlin : (p : R) ^ (n + 2) ∣ (p : R) * d := by
      refine ⟨c, ?_⟩
      dsimp [d]
      rw [pow_succ' (p : R) (n + 1), mul_assoc]
    have h := dvd_add (dvd_trans hsq (sq_dvd_power_remainder d p)) hlin
    rw [sub_add_cancel, ← heq, ← pow_mul, ← pow_succ] at h
    exact h

private theorem sum_last_power (p : ℕ) [Fact p.Prime] :
    (∑ t : ZMod p, t ^ (p - 1)) = -1 := by
  classical
  have hterm (t : ZMod p) : t ^ (p - 1) = 1 - (if t = 0 then 1 else 0) := by
    rw [ZMod.pow_card_sub_one]
    by_cases h : t = 0 <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp

/-- The projective-line trace of a pure power vanishes at degrees `(p - 1) * p^n`.
The coefficient ring may itself be a polynomial ring. -/
theorem projective_trace_at_weight_step {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) (n : ℕ) :
    a ^ ((p - 1) * p ^ n) +
      (∑ t : ZMod p, (ZMod.castHom (dvd_refl p) R t * a + b) ^ ((p - 1) * p ^ n)) = 0 := by
  let inc := ZMod.castHom (dvd_refl p) R
  have hsmall (j : ℕ) (hj : j < p - 1) : (∑ t : ZMod p, (inc t) ^ j) = 0 := by
    simp only [← map_pow, ← map_sum]
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by simpa using hj), map_zero]
  have hlast : (∑ t : ZMod p, (inc t) ^ (p - 1)) = -1 := by
    simp only [← map_pow, ← map_sum, sum_last_power, map_neg, map_one]
  have hbase : a ^ (p - 1) + (∑ t : ZMod p, (inc t * a + b) ^ (p - 1)) = 0 := by
    have hval : (∑ t : ZMod p, (inc t * a + b) ^ (p - 1)) = -(a ^ (p - 1)) := by
      calc
        _ = ∑ j ∈ Finset.range ((p - 1) + 1),
            (∑ t : ZMod p, (inc t) ^ j) * (a ^ j * b ^ (p - 1 - j) * ((p - 1).choose j : R)) := by
          simp_rw [add_pow, mul_pow]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          ring
        _ = _ := by
          rw [Finset.sum_range_succ, hlast]
          have hvanish : (∑ j ∈ Finset.range (p - 1),
              (∑ t : ZMod p, (inc t) ^ j) * (a ^ j * b ^ (p - 1 - j) * ((p - 1).choose j : R))) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [hsmall j (Finset.mem_range.mp hj), zero_mul]
          simp [hvanish]
    rw [hval, add_neg_cancel]
  change a ^ ((p - 1) * p ^ n) + (∑ t : ZMod p, (inc t * a + b) ^ ((p - 1) * p ^ n)) = 0
  calc
    _ = (a ^ (p - 1) + (∑ t : ZMod p, (inc t * a + b) ^ (p - 1))) ^ (p ^ n) := by
      rw [add_pow_char_pow, sum_pow_char_pow]
      simp only [← pow_mul]
    _ = 0 := by rw [hbase, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

/-- A rank-one substitution has zero projective-line trace in every positive
degree divisible by `p - 1`. This is the local calculation for `U_p`. -/
theorem projective_trace_rank_one (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : 0 < k) (hdvd : p - 1 ∣ k) (P : ZMod p → ZMod p → ZMod p)
    (hscale : ∀ u x y, P (u * x) (u * y) = u ^ k * P x y)
    (a b x y : ZMod p) :
    P (a * x) (a * y) + (∑ t : ZMod p, P ((a * t + b) * x) ((a * t + b) * y)) = 0 := by
  have heq (t : ZMod p) : t ^ k = t ^ (p - 1) := by
    by_cases ht : t = 0
    · have hp' : p - 1 ≠ 0 := by have hp := (Fact.out : p.Prime).one_lt; omega
      simp [ht, zero_pow hk.ne', zero_pow hp']
    · obtain ⟨j, hj⟩ := hdvd
      rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one ht, one_pow]
  simp_rw [hscale]
  rw [← Finset.sum_mul, ← add_mul]
  simp_rw [heq]
  have h := projective_trace_at_weight_step p a b 0
  have h' : a ^ (p - 1) + (∑ t : ZMod p, (a * t + b) ^ (p - 1)) = 0 := by
    simpa [ZMod.castHom_apply, mul_comm] using h
  rw [h', zero_mul]

open Polynomial in
/-- An alternative weight sequence at 13 retains its central coefficient in the
projective-line trace. This compares the trace before any period normalization. -/
theorem projective_trace_central_coefficient_at_13 (n : ℕ) :
    ((1 : (ZMod 13)[X]) + ∑ t : ZMod 13, (X + C t) ^ (168 * 13 ^ n)).coeff (84 * 13 ^ n) = -1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hsmall : Nat.choose 12 6 ≡ 1 [MOD 13] := by decide
  have hbase : Nat.choose 168 84 ≡ 1 [MOD 13] := by
    apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 13)).trans
    change Nat.choose 12 6 * Nat.choose 12 6 ≡ 1 [MOD 13]
    simpa using hsmall.mul hsmall
  have hchoose : (Nat.choose (168 * 13 ^ n) (84 * 13 ^ n) : ZMod 13) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, mul_comm 168, mul_comm 84]
    exact (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 13)).trans hbase
  have hpos : 0 < 84 * 13 ^ n := by positivity
  rw [coeff_add, coeff_one, if_neg hpos.ne', zero_add, finsetSum_coeff]
  simp_rw [coeff_X_add_C_pow, show 168 * 13 ^ n - 84 * 13 ^ n = 84 * 13 ^ n by omega,
    hchoose, mul_one]
  convert sum_last_power 13 using 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t = 0
  · simp [ht, zero_pow hpos.ne']
  · rw [show 84 * 13 ^ n = (13 - 1) * (7 * 13 ^ n) by ring, pow_mul,
      ZMod.pow_card_sub_one_eq_one ht, one_pow]

open Polynomial in
private theorem coeff_affine_power {R : Type*} [CommRing R] (a : R) (k j : ℕ) :
    ((C a * X + 1) ^ k).coeff j = a ^ j * (k.choose j : R) := by
  have hterm (i : ℕ) :
      ((C a * X) ^ i * (1 : R[X]) ^ (k - i) * (k.choose i : R[X])).coeff j =
        if i = j then a ^ i * (k.choose i : R) else 0 := by
    rw [one_pow, mul_one, mul_pow, ← map_pow, ← C_eq_natCast]
    have heq : C (a ^ i) * X ^ i * C (k.choose i : R) =
        C (a ^ i * (k.choose i : R)) * X ^ i := by rw [map_mul]; ring
    rw [heq, coeff_C_mul_X_pow]
    by_cases hij : i = j
    · subst j
      simp
    · rw [if_neg (Ne.symm hij), if_neg hij]
  rw [add_pow, finsetSum_coeff]
  simp_rw [hterm]
  by_cases hj : j < k + 1
  · simp [Finset.mem_range, hj]
  · simp [Finset.mem_range, hj, Nat.choose_eq_zero_of_lt (show k < j by omega)]

open Polynomial in
/-- Extract the weighted cusp values from the polynomial identity produced by
the rank-one substitutions in `U_p^s`. The ring can be a residue ring. -/
theorem endpoint_sum_coefficient {R ι : Type*} [CommRing R] (S : Finset ι)
    (c a : ι → R) (k j : ℕ) :
    (∑ i ∈ S, C (c i) * (C (a i) * X + 1) ^ k).coeff j =
      (k.choose j : R) * ∑ i ∈ S, c i * (a i) ^ j := by
  rw [finsetSum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul, coeff_affine_power]
  ring

end BSD.MellinModularPullback

#print axioms BSD.MellinModularPullback.weightTwoPullback
#print axioms BSD.MellinModularPullback.weightTwoPullback_value
#print axioms BSD.MellinModularPullback.secondOldform_value
#print axioms BSD.MellinModularPullback.secondOldform_imaginaryPoint
#print axioms BSD.MellinModularPullback.balancedBadPrimeOldform_value
#print axioms BSD.MellinModularPullback.weightFourProduct_value
#print axioms BSD.MellinModularPullback.sigma_one_mul_strict
#print axioms BSD.MellinModularPullback.pow_congruence_to_one
#print axioms BSD.MellinModularPullback.projective_trace_at_weight_step
#print axioms BSD.MellinModularPullback.projective_trace_rank_one
#print axioms BSD.MellinModularPullback.projective_trace_central_coefficient_at_13
#print axioms BSD.MellinModularPullback.endpoint_sum_coefficient
