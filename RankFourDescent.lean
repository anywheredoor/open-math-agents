import Mathlib

/-! Duplication quartics and local obstructions to halving the fifteen
nonempty binary sums of the four rational points on curve 234446.a1. -/

namespace BSD.RankFourDescent

open Polynomial

/-- For `y² = x³ + a*x² + b*x + c` and target coordinate `s/t`, a point
with doubled x-coordinate `s/t` gives a root at its x-coordinate scaled by `t`. -/
noncomputable def halvingPolynomial (a b c s t : ℤ) : ℤ[X] :=
  X ^ 4 + (C (-4 * s) * X ^ 3 +
    C (-(2 * b * t ^ 2 + 4 * a * s * t)) * X ^ 2 +
    C (-(8 * c * t ^ 3 + 4 * b * s * t ^ 2)) * X +
    C (b ^ 2 * t ^ 4 - 4 * c * (a * t ^ 4 + s * t ^ 3)))

theorem halvingPolynomial_monic (a b c s t : ℤ) : (halvingPolynomial a b c s t).Monic := by
  unfold halvingPolynomial
  apply monic_X_pow_add
  compute_degree!

theorem halvingPolynomial_evaluation {R : Type*} [CommRing R] (a b c s t : ℤ) (z : R) :
    aeval z (halvingPolynomial a b c s t) =
      z ^ 4 + (((-4 * s : ℤ) : R) * z ^ 3 +
        ((-(2 * b * t ^ 2 + 4 * a * s * t) : ℤ) : R) * z ^ 2 +
        ((-(8 * c * t ^ 3 + 4 * b * s * t ^ 2) : ℤ) : R) * z +
        ((b ^ 2 * t ^ 4 - 4 * c * (a * t ^ 4 + s * t ^ 3) : ℤ) : R)) := by
  simp only [halvingPolynomial, map_add, map_mul, map_pow, aeval_X, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_mul]

/-- A monic integer polynomial with a rational root also has a root modulo
every prime, since the rational root must be integral. -/
theorem no_rational_root_of_no_residue_root {f : ℤ[X]} (hf : f.Monic) (p : ℕ)
    (h : ∀ z : ZMod p, aeval z f ≠ 0) (q : ℚ) : aeval q f ≠ 0 := by
  intro hq
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hf hq
  rw [hz, aeval_algebraMap_apply_eq_algebraMap_eval] at hq
  have heval : f.eval z = 0 := by
    exact_mod_cast (show ((f.eval z : ℤ) : ℚ) = 0 from hq)
  have hzmod : aeval (algebraMap ℤ (ZMod p) z) f = 0 := by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, heval, map_zero]
  exact h _ hzmod

/-- The duplication formula, with its denominator cleared, gives the
claimed polynomial identity. -/
theorem halvingPolynomial_aeval_eq_zero (a b c s t : ℤ) (x : ℚ)
    (ht : (t : ℚ) ≠ 0)
    (h : (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) ^ 2 =
      4 * (x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ)) *
      ((a : ℚ) + 2 * x + (s : ℚ) / (t : ℚ))) :
    aeval ((t : ℚ) * x) (halvingPolynomial a b c s t) = 0 := by
  simp only [halvingPolynomial, map_add, map_mul, map_pow, aeval_X, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom]
  push_cast
  linear_combination (norm := (field_simp [ht]; ring)) (t : ℚ) ^ 4 * h

def certifiedCoordinates : Fin 15 → ℤ × ℤ :=
  ![(-36, 1), (-32, 1), (152, 1), (-28, 1), (116, 1), (88, 1), (0, 1),
    (16, 1), (32, 1), (35, 1), (4, 1), (4624, 121), (24, 25), (-260, 81), (108, 1)]

def certificatePrimes : Fin 15 → ℕ := ![5, 5, 11, 11, 5, 5, 13, 5, 11, 13, 5, 5, 17, 11, 5]

theorem no_residue_root (i : Fin 15) (z : ZMod (certificatePrimes i)) :
    aeval z (halvingPolynomial (-3) (-1264) 18496
      (certifiedCoordinates i).1 (certifiedCoordinates i).2) ≠ 0 := by
  let p := certificatePrimes i
  let f := halvingPolynomial (-3) (-1264) 18496
    (certifiedCoordinates i).1 (certifiedCoordinates i).2
  have hp : p ≠ 0 := by fin_cases i <;> decide
  let _ : NeZero p := ⟨hp⟩
  have hcheck (j : Fin (certificatePrimes i)) :
      aeval (j.val : ℤ) (halvingPolynomial (-3) (-1264) 18496
        (certifiedCoordinates i).1 (certifiedCoordinates i).2) % (certificatePrimes i : ℤ) ≠ 0 := by
    rw [halvingPolynomial_evaluation]
    fin_cases i <;> revert j <;> simp [certifiedCoordinates, certificatePrimes] <;> decide
  intro hz
  change aeval z f = 0 at hz
  let j : Fin p := ⟨z.val, ZMod.val_lt z⟩
  have hcast : ((aeval (z.val : ℤ) f : ℤ) : ZMod p) = 0 := by
    change algebraMap ℤ (ZMod p) (f.eval (z.val : ℤ)) = 0
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval]
    change aeval (((z.val : ℤ) : ZMod p)) f = 0
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hz
  exact hcheck j (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast))

theorem no_halving_coordinate (i : Fin 15) (x : ℚ) :
    aeval (((certifiedCoordinates i).2 : ℚ) * x) (halvingPolynomial (-3) (-1264) 18496
      (certifiedCoordinates i).1 (certifiedCoordinates i).2) ≠ 0 :=
  no_rational_root_of_no_residue_root (halvingPolynomial_monic _ _ _ _ _)
    (certificatePrimes i) (no_residue_root i) _

noncomputable def curvePolynomial : ℤ[X] := X ^ 3 + (C (-3) * X ^ 2 + C (-1264) * X + C 18496)

theorem curvePolynomial_no_rational_root (x : ℚ) :
    x ^ 3 - 3 * x ^ 2 - 1264 * x + 18496 ≠ 0 := by
  have hm : curvePolynomial.Monic := by
    unfold curvePolynomial
    apply monic_X_pow_add
    compute_degree!
  have h3 (z : ZMod 3) : aeval z curvePolynomial ≠ 0 := by
    revert z
    simp only [curvePolynomial, map_add, map_mul, map_pow, aeval_X, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom]
    decide
  have h := no_rational_root_of_no_residue_root hm 3 h3 x
  simp only [curvePolynomial, map_add, map_mul, map_pow, aeval_X, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom] at h
  norm_num at h
  convert h using 1; ring

open WeierstrassCurve

def curve : Affine ℚ := ⟨0, -3, 0, -1264, 18496⟩

instance : curve.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve, Δ, b₂, b₄, b₆, b₈]

private theorem curve_eq {x y : ℚ} (h : curve.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 3 * x ^ 2 - 1264 * x + 18496 := by
  have heq := (curve.equation_iff x y).mp h.1
  norm_num [curve] at heq
  linarith only [heq]

private theorem curve_y_ne_zero {x y : ℚ} (h : curve.Nonsingular x y) : y ≠ 0 := by
  rintro rfl
  exact curvePolynomial_no_rational_root x (by simpa using (curve_eq h).symm)

private theorem y_ne_negY {x y : ℚ} (h : curve.Nonsingular x y) : y ≠ curve.negY x y := by
  intro heq
  apply curve_y_ne_zero h
  norm_num [curve, Affine.negY] at heq
  linarith only [heq]

theorem no_rational_two_torsion (Q : curve.Point) (hQ : (2 : ℤ) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    rw [two_zsmul, Affine.Point.add_self_of_Y_ne (y_ne_negY h)] at hQ
    cases hQ

theorem no_point_halves_certified_coordinate (i : Fin 15) (y : ℚ)
    (h : curve.Nonsingular ((certifiedCoordinates i).1 / (certifiedCoordinates i).2 : ℚ) y)
    (Q : curve.Point) :
    (2 : ℤ) • Q ≠ .some _ _ h := by
  cases Q with
  | zero =>
    intro heq
    change (2 : ℤ) • (0 : curve.Point) = _ at heq
    rw [two_zsmul, zero_add] at heq
    exact Affine.Point.some_ne_zero h heq.symm
  | some x v hv =>
    intro heq
    have hy := curve_y_ne_zero hv
    have hyn := y_ne_negY hv
    rw [two_zsmul, Affine.Point.add_self_of_Y_ne hyn] at heq
    have hx := (Affine.Point.some.inj heq).1
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hyn] at hx
    have hnum : 3 * x ^ 2 + 2 * curve.a₂ * x + curve.a₄ - curve.a₁ * v =
        3 * x ^ 2 - 6 * x - 1264 := by norm_num [curve]; ring
    have hden : v - curve.negY x v = 2 * v := by norm_num [curve, Affine.negY]; ring
    rw [hnum, hden] at hx
    have hx' : ((3 * x ^ 2 - 6 * x - 1264) / (2 * v)) ^ 2 =
        -3 + 2 * x + ((certifiedCoordinates i).1 / (certifiedCoordinates i).2 : ℚ) := by
      norm_num [curve] at hx
      linear_combination hx
    have ht : ((certifiedCoordinates i).2 : ℚ) ≠ 0 := by
      fin_cases i <;> norm_num [certifiedCoordinates]
    apply no_halving_coordinate i x
    apply halvingPolynomial_aeval_eq_zero _ _ _ _ _ _ ht
    have hcurve := curve_eq hv
    have hk : (2 * v : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hy
    calc
      _ = (2 * v) ^ 2 * (((3 * x ^ 2 - 6 * x - 1264) / (2 * v)) ^ 2) := by
        field_simp [hk]
        ring
      _ = _ := by
        rw [hx', mul_pow, hcurve]
        push_cast
        ring

/-- Absence of two-torsion allows a relation with all even coefficients to be
divided by two. Iterating this proves independence once every nonempty binary
sum is excluded from the image of doubling. -/
theorem linearIndependent_of_no_binary_half {A ι : Type*} [AddCommGroup A] [Fintype ι]
    {v : ι → A} (hTwo : ∀ P : A, (2 : ℤ) • P = 0 → P = 0)
    (hBinary : ∀ (ε : ι → Bool), (∃ i, ε i = true) → ∀ P : A,
      (∑ i, if ε i then v i else 0) ≠ (2 : ℤ) • P) : LinearIndependent ℤ v := by
  classical
  have hdescend (z : ι → ℤ) (hz : ∑ i, z i • v i = 0) :
      (∀ i, z i = 2 * (z i / 2)) ∧ (∑ i, (z i / 2) • v i) = 0 := by
    let ε (i : ι) : Bool := decide (z i % 2 ≠ 0)
    have hsum : (∑ i, z i • v i) =
        (2 : ℤ) • (∑ i, (z i / 2) • v i) + ∑ i, if ε i then v i else 0 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : z i % 2 = 0
      · have he : z i = 2 * (z i / 2) := by omega
        calc
          _ = (2 * (z i / 2)) • v i := congrArg (fun n : ℤ => n • v i) he
          _ = _ := by simp [ε, h, mul_smul]
      · have ho : z i = 2 * (z i / 2) + 1 := by omega
        calc
          _ = (2 * (z i / 2) + 1) • v i := congrArg (fun n : ℤ => n • v i) ho
          _ = _ := by simp [ε, h, add_smul, mul_smul]
    have hbinary : (∑ i, if ε i then v i else 0) =
        (2 : ℤ) • -(∑ i, (z i / 2) • v i) := by
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_right (hsum.symm.trans hz)
    have heven (i : ι) : z i % 2 = 0 := by
      by_contra hn
      have ht : ε i = true := decide_eq_true hn
      exact hBinary ε ⟨i, ht⟩ _ hbinary
    have hzero : (∑ i, if ε i then v i else 0) = 0 := by
      simp [ε, heven]
    refine ⟨fun i => by have h := heven i; omega, hTwo _ ?_⟩
    simpa only [hzero, add_zero] using hsum.symm.trans hz
  have hdiv (k : ℕ) (z : ι → ℤ) (hz : ∑ i, z i • v i = 0) (i : ι) : (2 : ℤ) ^ k ∣ z i := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      obtain ⟨he, hs⟩ := hdescend z hz
      obtain ⟨d, hd⟩ := ih (fun i => z i / 2) hs
      refine ⟨d, ?_⟩
      calc
        z i = 2 * (z i / 2) := he i
        _ = 2 * ((2 : ℤ) ^ k * d) := congrArg (fun n : ℤ => 2 * n) hd
        _ = (2 : ℤ) ^ (k + 1) * d := by rw [pow_succ', mul_assoc]
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr (hdiv (z i).natAbs z hz i)
  have hpos : 0 < (z i).natAbs := Int.natAbs_pos.mpr hn
  have hle : 2 ^ (z i).natAbs ≤ (z i).natAbs := by
    simpa using Nat.le_of_dvd hpos hd
  exact (z i).natAbs.lt_two_pow_self.not_ge hle

noncomputable def generators : Fin 4 → curve.Point :=
  ![.some (-36) 116 (curve.equation_iff_nonsingular.mp (by norm_num [Affine.equation_iff, curve])),
    .some (-32) 152 (curve.equation_iff_nonsingular.mp (by norm_num [Affine.equation_iff, curve])),
    .some (-28) 172 (curve.equation_iff_nonsingular.mp (by norm_num [Affine.equation_iff, curve])),
    .some 16 (-40) (curve.equation_iff_nonsingular.mp (by norm_num [Affine.equation_iff, curve]))]

def certifiedY : Fin 15 → ℚ :=
  ![116, 152, -1808, 172, -1180, -752, 136, -40, 88, 116, -116,
    195704 / 1331, -16432 / 125, -109324 / 729, 1052]

noncomputable def certifiedPoint (i : Fin 15) : curve.Point :=
  .some ((certifiedCoordinates i).1 / (certifiedCoordinates i).2) (certifiedY i)
    (curve.equation_iff_nonsingular.mp (by
      fin_cases i <;> norm_num [Affine.equation_iff, curve, certifiedCoordinates, certifiedY]))

noncomputable def pointsSelectedBy (mask : ℕ) : curve.Point :=
  (if mask.testBit 0 then generators 0 else 0) +
    (if mask.testBit 1 then generators 1 else 0) +
    (if mask.testBit 2 then generators 2 else 0) +
    (if mask.testBit 3 then generators 3 else 0)

theorem selected_points_have_certified_coordinates (i : Fin 15) :
    pointsSelectedBy (i.val + 1) = certifiedPoint i := by
  fin_cases i <;>
    norm_num [pointsSelectedBy, Nat.testBit, Nat.shiftRight_eq_div_pow, generators,
      Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      certifiedPoint, certifiedCoordinates,
      certifiedY, Affine.Point.add_of_X_ne, Affine.slope, Affine.addX, Affine.addY,
      Affine.negAddY, Affine.negY, curve]

private def selectionMask (ε : Fin 4 → Bool) : ℕ :=
  (if ε 0 then 1 else 0) + (if ε 1 then 2 else 0) +
    (if ε 2 then 4 else 0) + (if ε 3 then 8 else 0)

private theorem selectionMask_lt (ε : Fin 4 → Bool) : selectionMask ε < 16 := by
  unfold selectionMask
  split_ifs <;> decide

private theorem selectionMask_pos (ε : Fin 4 → Bool) (hε : ∃ i, ε i = true) :
    0 < selectionMask ε := by
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
    norm_num [selectionMask, h0, h1, h2, h3]
  obtain ⟨i, hi⟩ := hε
  fin_cases i
  · exact Bool.false_ne_true (h0.symm.trans hi)
  · exact Bool.false_ne_true (h1.symm.trans hi)
  · exact Bool.false_ne_true (h2.symm.trans hi)
  · exact Bool.false_ne_true (h3.symm.trans hi)

private theorem sum_eq_pointsSelectedBy (ε : Fin 4 → Bool) :
    (∑ i, if ε i then generators i else 0) = pointsSelectedBy (selectionMask ε) := by
  rw [Fin.sum_univ_four]
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
    norm_num [selectionMask, pointsSelectedBy, h0, h1, h2, h3, Nat.testBit, Nat.shiftRight_eq_div_pow]

/-- The four rational points on the integral model of 234446.a1 are independent. -/
theorem generators_independent : LinearIndependent ℤ generators := by
  apply linearIndependent_of_no_binary_half no_rational_two_torsion
  intro ε hε P
  have hpos := selectionMask_pos ε hε
  have hlt := selectionMask_lt ε
  let i : Fin 15 := ⟨selectionMask ε - 1, by omega⟩
  have hm : i.val + 1 = selectionMask ε := by
    change selectionMask ε - 1 + 1 = selectionMask ε
    omega
  rw [sum_eq_pointsSelectedBy ε, ← hm, selected_points_have_certified_coordinates]
  unfold certifiedPoint
  exact (no_point_halves_certified_coordinate i (certifiedY i) _ P).symm

end BSD.RankFourDescent

#print axioms BSD.RankFourDescent.no_halving_coordinate
#print axioms BSD.RankFourDescent.generators_independent
