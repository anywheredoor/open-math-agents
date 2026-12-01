import Mathlib

/-! The rational 2-torsion point of 32.a3 gives a nonzero class modulo 2.
This is the arithmetic input to the counterexample to the proposed
finite-Selmer-rank bound in the claimed global BSD proof. -/

namespace BSD.SelmerRankObstruction

open WeierstrassCurve

def curve : Affine ℚ := ⟨0, 0, 0, -1, 0⟩

instance : curve.IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve, Δ, b₂, b₄, b₆, b₈]

private theorem nonsingularOrigin : curve.Nonsingular 0 0 := by
  apply curve.equation_iff_nonsingular.mp
  norm_num [Affine.equation_iff, curve]

def origin : curve.Point := .some 0 0 nonsingularOrigin

theorem origin_ne_zero : origin ≠ 0 := Affine.Point.some_ne_zero nonsingularOrigin

theorem two_smul_origin : (2 : ℕ) • origin = 0 := by
  rw [two_nsmul, origin, Affine.Point.add_self_of_Y_eq]
  norm_num [curve, Affine.negY]

theorem no_rational_half (Q : curve.Point) : (2 : ℕ) • Q ≠ origin := by
  intro h
  cases Q with
  | zero =>
    change (2 : ℕ) • (0 : curve.Point) = origin at h
    rw [nsmul_zero] at h
    exact origin_ne_zero h.symm
  | some x y hQ =>
    have hy : y ≠ curve.negY x y := by
      intro heq
      apply origin_ne_zero
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq heq] at h
      exact h.symm
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at h
    have hx := (Affine.Point.some.inj h).1
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy] at hx
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy (by norm_num [curve, Affine.negY])
    have hden : y - curve.negY x y = 2 * y := by
      norm_num [curve, Affine.negY]
      ring
    rw [hden] at hx
    norm_num [curve] at hx
    have hx' : ((3 * x ^ 2 - 1) / (2 * y)) ^ 2 = 2 * x := by
      have hh : ((3 * x ^ 2 + -1) / (2 * y)) ^ 2 = x + x := by
        linarith only [hx]
      simpa only [sub_eq_add_neg, two_mul] using hh
    have heq := (curve.equation_iff x y).mp hQ.1
    norm_num [curve] at heq
    field_simp [hy0] at hx'
    have hquartic : (x ^ 2 + 1) ^ 2 = 0 := by
      linear_combination hx' + 8 * x * heq
    exact (ne_of_gt (by positivity : (0 : ℚ) < (x ^ 2 + 1) ^ 2)) hquartic

/-- Any injective Kummer map from this quotient has nontrivial target. -/
theorem nontrivial_of_kummer_injection {S : Type*} [AddCommGroup S]
    (kummer : (curve.Point ⧸ (nsmulAddMonoidHom 2 : curve.Point →+ curve.Point).range) →+ S)
    (hk : Function.Injective kummer) : Nontrivial S := by
  let doubling := (nsmulAddMonoidHom 2 : curve.Point →+ curve.Point)
  let P : curve.Point ⧸ doubling.range := QuotientAddGroup.mk origin
  have hP : P ≠ 0 := by
    intro hz
    obtain ⟨Q, hQ⟩ := (QuotientAddGroup.eq_zero_iff origin).mp hz
    exact no_rational_half Q hQ
  exact ⟨⟨kummer P, 0, fun hz => hP (hk (hz.trans kummer.map_zero.symm))⟩⟩

/-- Imposing a strict condition at a one-dimensional local Kummer space
can lower the rational Selmer rank by at most one. -/
theorem strict_localization_rank_lower_bound {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (loc : V →ₗ[K] W) (hlocal : Module.finrank K W ≤ 1) :
    Module.finrank K V ≤ Module.finrank K loc.ker + 1 := by
  have hrange := Submodule.finrank_le loc.range
  have hdim := loc.finrank_range_add_finrank_ker
  omega

/-- Rows are the reduction characters at 443, 677, 859, and 2237, in that order. -/
def localizationMatrix : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![1, 0, 5, 3; 1, 11, 8, 7; 1, 10, 12, 2; 1, 8, 2, 10]

private def localizationInverse : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![12, 4, 12, 12; 3, 12, 1, 10; 10, 0, 1, 2; 10, 3, 3, 10]

private theorem localizationInverse_mul : localizationInverse * localizationMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem localization_injective : Function.Injective (Matrix.mulVec localizationMatrix) := by
  intro x y h
  have h' := congrArg (Matrix.mulVec localizationInverse) h
  simpa only [Matrix.mulVec_mulVec, localizationInverse_mul, Matrix.one_mulVec] using h'

/-- Sah's central-element calculation for the central scalar minus one
and coefficients on which doubling is invertible. -/
theorem cocycle_is_principal_of_central_neg {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (f : G → M) (hf : ∀ g h, f (g * h) = f g + g • f h)
    (z : G) (hz : ∀ g, Commute z g) (hneg : ∀ x : M, z • x = -x)
    (h₂ : Function.Bijective fun x : M => (2 : ℕ) • x) :
    ∃ m : M, ∀ g : G, f g = g • m - m := by
  obtain ⟨m, hm⟩ := h₂.surjective (-f z)
  have hm' : m + m = -f z := (two_nsmul _).symm.trans hm
  refine ⟨m, fun g => h₂.injective ?_⟩
  have hcomm := (hf z g).symm.trans ((congrArg f (hz g).eq).trans (hf g z))
  rw [hneg] at hcomm
  have hvalue : (2 : ℕ) • f g = f z - g • f z := by
    calc
      (2 : ℕ) • f g = (f g + g • f z) + f g - g • f z := by rw [two_nsmul]; abel
      _ = (f z + -f g) + f g - g • f z := by rw [hcomm]
      _ = f z - g • f z := by abel
  rw [hvalue, two_nsmul, sub_add_sub_comm, ← smul_add, hm', smul_neg]
  abel

/-- A residue class in an odd centered interval has mean equal to its
centered representative. -/
theorem centered_residue_block_sum (p r : ℕ) (s : ℤ) :
    (∑ i ∈ Finset.range (2 * r + 1), ((p : ℤ) * ((i : ℤ) - r) + s)) =
      (2 * (r : ℤ) + 1) * s := by
  have hsumNat : (∑ i ∈ Finset.range (2 * r + 1), i) * 2 = (2 * r + 1) * (2 * r) := by
    simpa using Finset.sum_range_id_mul_two (2 * r + 1)
  have hsumInt : (∑ i ∈ Finset.range (2 * r + 1), (i : ℤ)) * 2 =
      (2 * (r : ℤ) + 1) * (2 * (r : ℤ)) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hsumNat
    push_cast at h
    exact h
  have hcenter : (∑ i ∈ Finset.range (2 * r + 1), ((i : ℤ) - r)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [hsumInt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcenter]
  simp [nsmul_eq_mul]

/-- Counting the affine solutions and the point at infinity gives `a₁₇ = 0`
for 37a1, so Pollack's signed decomposition applies at 17. -/
theorem curve37_points_at_17 :
    (Finset.univ.filter (fun xy : ZMod 17 × ZMod 17 =>
      xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1)).card + 1 = 18 := by
  decide

/-- If both unbounded branches in Pollack's decomposition vanish at the
trivial character, both signed constant coefficients vanish. -/
theorem signed_order_sum_at_least_two {K : Type*} [Field K] [CharZero K]
    (plus minus : PowerSeries K) {α cPlus cMinus : K}
    (hα : α ≠ 0) (hcPlus : cPlus ≠ 0) (hcMinus : cMinus ≠ 0)
    (hpos : cPlus * plus.constantCoeff + α * cMinus * minus.constantCoeff = 0)
    (hneg : cPlus * plus.constantCoeff - α * cMinus * minus.constantCoeff = 0) :
    (2 : ℕ∞) ≤ plus.order + minus.order := by
  have hplusProduct : cPlus * plus.constantCoeff = 0 := by
    linear_combination (hpos + hneg) / 2
  have hminusProduct : α * cMinus * minus.constantCoeff = 0 := by
    linear_combination (hpos - hneg) / 2
  have hplus := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    ((mul_eq_zero.mp hplusProduct).resolve_left hcPlus)
  have hminus := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    ((mul_eq_zero.mp hminusProduct).resolve_left (mul_ne_zero hα hcMinus))
  exact add_le_add hplus hminus

end BSD.SelmerRankObstruction

#print axioms BSD.SelmerRankObstruction.two_smul_origin
#print axioms BSD.SelmerRankObstruction.no_rational_half
#print axioms BSD.SelmerRankObstruction.nontrivial_of_kummer_injection
#print axioms BSD.SelmerRankObstruction.strict_localization_rank_lower_bound
#print axioms BSD.SelmerRankObstruction.localization_injective
#print axioms BSD.SelmerRankObstruction.cocycle_is_principal_of_central_neg
#print axioms BSD.SelmerRankObstruction.centered_residue_block_sum
#print axioms BSD.SelmerRankObstruction.curve37_points_at_17
#print axioms BSD.SelmerRankObstruction.signed_order_sum_at_least_two
