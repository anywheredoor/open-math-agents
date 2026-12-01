import Mathlib

namespace BSD.CMPointMeshTrace

/-- A trace-zero vector is orthogonal to a fixed vector for an invariant pairing. -/
theorem orthogonal_of_trace_zero {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] [MulAction G V]
    (pairing : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (point fixedPoint : V)
    (invariant : ∀ (g : G) x y, pairing (g • x) (g • y) = pairing x y)
    (fixed : ∀ g : G, g • fixedPoint = fixedPoint)
    (traceZero : ∑ g : G, g • point = 0) :
    pairing point fixedPoint = 0 := by
  have constant (g : G) : pairing (g • point) fixedPoint = pairing point fixedPoint := by
    simpa only [fixed g] using invariant g point fixedPoint
  have nonzeroCard : (Fintype.card G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have productZero : (Fintype.card G : ℝ) * pairing point fixedPoint = 0 := by
    calc
      (Fintype.card G : ℝ) * pairing point fixedPoint =
          ∑ g : G, pairing (g • point) fixedPoint := by
        simp [constant, nsmul_eq_mul]
      _ = pairing (∑ g : G, g • point) fixedPoint := by
        exact (map_sum (pairing.flip fixedPoint) _ _).symm
      _ = 0 := by simp [traceZero]
  exact (mul_eq_zero.mp productZero).resolve_left nonzeroCard

theorem height_second_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (pairing : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b c : V)
    (symmetric : ∀ x y, pairing x y = pairing y x)
    (ab : pairing a b = 0) (ac : pairing a c = 0) (bc : pairing b c = 0) :
    pairing (c - (2 : ℝ) • b + a) (c - (2 : ℝ) • b + a) =
      pairing c c + 4 * pairing b b + pairing a a := by
  have ba := (symmetric b a).trans ab
  have ca := (symmetric c a).trans ac
  have cb := (symmetric c b).trans bc
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, ab, ac, bc, ba, ca, cb]
  ring

/-- Subtracting the trace from a degree-sized multiple isolates a trace-zero vector. -/
theorem trace_of_multiplicity_sub_trace {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [DistribMulAction G V] (point : V) :
    ∑ g : G, g • (Fintype.card G • point - ∑ h : G, h • point) = 0 := by
  have traceFixed (g : G) : g • (∑ h : G, h • point) = ∑ h : G, h • point := by
    calc
      g • (∑ h : G, h • point) = ∑ h : G, g • (h • point) :=
        map_sum (DistribSMul.toAddMonoidHom V g) _ _
      _ = ∑ h : G, h • point := by
        have permute := Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => h • point)
        change (∑ h : G, (g * h) • point) = ∑ h : G, h • point at permute
        simpa only [mul_smul] using permute
  have commute (g : G) :
      g • (Fintype.card G • point) = Fintype.card G • (g • point) :=
    (DistribSMul.toAddMonoidHom V g).map_nsmul (Fintype.card G) point
  have scaleTrace : Fintype.card G • (∑ g : G, g • point) =
      ∑ g : G, Fintype.card G • (g • point) :=
    map_sum (DistribSMul.toAddMonoidHom V (Fintype.card G)) _ _
  simp only [smul_sub, commute, traceFixed, Finset.sum_sub_distrib,
    ← scaleTrace, Finset.sum_const, Finset.card_univ, sub_self]

private def step : ℕ :=
  2 * 57715 * 23 * 31 * 2 * 100000 * 99998 * 99999 * 100001 * 100002

theorem mesh_prime_checks :
    step % 47 ≠ 0 ∧ (100000 * step) % 47 ≠ 0 ∧
      100000 % 47 = 31 ∧ 23 % 8 = 7 ∧ 31 % 8 = 7 ∧ 47 % 4 = 3 := by
  decide

theorem reduction_order_checks :
    Nat.gcd ((23 + 1) ^ 2) ((31 + 1) ^ 2) = 64 ∧
      ¬ 23 ∣ ((31 + 1) ^ 2) ∧ ¬ 31 ∣ ((23 + 1) ^ 2) := by
  decide

end BSD.CMPointMeshTrace

#print axioms BSD.CMPointMeshTrace.orthogonal_of_trace_zero
#print axioms BSD.CMPointMeshTrace.height_second_difference
#print axioms BSD.CMPointMeshTrace.trace_of_multiplicity_sub_trace
#print axioms BSD.CMPointMeshTrace.mesh_prime_checks
#print axioms BSD.CMPointMeshTrace.reduction_order_checks
