import Mathlib

open Filter Topology
open scoped BigOperators

namespace BSD.CongruentPointMotiveOrder

theorem zeta_pole : MeromorphicAt riemannZeta 1 ∧
    meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  let residue : ℂ → ℂ := fun s => (s - 1) * riemannZeta s
  let regular := Function.update residue 1 1
  have regular_analytic : AnalyticAt ℂ regular 1 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
      have near : regular =ᶠ[𝓝 s] residue := by
        filter_upwards [isOpen_ne.mem_nhds hs] with z hz
        exact Function.update_of_ne hz _ _
      exact ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq near
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  have expansion : riemannZeta =ᶠ[𝓝[≠] 1]
      fun s => (s - 1) ^ (-1 : ℤ) • regular s := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    simp only [regular, Function.update_of_ne hs, residue, zpow_neg, zpow_one, smul_eq_mul]
    field_simp
  have meromorphic : MeromorphicAt riemannZeta 1 := by
    have h : MeromorphicAt (fun s : ℂ => (s - 1) ^ (-1 : ℤ) • regular s) 1 :=
      ((analyticAt_id.sub analyticAt_const).meromorphicAt.fun_zpow _).fun_smul
        regular_analytic.meromorphicAt
    exact h.congr expansion.symm
  exact ⟨meromorphic, (meromorphicOrderAt_eq_int_iff meromorphic).mpr
    ⟨regular, regular_analytic, by simp [regular], expansion⟩⟩

theorem product_order {L : ℂ → ℂ} (hL : MeromorphicAt L 1) :
    meromorphicOrderAt (fun s => L s * riemannZeta s ^ 4) 1 =
      meromorphicOrderAt L 1 + ((-4 : ℤ) : WithTop ℤ) := by
  change meromorphicOrderAt (L * riemannZeta ^ 4) 1 = _
  rw [meromorphicOrderAt_mul hL (zeta_pole.1.pow 4),
    meromorphicOrderAt_pow zeta_pole.1, zeta_pole.2]
  exact congrArg (fun n => meromorphicOrderAt L 1 + n)
    (by decide : (4 : WithTop ℤ) * (-1 : ℤ) = (-4 : ℤ))

theorem holomorphic_iff_order_four {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    (hOrder : meromorphicOrderAt L 1 = 2 ∨ meromorphicOrderAt L 1 = 4) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      (fun s => L s * riemannZeta s ^ 4) =ᶠ[𝓝[≠] 1] g) ↔
      meromorphicOrderAt L 1 = 4 := by
  rw [← (hL.fun_mul (zeta_pole.1.fun_pow 4)).meromorphicOrderAt_nonneg_iff,
    product_order hL]
  rcases hOrder with h | h <;> rw [h] <;> decide

/-- The primitive-character Fourier sum is the full sum minus the sum
over multiples of the prime. Both terms vanish away from the last digit. -/
theorem primitive_character_sum_zero {u : ℂ} {p n : ℕ}
    (hu : u ^ p ≠ 1) (hn : u ^ (p * n) = 1) :
    (∑ k ∈ Finset.range (p * n), u ^ k) -
      (∑ k ∈ Finset.range n, (u ^ p) ^ k) = 0 := by
  have hu' : u ≠ 1 := by
    intro heq
    apply hu
    simp [heq]
  have hfull : (∑ k ∈ Finset.range (p * n), u ^ k) * (u - 1) = 0 := by
    rw [geom_sum_mul, hn, sub_self]
  have hsmaller : (∑ k ∈ Finset.range n, (u ^ p) ^ k) * (u ^ p - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, hn, sub_self]
  rw [(mul_eq_zero.mp hfull).resolve_right (sub_ne_zero.mpr hu'),
    (mul_eq_zero.mp hsmaller).resolve_right (sub_ne_zero.mpr hu), sub_self]

/-- Under the inverse cyclotomic coordinate, four zeta poles cancel the
four elliptic augmentation powers. -/
theorem cancel_four_poles {F : Type*} [Field F] {t : F} (ht : t ≠ 0) (u v : F) :
    (t ^ 4 * u) * (-(1 + t) / t * v) ^ 4 = u * ((1 + t) * v) ^ 4 := by
  field_simp [ht]

/-- A second difference at geometric scales eliminates a residue whose dependence
on the logarithm of the scale is affine. -/
theorem three_scale_residue {R : Type*} [CommRing R] (main a b c : R) :
    (main + c ^ 2 * (a + 2 * b)) - 2 * c * (main + c * (a + b)) +
      c ^ 2 * (main + a) = (1 - c) ^ 2 * main := by
  ring

end BSD.CongruentPointMotiveOrder

#print axioms BSD.CongruentPointMotiveOrder.holomorphic_iff_order_four
#print axioms BSD.CongruentPointMotiveOrder.primitive_character_sum_zero
#print axioms BSD.CongruentPointMotiveOrder.cancel_four_poles
#print axioms BSD.CongruentPointMotiveOrder.three_scale_residue
