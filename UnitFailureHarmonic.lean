import UnitTripling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CollatzResearch

open scoped BigOperators

private def reciprocalWeight (n : Nat) : ℚ := 1 / ((n : ℚ) + 1)

noncomputable def oddFailureHarmonicPrefix (label : Nat → Bool) (N : Nat) : ℚ := by
  classical
  exact ∑ q ∈ (Finset.range N).filter
    (fun q => 0 < q ∧ q % 2 = 1 ∧ FailedTripling label q), reciprocalWeight q

noncomputable def unitFailureHarmonicPrefix (label : Nat → Bool) (N : Nat) : ℚ := by
  classical
  exact ∑ u ∈ (Finset.range N).filter
    (fun u => 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ FailedTripling label u), reciprocalWeight u

/-- The finite comparison catalogue bounds the harmonic mass of all odd
failures by the mass of failures on odd cofactors prime to three. -/
theorem odd_failure_harmonic_prefix_le : ∃ C : ℕ, ∀ (label : Nat → Bool),
    (∀ n, label (2 * n) = label n) → (∀ n, label (2 * n + 1) = label (3 * n + 2)) →
    ∀ N, oddFailureHarmonicPrefix label N ≤ (C : ℚ) * unitFailureHarmonicPrefix label (65 * N) := by
  classical
  obtain ⟨templates, transfer⟩ := finite_affine_unit_failure_transfers
  let tags := templates.toFinset
  refine ⟨65 * tags.card, ?_⟩
  intro label halve odd N
  let starts := (Finset.range N).filter (fun q => 0 < q ∧ q % 2 = 1 ∧ FailedTripling label q)
  let exits := (Finset.range (65 * N)).filter
    (fun u => 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ FailedTripling label u)
  let grid := tags ×ˢ exits
  let valid (q : Nat) (p : (AffineBranch × AffineBranch) × Nat) := p ∈ grid ∧
    p.2 ≤ 65 * q ∧ 0 < p.1.2.1 ∧
      ∃ t, q = affineValue p.1.1 t ∧ p.2 = affineValue p.1.2 t
  have assign : ∀ q ∈ starts, ∃ p, valid q p := by
    intro q hq
    obtain ⟨qn, qp, qo, qf⟩ := Finset.mem_filter.mp hq
    obtain ⟨u, up, uo, unit, small, uf, pair, member, slope, t, qfit, ufit⟩ :=
      transfer label halve odd q qp qo qf
    have cutoff : u < 65 * N := by
      have := Finset.mem_range.mp qn
      omega
    exact ⟨(pair, u), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr member,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr cutoff, up, uo, unit, uf⟩⟩,
      small, slope, t, qfit, ufit⟩
  let code (q : Nat) : (AffineBranch × AffineBranch) × Nat :=
    if hq : q ∈ starts then Classical.choose (assign q hq) else (((0, 0), (0, 0)), 0)
  have good (q : Nat) (hq : q ∈ starts) : valid q (code q) := by
    simpa only [code, dif_pos hq] using Classical.choose_spec (assign q hq)
  have inj : Set.InjOn code starts := by
    intro q hq r hr same
    obtain ⟨_, _, slope, t, qfit, ufit⟩ := good q hq
    obtain ⟨_, _, _, v, rfit, wfit⟩ := good r hr
    rw [← same] at rfit wfit
    have clocks : t = v := by
      have expanded : (code q).1.2.1 * t + (code q).1.2.2 =
          (code q).1.2.1 * v + (code q).1.2.2 := ufit.symm.trans wfit
      exact Nat.eq_of_mul_eq_mul_left slope (Nat.add_right_cancel expanded)
    rw [qfit, rfit, clocks]
  have subset : starts.image code ⊆ grid := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (good q hq).1
  have weight (q : Nat) (hq : q ∈ starts) : reciprocalWeight q ≤ 65 * reciprocalWeight (code q).2 := by
    have size : ((code q).2 : ℚ) ≤ 65 * q := by exact_mod_cast (good q hq).2.1
    unfold reciprocalWeight
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  calc
    oddFailureHarmonicPrefix label N = ∑ q ∈ starts, reciprocalWeight q := rfl
    _ ≤ ∑ q ∈ starts, 65 * reciprocalWeight (code q).2 := Finset.sum_le_sum weight
    _ = ∑ p ∈ starts.image code, 65 * reciprocalWeight p.2 := by
      rw [Finset.sum_image inj]
    _ ≤ ∑ p ∈ grid, 65 * reciprocalWeight p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by unfold reciprocalWeight; positivity)
    _ = (tags.card : ℚ) * (65 * ∑ u ∈ exits, reciprocalWeight u) := by
      change (∑ p ∈ tags ×ˢ exits, 65 * reciprocalWeight p.2) = _
      rw [Finset.sum_product]
      change (∑ _ ∈ tags, ∑ u ∈ exits, 65 * reciprocalWeight u) = _
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = ((65 * tags.card : ℕ) : ℚ) * unitFailureHarmonicPrefix label (65 * N) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      change _ = 65 * (tags.card : ℚ) * (∑ u ∈ exits, reciprocalWeight u)
      ac_rfl

end CollatzResearch

#print axioms CollatzResearch.odd_failure_harmonic_prefix_le
