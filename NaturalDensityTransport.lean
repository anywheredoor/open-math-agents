import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

open scoped BigOperators

private theorem split_even_prefix {α : Type*} [AddCommMonoid α] (label : Nat → α) (N : Nat) :
    (∑ n ∈ Finset.range (2 * N), label n) =
      (∑ n ∈ Finset.range N, label (2 * n)) + ∑ n ∈ Finset.range N, label (2 * n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      simp only [Finset.sum_range_succ]
      ac_rfl

private theorem image_range_mod_three_two (N : Nat) :
    (Finset.range N).image (fun n => 3 * n + 2) =
      (Finset.range (3 * N)).filter (fun n => n % 3 = 2) := by
  ext n
  constructor
  · intro membership
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp membership
    have size := Finset.mem_range.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro membership
    obtain ⟨size, congruence⟩ := Finset.mem_filter.mp membership
    have bound := Finset.mem_range.mp size
    exact Finset.mem_image.mpr ⟨n / 3, Finset.mem_range.mpr (by omega), by omega⟩

/-- Exact finite count identity for the natural-density recurrence.
The even inputs give the whole shorter prefix, and the odd inputs give
exactly one residue class in the longer prefix. -/
theorem invariant_label_prefix_transport {α : Type*} [AddCommMonoid α] (label : Nat → α)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (N : Nat) :
    (∑ n ∈ Finset.range (2 * N), label n) =
      (∑ n ∈ Finset.range N, label n) +
        ∑ n ∈ (Finset.range (3 * N)).filter (fun n => n % 3 = 2), label n := by
  rw [split_even_prefix]
  simp only [halve, odd]
  rw [← image_range_mod_three_two, Finset.sum_image]
  intro a _ b _ same
  change 3 * a + 2 = 3 * b + 2 at same
  omega

/-- The inclusive form has the exact integer cutoffs of both branches. -/
theorem invariant_label_prefix_transport_inclusive {α : Type*} [AddCommMonoid α] (label : Nat → α)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (N : Nat) :
    (∑ n ∈ Finset.range (N + 1), label n) =
      (∑ n ∈ Finset.range (N / 2 + 1), label n) +
        ∑ n ∈ (Finset.range ((3 * N + 1) / 2 + 1)).filter (fun n => n % 3 = 2), label n := by
  let k := N / 2
  by_cases even : N % 2 = 0
  · have fit : N = 2 * k := by dsimp [k]; omega
    have residue_prefix : ((Finset.range (3 * k + 1)).filter fun n => n % 3 = 2) =
        ((Finset.range (3 * k)).filter fun n => n % 3 = 2) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [fit, show 2 * k / 2 = k by omega, show (3 * (2 * k) + 1) / 2 = 3 * k by omega,
      residue_prefix, Finset.sum_range_succ, Finset.sum_range_succ,
      invariant_label_prefix_transport label halve odd, halve]
    ac_rfl
  · have fit : N = 2 * k + 1 := by dsimp [k]; omega
    rw [fit, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show (2 * k + 1) / 2 = k by omega,
      show (3 * (2 * k + 1) + 1) / 2 + 1 = 3 * (k + 1) by omega]
    exact invariant_label_prefix_transport label halve odd (k + 1)

end CollatzResearch

#print axioms CollatzResearch.invariant_label_prefix_transport
#print axioms CollatzResearch.invariant_label_prefix_transport_inclusive
