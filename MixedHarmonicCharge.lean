import MixedIndexTransfer
import SharperTripling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CollatzResearch

open scoped BigOperators

def mixedExitCofactor (n : Nat) : Nat :=
  if n % 3 = 0 then 4 * (n / 3) + 1 else mixedForwardCofactor n

private theorem mixed_zero_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat) (mixed : mixedTriple label (3 * k)) : triplingDisagreement label (4 * k + 1) := by
  have center : label (2 * (3 * k) + 1) ≠ label (3 * k) := by rw [odd]; exact Ne.symm mixed.2
  have fork := odd_run_label_split label halve odd (n := 2 * (3 * k) + 1) (by omega)
  rw [show (2 * (3 * k) + 1 - 1) / 2 = 3 * k by omega,
    show 2 * (2 * (3 * k) + 1) + 1 = 3 * (4 * k + 1) by omega] at fork
  have outer : label (4 * k + 1) = label (3 * k + 1) := by
    rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, odd,
      show 3 * (2 * k) + 2 = 2 * (3 * k + 1) by omega, halve]
  rw [triplingDisagreement, ← fork.resolve_left center, outer, ← mixed.1]
  exact Ne.symm center

private theorem mixed_children_differ (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (mixed : mixedTriple label n) :
    ¬ mixedTriple label (2 * n) ∧ ¬ mixedTriple label (2 * n + 1) := by
  constructor
  · intro child
    exact mixed.2 ((halve n).symm.trans (child.1.trans (odd n)))
  · intro child
    have outer : label (2 * n + 1 + 1) = label (n + 1) := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, halve]
    exact mixed.2 (mixed.1.trans (outer.symm.trans (child.1.symm.trans (odd n))))

theorem mixed_exit_cofactor_injective (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n m : Nat} (hn : mixedTriple label n) (hm : mixedTriple label m)
    (same : mixedExitCofactor n = mixedExitCofactor m) : n = m := by
  have forbidden {a b : Nat} (ha : mixedTriple label a) (hb : mixedTriple label b) :
      ¬ (b = 2 * a ∨ b = 2 * a + 1 ∨ b = 4 * a + 2) := by
    rintro (rfl | rfl | rfl)
    · exact (mixed_children_differ label halve odd ha).1 hb
    · exact (mixed_children_differ label halve odd ha).2 hb
    · have info := mixed_triple_boundary label halve odd hb
      simp only [show (4 * a + 2) % 2 = 0 by omega, if_true] at info
      omega
  have nm := forbidden hn hm
  have mn := forbidden hm hn
  unfold mixedExitCofactor mixedForwardCofactor at same
  split_ifs at same <;> omega

private theorem exit_cofactor_bounds {n : Nat} (positive : 0 < n) :
    0 < mixedExitCofactor n ∧ 2 * (mixedExitCofactor n + 1) ≤ 3 * (n + 1) := by
  unfold mixedExitCofactor mixedForwardCofactor
  split_ifs <;> omega

/-- Repeated contraction along the residue-two branch reaches a genuine
disagreement. The shifted index scales by exactly three halves per move. -/
theorem mixed_charge_root (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (positive : 0 < n) (mixed : mixedTriple label n) :
    ∃ j < n, ∃ r, 0 < r ∧ r ≤ n ∧ mixedTriple label r ∧
      triplingDisagreement label (mixedExitCofactor r) ∧
      2 ^ j * (n + 1) = 3 ^ j * (r + 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases conflict : triplingDisagreement label (mixedExitCofactor n)
    · exact ⟨0, positive, n, positive, le_rfl, mixed, conflict, by simp⟩
    let k := n / 3
    have two : n % 3 = 2 := by
      by_contra missing
      rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with zero | one
      · have fit : n = 3 * k := by dsimp [k]; omega
        have q : mixedExitCofactor n = 4 * k + 1 := by simp [mixedExitCofactor, zero, k]
        exact conflict (q.symm ▸ mixed_zero_exit label halve odd k (fit ▸ mixed))
      · have fit : n = 3 * k + 1 := by dsimp [k]; omega
        have q : mixedExitCofactor n = 2 * k + 1 := by simp [mixedExitCofactor, mixedForwardCofactor, one, k]
        exact conflict (q.symm ▸ mixed_one_has_tripling_disagreement label odd k (fit ▸ mixed))
    have fit : n = 3 * k + 2 := by dsimp [k]; omega
    have q : mixedExitCofactor n = k + 1 := by simp [mixedExitCofactor, mixedForwardCofactor, two, k]
    have agree : label (k + 1) = label (3 * (k + 1)) := by
      rw [q] at conflict
      exact not_not.mp conflict
    have next : mixedTriple label (2 * k + 1) := (mixed_two_iff_odd label halve odd k agree).mp (fit ▸ mixed)
    obtain ⟨j, jlt, r, rp, rle, rm, rd, he⟩ := ih (2 * k + 1) (by omega) (by omega) next
    refine ⟨j + 1, by omega, r, rp, by omega, rm, rd, ?_⟩
    have step : 2 * (n + 1) = 3 * (2 * k + 1 + 1) := by omega
    rw [pow_succ (2 : Nat), Nat.mul_assoc, step, ← Nat.mul_left_comm 3, he, pow_succ' (3 : Nat), Nat.mul_assoc]

private def reciprocalWeight (n : Nat) : ℚ := 1 / ((n : ℚ) + 1)

noncomputable def mixedHarmonicPrefix (label : Nat → Bool) (N : Nat) : ℚ := by
  classical
  exact ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ mixedTriple label n), reciprocalWeight n

noncomputable def disagreementHarmonicPrefix (label : Nat → Bool) (N : Nat) : ℚ := by
  classical
  exact ∑ n ∈ (Finset.range N).filter (triplingDisagreement label), reciprocalWeight n

private theorem weight_of_charge {n r j : Nat} (rp : 0 < r)
    (scale : 2 ^ j * (n + 1) = 3 ^ j * (r + 1)) :
    reciprocalWeight n ≤ ((2 : ℚ) / 3) ^ j * ((3 : ℚ) / 2 * reciprocalWeight (mixedExitCofactor r)) := by
  have ratio : (2 : ℚ) ^ j * ((n : ℚ) + 1) = 3 ^ j * ((r : ℚ) + 1) := by exact_mod_cast scale
  have same : reciprocalWeight n = ((2 : ℚ) / 3) ^ j * reciprocalWeight r := by
    unfold reciprocalWeight
    rw [div_pow]
    have hp : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hq : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have hthree : (0 : ℚ) < (3 : ℚ) ^ j := by positivity
    field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hthree]
    linarith
  have small := (exit_cofactor_bounds rp).2
  have smallQ : 2 * ((mixedExitCofactor r : ℚ) + 1) ≤ 3 * ((r : ℚ) + 1) := by exact_mod_cast small
  have raw : reciprocalWeight r ≤ (3 : ℚ) / 2 * reciprocalWeight (mixedExitCofactor r) := by
    unfold reciprocalWeight
    calc
      _ ≤ ((3 : ℚ) / 2) / ((mixedExitCofactor r : ℚ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
      _ = _ := by ring
  rw [same]
  exact mul_le_mul_of_nonneg_left raw (by positivity)

private theorem geometric_charge_budget (N : Nat) : ∑ j ∈ Finset.range N, ((2 : ℚ) / 3) ^ j ≤ 3 := by
  have geom (n : Nat) : ∑ j ∈ Finset.range n, ((2 : ℚ) / 3) ^ j = 3 * (1 - ((2 : ℚ) / 3) ^ n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [geom]
  have pos : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ N := by positivity
  linarith

private def chargeWeight (p : Nat × Nat) : ℚ := ((2 : ℚ) / 3) ^ p.1 * ((3 : ℚ) / 2 * reciprocalWeight p.2)

private theorem charge_grid_sum (N : Nat) (exits : Finset Nat) :
    (∑ p ∈ (Finset.range N) ×ˢ exits, chargeWeight p) =
      (∑ j ∈ Finset.range N, ((2 : ℚ) / 3) ^ j) * ((3 : ℚ) / 2 * ∑ q ∈ exits, reciprocalWeight q) := by
  rw [Finset.sum_product, Finset.mul_sum exits reciprocalWeight ((3 : ℚ) / 2)]
  exact (Finset.sum_mul_sum (Finset.range N) exits (fun j => ((2 : ℚ) / 3) ^ j)
    (fun q => (3 : ℚ) / 2 * reciprocalWeight q)).symm

open scoped Classical in
private theorem encode_mixed_charges (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (N : Nat) :
    let starts := (Finset.range N).filter (fun n => 0 < n ∧ mixedTriple label n)
    let exits := (Finset.range (2 * N + 1)).filter (triplingDisagreement label)
    ∃ code : Nat → Nat × Nat, Set.InjOn code starts ∧
      starts.image code ⊆ (Finset.range N) ×ˢ exits ∧
      ∀ n ∈ starts, reciprocalWeight n ≤ chargeWeight (code n) := by
  classical
  dsimp only
  let starts := (Finset.range N).filter (fun n => 0 < n ∧ mixedTriple label n)
  let exits := (Finset.range (2 * N + 1)).filter (triplingDisagreement label)
  let grid := (Finset.range N) ×ˢ exits
  let valid (n : Nat) (p : Nat × Nat) := p ∈ grid ∧
    ∃ r, 0 < r ∧ mixedTriple label r ∧ p.2 = mixedExitCofactor r ∧
      2 ^ p.1 * (n + 1) = 3 ^ p.1 * (r + 1)
  have assign : ∀ n ∈ starts, ∃ p, valid n p := by
    intro n member
    obtain ⟨nl, np, nm⟩ := Finset.mem_filter.mp member
    obtain ⟨j, jl, r, rp, rl, rm, rd, scale⟩ := mixed_charge_root label halve odd np nm
    have ql : mixedExitCofactor r < 2 * N + 1 := by
      have first := (exit_cofactor_bounds rp).2
      have last := Finset.mem_range.mp nl
      omega
    exact ⟨(j, mixedExitCofactor r), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (jl.trans (Finset.mem_range.mp nl)), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ql, rd⟩⟩,
      r, rp, rm, rfl, scale⟩
  let code (n : Nat) : Nat × Nat := if h : n ∈ starts then Classical.choose (assign n h) else (0, 0)
  have good (n : Nat) (h : n ∈ starts) : valid n (code n) := by
    simpa only [code, dif_pos h] using Classical.choose_spec (assign n h)
  have inj : Set.InjOn code starts := by
    intro n hn m hm same
    obtain ⟨_, a, _, ma, qa, scaleA⟩ := good n hn
    obtain ⟨_, b, _, mb, qb, scaleB⟩ := good m hm
    rw [← same, qa] at qb
    have roots := mixed_exit_cofactor_injective label halve odd ma mb qb
    rw [← same, ← roots] at scaleB
    have nums := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (code n).1) (scaleA.trans scaleB.symm)
    omega
  have sub : starts.image code ⊆ grid := by
    intro p member
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp member
    exact (good n hn).1
  refine ⟨code, inj, sub, fun n hn => ?_⟩
  obtain ⟨_, r, rp, _, fit, scale⟩ := good n hn
  simpa only [chargeWeight, fit] using weight_of_charge rp scale

/-- The ordinary harmonic mass of positive mixed indices is controlled
by the ordinary harmonic mass of genuine tripling disagreements. -/
theorem mixed_harmonic_prefix_le (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (N : Nat) :
    mixedHarmonicPrefix label N ≤ (9 : ℚ) / 2 * disagreementHarmonicPrefix label (2 * N + 1) := by
  classical
  let starts := (Finset.range N).filter (fun n => 0 < n ∧ mixedTriple label n)
  let exits := (Finset.range (2 * N + 1)).filter (triplingDisagreement label)
  let grid := (Finset.range N) ×ˢ exits
  obtain ⟨code, inj, sub, pointwise⟩ := encode_mixed_charges label halve odd N
  calc
    mixedHarmonicPrefix label N = ∑ n ∈ starts, reciprocalWeight n := rfl
    _ ≤ ∑ n ∈ starts, chargeWeight (code n) := Finset.sum_le_sum pointwise
    _ = ∑ p ∈ starts.image code, chargeWeight p := (Finset.sum_image inj).symm
    _ ≤ ∑ p ∈ grid, chargeWeight p := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
      unfold chargeWeight reciprocalWeight
      positivity)
    _ = (∑ j ∈ Finset.range N, ((2 : ℚ) / 3) ^ j) * ((3 : ℚ) / 2 * disagreementHarmonicPrefix label (2 * N + 1)) :=
      charge_grid_sum N exits
    _ ≤ 3 * ((3 : ℚ) / 2 * disagreementHarmonicPrefix label (2 * N + 1)) :=
      mul_le_mul_of_nonneg_right (geometric_charge_budget N) (by
        apply mul_nonneg (by norm_num)
        unfold disagreementHarmonicPrefix
        exact Finset.sum_nonneg (fun _ _ => by unfold reciprocalWeight; positivity))
    _ = _ := by rw [← mul_assoc, show (3 : ℚ) * (3 / 2) = 9 / 2 by norm_num]

end CollatzResearch

#print axioms CollatzResearch.mixed_exit_cofactor_injective
#print axioms CollatzResearch.mixed_charge_root
#print axioms CollatzResearch.mixed_harmonic_prefix_le
