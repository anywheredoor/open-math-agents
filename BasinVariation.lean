import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

/-- A boundary between two neighboring orbit labels. -/
def boundary (label : ℕ → Bool) (n : ℕ) : Prop :=
  label n ≠ label (n + 1)

instance boundaryDecidable (label : ℕ → Bool) (n : ℕ) : Decidable (boundary label n) := by
  unfold boundary
  infer_instance

private theorem constant_without_boundary (label : ℕ → Bool) (a k : ℕ)
    (quiet : ∀ d < k, ¬ boundary label (a + d)) : label (a + k) = label a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have left := ih (fun d hd => quiet d (by omega))
    have right := not_not.mp (quiet k (by omega))
    exact right.symm.trans left

private theorem label_of_ordinary_odd_step (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : ℕ} (odd : n % 2 = 1) : label (3 * n + 1) = label n := by
  calc
    label (3 * n + 1) = label (2 * (3 * (n / 2) + 2)) := congrArg label (by omega)
    _ = label (3 * (n / 2) + 2) := halve _
    _ = label (2 * (n / 2) + 1) := (shortcut_odd _).symm
    _ = label n := congrArg label (by omega)

/-- Tripling and adding a digit can change the basin label only at an
adjacent boundary at the source or within four positions of its triple. -/
theorem tripling_mismatch_has_boundary (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n r : ℕ} (digit : r ≤ 2) (mismatch : label (3 * n + r) ≠ label n) :
    boundary label n ∨ ∃ d : Fin 4, boundary label (3 * n + d.val) := by
  by_contra denied
  have neighbors : label n = label (n + 1) :=
    not_not.mp (fun different => denied (Or.inl different))
  have patch (k : ℕ) (hk : k ≤ 4) : label (3 * n + k) = label (3 * n) :=
    constant_without_boundary label _ _
      (fun d hd different => denied (Or.inr ⟨⟨d, by omega⟩, different⟩))
  by_cases odd : n % 2 = 1
  · have step := label_of_ordinary_odd_step label halve shortcut_odd odd
    exact mismatch ((patch r (by omega)).trans ((patch 1 (by decide)).symm.trans step))
  · have step := label_of_ordinary_odd_step label halve shortcut_odd (n := n + 1) (by omega)
    rw [show 3 * (n + 1) + 1 = 3 * n + 4 by omega] at step
    exact mismatch ((patch r (by omega)).trans
      ((patch 4 (by decide)).symm.trans (step.trans neighbors.symm)))

open scoped Classical in
/-- The total variation of adjacent labels controls the disagreement with
any of the three affine sources n ↦ 3n + r. -/
theorem tripling_mismatch_card_le (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (N r : ℕ) (digit : r ≤ 2) :
    ((Finset.range N).filter (fun n => label (3 * n + r) ≠ label n)).card ≤
      3 * ((Finset.range (3 * N + 4)).filter (boundary label)).card := by
  let sources := (Finset.range N).filter (fun n => label (3 * n + r) ≠ label n)
  let boundaries := (Finset.range (3 * N + 4)).filter (boundary label)
  let codeValid (n : ℕ) (p : Fin 3 × ↥boundaries) :=
    (p.1.val = 0 ∧ p.2.val = n) ∨
      (p.1.val = 1 ∧ 3 * n ≤ p.2.val ∧ p.2.val < 3 * n + 3) ∨
      (p.1.val = 2 ∧ p.2.val = 3 * n + 3)
  have hasCode (n : ↥sources) : ∃ p, codeValid n.val p := by
    obtain ⟨in_range, different⟩ := Finset.mem_filter.mp n.property
    have small : n.val < N := Finset.mem_range.mp in_range
    rcases tripling_mismatch_has_boundary label halve shortcut_odd digit different with
      at_source | ⟨d, at_triple⟩
    · let bd : ↥boundaries := ⟨n.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), at_source⟩⟩
      exact ⟨(0, bd), Or.inl ⟨rfl, rfl⟩⟩
    · let bd : ↥boundaries := ⟨3 * n.val + d.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), at_triple⟩⟩
      by_cases last : d.val = 3
      · exact ⟨(2, bd), Or.inr (Or.inr ⟨rfl, by dsimp [bd]; omega⟩)⟩
      · exact ⟨(1, bd), Or.inr (Or.inl ⟨rfl, by dsimp [bd]; omega,
          by dsimp [bd]; omega⟩)⟩
  let encode (n : ↥sources) : Fin 3 × ↥boundaries := Classical.choose (hasCode n)
  have valid (n : ↥sources) : codeValid n.val (encode n) :=
    Classical.choose_spec (hasCode n)
  have injective : Function.Injective encode := by
    intro n m eq
    have same_tag := congrArg (fun p : Fin 3 × ↥boundaries => p.1.val) eq
    have same_boundary := congrArg (fun p : Fin 3 × ↥boundaries => p.2.val) eq
    apply Subtype.ext
    rcases valid n with ⟨tag_n, at_n⟩ | ⟨tag_n, lo_n, hi_n⟩ | ⟨tag_n, at_n⟩ <;>
      rcases valid m with ⟨tag_m, at_m⟩ | ⟨tag_m, lo_m, hi_m⟩ | ⟨tag_m, at_m⟩ <;> omega
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective encode injective

open scoped Classical in
/-- A false label within W of a subsequent true label must spend one of
W possible offsets on a boundary. The remaining false labels are the
anchors of entirely false forward windows. -/
theorem covered_false_count_le (label : ℕ → Bool) (N W : ℕ) :
    ((Finset.range N).filter (fun n =>
      label n = false ∧ ∃ k < W, label (n + k) = true)).card ≤
      W * ((Finset.range (N + W)).filter (boundary label)).card := by
  let sources := (Finset.range N).filter (fun n =>
    label n = false ∧ ∃ k < W, label (n + k) = true)
  let boundaries := (Finset.range (N + W)).filter (boundary label)
  have hasCode (n : ↥sources) : ∃ p : Fin W × ↥boundaries, p.2.val = n.val + p.1.val := by
    obtain ⟨in_range, initially_false, k, small_k, later_true⟩ :=
      Finset.mem_filter.mp n.property
    have some_boundary : ∃ d < k, boundary label (n.val + d) := by
      by_contra denied
      have same := constant_without_boundary label n.val k
        (fun d hd different => denied ⟨d, hd, different⟩)
      rw [initially_false, later_true] at same
      contradiction
    obtain ⟨d, small_d, at_boundary⟩ := some_boundary
    have n_bound : n.val < N := Finset.mem_range.mp in_range
    let bd : ↥boundaries := ⟨n.val + d, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), at_boundary⟩⟩
    exact ⟨(⟨d, by omega⟩, bd), rfl⟩
  let encode (n : ↥sources) : Fin W × ↥boundaries := Classical.choose (hasCode n)
  have valid (n : ↥sources) : (encode n).2.val = n.val + (encode n).1.val :=
    Classical.choose_spec (hasCode n)
  have injective : Function.Injective encode := by
    intro n m eq
    have same_offset := congrArg (fun p : Fin W × ↥boundaries => p.1.val) eq
    have same_boundary := congrArg (fun p : Fin W × ↥boundaries => p.2.val) eq
    have at_n := valid n
    have at_m := valid m
    exact Subtype.ext (by omega)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective encode injective

/-- Both outer labels agree and the middle has the opposite label. -/
def mixedTriple (label : ℕ → Bool) (n : ℕ) : Prop :=
  label n = label (n + 1) ∧ label n ≠ label (3 * n + 2)

instance mixedTripleDecidable (label : ℕ → Bool) (n : ℕ) :
    Decidable (mixedTriple label n) := by
  unfold mixedTriple
  infer_instance

theorem boundary_three_one_iff_four_one (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (m : ℕ) : boundary label (3 * m + 1) ↔ boundary label (4 * m + 1) := by
  have left : label (3 * m + 1) = label (4 * m + 1) := by
    calc
      _ = label (2 * (3 * m + 1)) := (halve _).symm
      _ = label (3 * (2 * m) + 2) := congrArg label (by omega)
      _ = label (2 * (2 * m) + 1) := (shortcut_odd _).symm
      _ = _ := congrArg label (by omega)
  have right : label (3 * m + 1 + 1) = label (4 * m + 1 + 1) := by
    calc
      _ = label (3 * m + 2) := congrArg label (by omega)
      _ = label (2 * m + 1) := (shortcut_odd _).symm
      _ = label (2 * (2 * m + 1)) := (halve _).symm
      _ = _ := congrArg label (by omega)
  simp only [boundary, left, right]

/-- Every even mixed-triple index is divisible by four and determines a
boundary at 3(n/2)+1. Odd indices determine a boundary at 3n+1. -/
theorem mixed_triple_boundary (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : ℕ} (mixed : mixedTriple label n) :
    if n % 2 = 0 then n % 4 = 0 ∧ boundary label (3 * (n / 2) + 1)
      else boundary label (3 * n + 1) := by
  by_cases even : n % 2 = 0
  · rw [if_pos even]
    let m := n / 2
    have double : n = 2 * m := by dsimp [m]; omega
    have left : label (3 * (n / 2) + 1) = label (3 * n + 2) := by
      change label (3 * m + 1) = _
      rw [show 3 * n + 2 = 2 * (3 * m + 1) by omega, halve]
    have right : label (3 * (n / 2) + 1 + 1) = label n := by
      change label (3 * m + 1 + 1) = _
      rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega, ← shortcut_odd m, ← double, ← mixed.1]
    have some_boundary : boundary label (3 * (n / 2) + 1) := by
      rw [boundary, left, right]
      exact Ne.symm mixed.2
    refine ⟨?_, some_boundary⟩
    by_contra not_four
    have odd : m % 2 = 1 := by omega
    have equal : label (3 * n + 2) = label n := by
      rw [← left]
      change label (3 * m + 1) = label n
      rw [label_of_ordinary_odd_step label halve shortcut_odd odd, double, halve]
    exact mixed.2 equal.symm
  · rw [if_neg even]
    have odd : n % 2 = 1 := by omega
    rw [boundary, label_of_ordinary_odd_step label halve shortcut_odd odd,
      show 3 * n + 1 + 1 = 3 * n + 2 by omega]
    exact mixed.2

open scoped Classical in
/-- Refining a boundary leaves one boundary. Refining an equal-labeled pair
creates two boundaries exactly when the intermediate label differs. -/
theorem boundary_refines (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (n : ℕ) :
    (if boundary label (2 * n) then 1 else 0) +
      (if boundary label (2 * n + 1) then 1 else 0) =
      (if boundary label n then 1 else 0) + 2 * (if mixedTriple label n then 1 else 0 : ℕ) := by
  have next : label (2 * n + 1 + 1) = label (n + 1) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, halve]
  have binary (a b c : Bool) :
      (if a ≠ c then 1 else 0) + (if c ≠ b then 1 else 0) =
        (if a ≠ b then 1 else 0) + 2 * (if a = b ∧ a ≠ c then 1 else 0 : ℕ) := by
    cases a <;> cases b <;> cases c <;> decide
  simpa only [boundary, mixedTriple, next, halve, shortcut_odd] using
    binary (label n) (label (n + 1)) (label (3 * n + 2))

theorem no_boundary_eight_four (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (m : ℕ) : ¬ boundary label (8 * m + 4) := by
  have left : label (8 * m + 4) = label (2 * m + 1) := by
    rw [show 8 * m + 4 = 2 * (2 * (2 * m + 1)) by omega, halve, halve]
  have right : label (8 * m + 4 + 1) = label (2 * m + 1) := by
    calc
      _ = label (2 * (4 * m + 2) + 1) := congrArg label (by omega)
      _ = label (3 * (4 * m + 2) + 2) := shortcut_odd _
      _ = label (2 * (2 * (3 * m + 2))) := congrArg label (by omega)
      _ = label (3 * m + 2) := by rw [halve, halve]
      _ = _ := (shortcut_odd _).symm
  simp only [boundary, left, right, ne_eq, not_true_eq_false, not_false_eq_true]

theorem boundary_has_earlier_mixed_triple (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = label 2)
    {k : ℕ} (positive : 0 < k) (at_boundary : boundary label k) :
    ∃ m, 0 < m ∧ m ≤ k / 2 ∧ mixedTriple label m := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have parent_positive : 0 < k / 2 := by
      by_contra zero
      have first : k = 1 := by omega
      subst k
      exact at_boundary base
    let m := k / 2
    by_cases born : mixedTriple label m
    · exact ⟨m, parent_positive, le_rfl, born⟩
    have parent_boundary : boundary label m := by
      by_contra quiet
      have children := boundary_refines label halve shortcut_odd m
      by_cases left : k = 2 * m
      · have child : boundary label (2 * m) := left ▸ at_boundary
        simp only [if_pos child, if_neg quiet, if_neg born] at children
        omega
      · have right : k = 2 * m + 1 := by dsimp [m] at left ⊢; omega
        have child : boundary label (2 * m + 1) := right ▸ at_boundary
        simp only [if_pos child, if_neg quiet, if_neg born] at children
        omega
    have smaller : m < k := by dsimp [m]; omega
    obtain ⟨a, pa, ha, mixed⟩ := ih m smaller parent_positive parent_boundary
    exact ⟨a, pa, ha.trans (Nat.div_le_self _ _), mixed⟩

/-- A mixed triple at a positive even index forces an earlier positive
mixed triple. The first mixed triple, if any, has an odd index. -/
theorem even_mixed_has_earlier (label : ℕ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcut_odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = label 2) {n : ℕ} (positive : 0 < n) (even : n % 2 = 0)
    (mixed : mixedTriple label n) :
    ∃ m, 0 < m ∧ m < n ∧ mixedTriple label m := by
  have result := mixed_triple_boundary label halve shortcut_odd mixed
  rw [if_pos even] at result
  obtain ⟨four, bd⟩ := result
  obtain ⟨m, pm, upper, hm⟩ :=
    boundary_has_earlier_mixed_triple label halve shortcut_odd base (by omega) bd
  exact ⟨m, pm, by omega, hm⟩

end CollatzResearch

#print axioms CollatzResearch.tripling_mismatch_has_boundary
#print axioms CollatzResearch.tripling_mismatch_card_le
#print axioms CollatzResearch.covered_false_count_le
#print axioms CollatzResearch.boundary_three_one_iff_four_one
#print axioms CollatzResearch.mixed_triple_boundary
#print axioms CollatzResearch.boundary_refines
#print axioms CollatzResearch.no_boundary_eight_four
#print axioms CollatzResearch.even_mixed_has_earlier
