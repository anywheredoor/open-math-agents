import PrimitiveFailureCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace CollatzResearch

open scoped BigOperators

private def FalseDyadicAncestor (label : Nat → Bool) (n j : Nat) : Prop :=
  0 < j ∧ 0 < n / 2 ^ j ∧ label (n / 2 ^ j) = false

noncomputable def falseDyadicAncestorCovered (label : Nat → Bool) (n : Nat) : Bool := by
  classical
  exact decide (∃ j, FalseDyadicAncestor label n j)

theorem no_false_dyadic_ancestor_iff (label : Nat → Bool) (n : Nat) :
    (¬falseDyadicAncestorCovered label n = true) ↔
      ∀ j, 0 < j → 0 < n / 2 ^ j → label (n / 2 ^ j) = true := by
  classical
  rw [falseDyadicAncestorCovered, decide_eq_true_eq]
  constructor
  · intro no j depth positive
    cases color : label (n / 2 ^ j) with
    | true => rfl
    | false => exact False.elim (no ⟨j, depth, positive, color⟩)
  · intro all ⟨j, depth, positive, bad⟩
    rw [all j depth positive] at bad
    contradiction

private def NearestFalseDyadicAncestor (label : Nat → Bool) (n j : Nat) : Prop :=
  FalseDyadicAncestor label n j ∧ ∀ k < j, ¬FalseDyadicAncestor label n k

private noncomputable def nearestAncestorPrefix (label : Nat → Bool) (X j : Nat) : Finset Nat := by
  classical
  exact (primitiveFalsePrefix label X).filter (fun n => NearestFalseDyadicAncestor label n j)

theorem primitive_false_quarter_true (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {X n : Nat} (source : n ∈ primitiveFalsePrefix label X) : label (n / 4) = true := by
  obtain ⟨entry, odd, half⟩ := Finset.mem_filter.mp source
  have bad := (mem_falseStartPrefix.mp entry).2.2
  by_cases last : n % 4 = 3
  · have half_odd : (n / 2) % 2 = 1 := by omega
    rcases odd_run_label_split label halve odd_step half_odd with low | high
    · rw [show (n / 2 - 1) / 2 = n / 4 by omega, half] at low
      exact low.symm
    · rw [show 2 * (n / 2) + 1 = n by omega, half, bad] at high
      contradiction
  · have same := halve (n / 4)
    rw [show 2 * (n / 4) = n / 2 by omega, half] at same
    exact same.symm

theorem primitive_false_not_five_mod_eight (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {X n : Nat} (source : n ∈ primitiveFalsePrefix label X) : n % 8 ≠ 5 := by
  intro five
  obtain ⟨entry, _, half⟩ := Finset.mem_filter.mp source
  have bad := (mem_falseStartPrefix.mp entry).2.2
  let a := n / 8
  have child := odd_step (4 * a + 2)
  rw [show 2 * (4 * a + 2) + 1 = n by dsimp [a]; omega, bad,
    show 3 * (4 * a + 2) + 2 = 2 * (2 * (3 * a + 2)) by omega, halve, halve,
    ← odd_step a, ← halve (2 * a + 1), show 2 * (2 * a + 1) = n / 2 by dsimp [a]; omega, half] at child
  contradiction

private theorem nearest_depth_at_least_three (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {X n j : Nat} (source : n ∈ primitiveFalsePrefix label X)
    (bad : FalseDyadicAncestor label n j) : 3 ≤ j := by
  obtain ⟨pos, _, color⟩ := bad
  by_contra! small
  have cases : j = 1 ∨ j = 2 := by omega
  rcases cases with one | two
  · rw [one, show (2 : Nat) ^ 1 = 2 by decide, (Finset.mem_filter.mp source).2.2] at color
    contradiction
  · rw [two, show (2 : Nat) ^ 2 = 4 by decide, primitive_false_quarter_true label halve odd_step source] at color
    contradiction

/-- The descendant immediately below the nearest false quotient is
true, and a true descendant of a false quotient has to be odd. -/
private theorem nearest_ancestor_top_digit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) {n k : Nat} (pos : 0 < k)
    (near : NearestFalseDyadicAncestor label n (k + 1)) : 2 ^ k ≤ n % 2 ^ (k + 1) := by
  obtain ⟨⟨_, parent_pos, parent_bad⟩, closer⟩ := near
  have quotient : (n / 2 ^ k) / 2 = n / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have child_pos : 0 < n / 2 ^ k := by omega
  have child_good : label (n / 2 ^ k) = true := by
    cases color : label (n / 2 ^ k) with
    | true => rfl
    | false => exact False.elim (closer k (by omega) ⟨pos, child_pos, color⟩)
  have child_odd : (n / 2 ^ k) % 2 = 1 := by
    by_contra! even
    have same := halve ((n / 2 ^ k) / 2)
    rw [show 2 * ((n / 2 ^ k) / 2) = n / 2 ^ k by omega, quotient, child_good, parent_bad] at same
    contradiction
  have top := Nat.mod_mul_right_div_self n (2 ^ k) 2
  rw [← Nat.pow_succ, child_odd] at top
  by_contra! low
  rw [Nat.div_eq_of_lt low] at top
  contradiction

private theorem nearest_three_card (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (X : Nat) :
    (nearestAncestorPrefix label X 3).card ≤ (falseStartPrefix label (X / 8)).card := by
  classical
  have offset {n : Nat} (hn : n ∈ nearestAncestorPrefix label X 3) : n % 8 = 7 := by
    obtain ⟨source, near⟩ := Finset.mem_filter.mp hn
    have top : 4 ≤ n % 8 := nearest_ancestor_top_digit label halve (k := 2) (by decide) near
    have odd := (Finset.mem_filter.mp source).2.1
    have avoid := primitive_false_not_five_mod_eight label halve odd_step source
    omega
  apply Finset.card_le_card_of_injOn (fun n => n / 8)
  · intro n hn
    obtain ⟨source, near⟩ := Finset.mem_filter.mp hn
    have upper := (mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1).1
    exact mem_falseStartPrefix.mpr ⟨Nat.div_le_div_right upper, near.1.2.1, near.1.2.2⟩
  · intro n hn m hm same
    change n / 8 = m / 8 at same
    have left := Nat.mod_add_div n 8
    have right := Nat.mod_add_div m 8
    rw [offset hn, same] at left
    rw [offset hm] at right
    exact left.symm.trans right

private theorem nearest_deep_card (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (X k : Nat) :
    (nearestAncestorPrefix label X (k + 4)).card ≤
      3 * 2 ^ k * (falseStartPrefix label (X / 2 ^ (k + 4))).card := by
  classical
  let d := 2 ^ (k + 4)
  let span := 2 ^ k
  let digits : Finset Nat := {1, 3, 7}
  let targets := (falseStartPrefix label (X / d)) ×ˢ ((Finset.range span) ×ˢ digits)
  let code (n : Nat) := (n / d, n % d / 8 - span, n % 8)
  have scale : d = 16 * span := by dsimp [d, span]; rw [Nat.pow_add, Nat.mul_comm]
  have half : (2 : Nat) ^ (k + 3) = 8 * span := by dsimp [span]; rw [Nat.pow_add, Nat.mul_comm]
  have eight : 8 ∣ d := ⟨2 * span, by rw [scale]; omega⟩
  have top {n : Nat} (hn : n ∈ nearestAncestorPrefix label X (k + 4)) : 8 * span ≤ n % d := by
    rw [← half]
    exact nearest_ancestor_top_digit label halve (k := k + 3) (by omega) (Finset.mem_filter.mp hn).2
  have counted : (nearestAncestorPrefix label X (k + 4)).card ≤ targets.card := by
    apply Finset.card_le_card_of_injOn code
    · intro n hn
      obtain ⟨source, near⟩ := Finset.mem_filter.mp hn
      have upper := (mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1).1
      have odd := (Finset.mem_filter.mp source).2.1
      have avoid := primitive_false_not_five_mod_eight label halve odd_step source
      have small := Nat.mod_lt n (Nat.two_pow_pos (k + 4))
      change n % d < d at small
      have rank : n % d / 8 - span < span := by omega
      have digit : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 7 := by omega
      exact Finset.mem_product.mpr ⟨mem_falseStartPrefix.mpr
        ⟨Nat.div_le_div_right upper, near.1.2.1, near.1.2.2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr rank, by simpa [digits] using digit⟩⟩
    · intro n hn m hm same
      have first : n / d = m / d := congrArg Prod.fst same
      have rank : n % d / 8 - span = m % d / 8 - span := congrArg (fun p => p.2.1) same
      have last : n % 8 = m % 8 := congrArg (fun p => p.2.2) same
      have quotient : n % d / 8 = m % d / 8 := by have := top hn; have := top hm; omega
      have left := Nat.mod_add_div (n % d) 8
      have right := Nat.mod_add_div (m % d) 8
      rw [Nat.mod_mod_of_dvd _ eight, quotient, last] at left
      rw [Nat.mod_mod_of_dvd _ eight] at right
      have same_mod := left.symm.trans right
      have left := Nat.mod_add_div n d
      have right := Nat.mod_add_div m d
      rw [same_mod, first] at left
      exact left.symm.trans right
  have card : targets.card = (falseStartPrefix label (X / d)).card * (span * 3) := by
    simp [targets, digits]
  rw [card] at counted
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using counted

/-- At depth three the offset is seven. At deeper levels one high
bit and three permitted low digits bound each quotient's fibre. -/
theorem primitive_false_with_ancestor_card (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (X : Nat) :
    ((primitiveFalsePrefix label X).filter (fun n => falseDyadicAncestorCovered label n = true)).card ≤
      (falseStartPrefix label (X / 8)).card +
        ∑ k ∈ Finset.range (X + 1), 3 * 2 ^ k * (falseStartPrefix label (X / 2 ^ (k + 4))).card := by
  classical
  let shallow := nearestAncestorPrefix label X 3
  let depths := Finset.range (X + 1)
  let deeper := depths.biUnion (fun k => nearestAncestorPrefix label X (k + 4))
  have cover : ((primitiveFalsePrefix label X).filter (fun n => falseDyadicAncestorCovered label n = true)) ⊆
      shallow ∪ deeper := by
    intro n hn
    obtain ⟨source, hit⟩ := Finset.mem_filter.mp hn
    have exists_bad : ∃ j, FalseDyadicAncestor label n j := by
      simpa only [falseDyadicAncestorCovered, decide_eq_true_eq] using hit
    let j := Nat.find exists_bad
    have nearest : NearestFalseDyadicAncestor label n j :=
      ⟨Nat.find_spec exists_bad, fun _ => Nat.find_min exists_bad⟩
    have depth := nearest_depth_at_least_three label halve odd_step source nearest.1
    by_cases third : j = 3
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨source, third ▸ nearest⟩))
    · have upper := (mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1).1
      have below : 2 ^ j ≤ n := by
        by_contra! large
        have positive := nearest.1.2.1
        rw [Nat.div_eq_of_lt large] at positive
        contradiction
      have j_cap : j ≤ X := (Nat.le_of_lt Nat.lt_two_pow_self).trans (below.trans upper)
      have depth_form : j - 4 + 4 = j := by omega
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨j - 4, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨source, depth_form.symm ▸ nearest⟩⟩))
  have deeper_count : deeper.card ≤ ∑ k ∈ depths, 3 * 2 ^ k * (falseStartPrefix label (X / 2 ^ (k + 4))).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => nearest_deep_card label halve odd_step X k)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (nearest_three_card label halve odd_step X) deeper_count))

#print axioms primitive_false_with_ancestor_card

end CollatzResearch
