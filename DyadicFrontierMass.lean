import DyadicAncestorFailures
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzResearch

open scoped BigOperators

/-- The first false label on each binary path, read from the leading digit. -/
noncomputable def falseDyadicFrontierPrefix (label : Nat → Bool) (X : Nat) : Finset Nat :=
  (falseStartPrefix label X).filter (fun n => ¬falseDyadicAncestorCovered label n = true)

private def dyadicExtension (height n : Nat) : Finset Nat :=
  Finset.Ico (n * 2 ^ (height - n.log2)) ((n + 1) * 2 ^ (height - n.log2))

private theorem ordered_frontier_extensions_disjoint {label : Nat → Bool} {X height m n z : Nat}
    (room : X ≤ height) (hm : m ∈ falseDyadicFrontierPrefix label X)
    (hn : n ∈ falseDyadicFrontierPrefix label X) (depth : m.log2 ≤ n.log2)
    (zm : z ∈ dyadicExtension height m) (zn : z ∈ dyadicExtension height n) : m = n := by
  obtain ⟨m_member, _⟩ := Finset.mem_filter.mp hm
  obtain ⟨n_member, no⟩ := Finset.mem_filter.mp hn
  obtain ⟨_, m_pos, m_bad⟩ := mem_falseStartPrefix.mp m_member
  have n_cap := (Nat.log2_le_self n).trans ((mem_falseStartPrefix.mp n_member).1.trans room)
  let j := n.log2 - m.log2
  let unit := 2 ^ (height - n.log2)
  have stretch : 2 ^ (height - m.log2) = 2 ^ j * unit := by
    dsimp [j, unit]
    rw [← Nat.pow_add, show n.log2 - m.log2 + (height - n.log2) = height - m.log2 by omega]
  change z ∈ Finset.Ico (m * 2 ^ (height - m.log2)) ((m + 1) * 2 ^ (height - m.log2)) at zm
  change z ∈ Finset.Ico (n * unit) ((n + 1) * unit) at zn
  have between_m := Finset.mem_Ico.mp zm
  have between_n := Finset.mem_Ico.mp zn
  have lower_mul : (m * 2 ^ j) * unit < (n + 1) * unit := by
    rw [Nat.mul_assoc, ← stretch]
    exact between_m.1.trans_lt between_n.2
  have upper_mul : n * unit < ((m + 1) * 2 ^ j) * unit := by
    rw [Nat.mul_assoc, ← stretch]
    exact between_n.1.trans_lt between_m.2
  have lower : m * 2 ^ j ≤ n := by have := Nat.lt_of_mul_lt_mul_right lower_mul; omega
  have upper : n < (m + 1) * 2 ^ j := Nat.lt_of_mul_lt_mul_right upper_mul
  have quotient : n / 2 ^ j = m := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr upper))
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr lower)
  by_cases zero : j = 0
  · simpa [zero] using quotient.symm
  · have positive : 0 < j := by omega
    have true_parent := (no_false_dyadic_ancestor_iff label n).mp no j positive (by rwa [quotient])
    rw [quotient, m_bad] at true_parent
    contradiction

private theorem frontier_extension_mem_level {X height n z : Nat} (room : X ≤ height)
    (pos : 0 < n) (capped : n ≤ X) (hz : z ∈ dyadicExtension height n) :
    z ∈ Finset.Ico (2 ^ height) (2 ^ (height + 1)) := by
  let unit := 2 ^ (height - n.log2)
  have depth : n.log2 ≤ height := (Nat.log2_le_self n).trans (capped.trans room)
  have start : 2 ^ n.log2 * unit = 2 ^ height := by
    dsimp [unit]
    rw [← Nat.pow_add, show n.log2 + (height - n.log2) = height by omega]
  have stop : 2 ^ (n.log2 + 1) * unit = 2 ^ (height + 1) := by
    dsimp [unit]
    rw [← Nat.pow_add, show n.log2 + 1 + (height - n.log2) = height + 1 by omega]
  change z ∈ Finset.Ico (n * unit) ((n + 1) * unit) at hz
  obtain ⟨lower, upper⟩ := Finset.mem_Ico.mp hz
  have left := Nat.mul_le_mul_right unit (Nat.log2_self_le (by omega : n ≠ 0))
  have right := Nat.mul_le_mul_right unit (Nat.succ_le_of_lt (Nat.lt_log2_self (n := n)))
  rw [start] at left
  rw [stop] at right
  exact Finset.mem_Ico.mpr ⟨left.trans lower, upper.trans_le right⟩

private theorem dyadic_frontier_occupancy_le (label : Nat → Bool) {X height : Nat} (room : X ≤ height) :
    (∑ n ∈ falseDyadicFrontierPrefix label X, 2 ^ (height - n.log2)) ≤ 2 ^ height := by
  classical
  let starts := falseDyadicFrontierPrefix label X
  have disjoint : (starts : Set Nat).PairwiseDisjoint (dyadicExtension height) := by
    intro m hm n hn different
    exact Finset.disjoint_left.mpr (fun z zm zn => different (by
      rcases Nat.le_total m.log2 n.log2 with depth | depth
      · exact ordered_frontier_extensions_disjoint room hm hn depth zm zn
      · exact (ordered_frontier_extensions_disjoint room hn hm depth zn zm).symm))
  have subset : starts.biUnion (dyadicExtension height) ⊆ Finset.Ico (2 ^ height) (2 ^ (height + 1)) := by
    intro z hz
    obtain ⟨n, member, extension⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨upper, pos, _⟩ := mem_falseStartPrefix.mp (Finset.mem_filter.mp member).1
    exact frontier_extension_mem_level room pos upper extension
  have counted := Finset.card_le_card subset
  rw [Finset.card_biUnion disjoint, Nat.card_Ico, Nat.pow_succ] at counted
  simp only [show ∀ n, (dyadicExtension height n).card = 2 ^ (height - n.log2) by
    intro n
    simp only [dyadicExtension, Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]] at counted
  exact counted.trans (by omega)

/-- Binary prefix-free geometry gives a uniform reciprocal bound on
the starts whose every positive proper dyadic quotient is true. -/
theorem false_dyadic_frontier_harmonic_mass_le_one (label : Nat → Bool) (X : Nat) :
    (∑ n ∈ falseDyadicFrontierPrefix label X, (1 : ℚ) / n) ≤ 1 := by
  let starts := falseDyadicFrontierPrefix label X
  let width (n : Nat) := 2 ^ (X - n.log2)
  have occupancy : (∑ n ∈ starts, width n) ≤ 2 ^ X := dyadic_frontier_occupancy_le label (X := X) le_rfl
  have ratio (n : Nat) (member : n ∈ starts) : (1 : ℚ) / n ≤ (width n : ℚ) / (2 : ℚ) ^ X := by
    obtain ⟨bound, pos, _⟩ := mem_falseStartPrefix.mp (Finset.mem_filter.mp member).1
    have depth := (Nat.log2_le_self n).trans bound
    have low := Nat.mul_le_mul_right (width n) (Nat.log2_self_le (by omega : n ≠ 0))
    have product : 2 ^ n.log2 * width n = 2 ^ X := by
      dsimp [width]
      rw [← Nat.pow_add, show n.log2 + (X - n.log2) = X by omega]
    rw [product] at low
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast low
  calc
    _ ≤ ∑ n ∈ starts, (width n : ℚ) / (2 : ℚ) ^ X := Finset.sum_le_sum ratio
    _ = (↑(∑ n ∈ starts, width n) : ℚ) / (2 : ℚ) ^ X := by
      simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast occupancy

/-- Cofactors charged to a binary frontier source inherit a uniform
reciprocal bound. Each source determines its cofactor uniquely. -/
theorem all_ancestor_tripling_failure_harmonic_mass_le_three (label : Nat → Bool) (X : Nat) :
    (∑ q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) X, (1 : ℚ) / q) ≤ 3 := by
  classical
  let frontier := falseDyadicFrontierPrefix label X
  let filtered := (primitiveFalsePrefix label X).filter (fun n => ¬falseDyadicAncestorCovered label n = true)
  let charges := uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) X
  let source (q : Nat) := if 3 * q ∈ filtered then 3 * q else (3 * q - 1) / 2
  have included : filtered ⊆ frontier := by
    intro n member
    obtain ⟨primitive, miss⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp primitive).1, miss⟩
  have locate {q : Nat} (member : q ∈ charges) :
      source q ∈ frontier ∧ (source q = 3 * q ∨ 2 * source q + 1 = 3 * q) ∧ 0 < q := by
    obtain ⟨genuine, eligibility⟩ := Finset.mem_filter.mp member
    have positive := (mem_oddTriplingFailurePrefix.mp genuine).2.1
    by_cases direct : 3 * q ∈ filtered
    · exact ⟨by simpa only [source, if_pos direct] using included direct,
        Or.inl (by simp [source, direct]), positive⟩
    · rcases eligibility with ⟨primitive, miss⟩ | ⟨mod, primitive, miss⟩
      · exact False.elim (direct (Finset.mem_filter.mpr ⟨primitive, miss⟩))
      · have lift : source q = (3 * q - 1) / 2 := if_neg direct
        rw [lift]
        exact ⟨included (Finset.mem_filter.mpr ⟨primitive, miss⟩), Or.inr (by omega), positive⟩
  have injective : Set.InjOn source charges := by
    intro q hq r hr same
    have first := (locate hq).2.1
    have second := (locate hr).2.1
    rw [same] at first
    rcases first with direct | lift <;> rcases second with direct' | lift' <;> omega
  have point {q : Nat} (member : q ∈ charges) : (1 : ℚ) / q ≤ (3 : ℚ) / source q := by
    obtain ⟨belongs, form, pos⟩ := locate member
    have source_pos := (mem_falseStartPrefix.mp (Finset.mem_filter.mp belongs).1).2.1
    have size : source q ≤ 3 * q := by rcases form with direct | lift <;> omega
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by exact_mod_cast source_pos)).mpr
    rw [one_mul]
    exact_mod_cast size
  have image_sub : charges.image source ⊆ frontier := by
    intro n hn
    obtain ⟨q, member, rfl⟩ := Finset.mem_image.mp hn
    exact (locate member).1
  calc
    _ ≤ ∑ q ∈ charges, (3 : ℚ) / source q := Finset.sum_le_sum fun _ => point
    _ = ∑ n ∈ charges.image source, (3 : ℚ) / n := by rw [Finset.sum_image injective]
    _ ≤ ∑ n ∈ frontier, (3 : ℚ) / n := Finset.sum_le_sum_of_subset_of_nonneg image_sub (by
      intro n _ _
      positivity)
    _ = 3 * ∑ n ∈ frontier, (1 : ℚ) / n := by simp only [Finset.mul_sum, mul_one_div]
    _ ≤ 3 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (false_dyadic_frontier_harmonic_mass_le_one label X) (show (0 : ℚ) ≤ 3 by decide)

theorem ancestor_tripling_failure_has_true_deep_ancestors {label : Nat → Bool} {X q : Nat}
    (entry : q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) X) :
    ∀ j, 2 ≤ j → 0 < (3 * q) / 2 ^ j → label ((3 * q) / 2 ^ j) = true := by
  intro j deep positive
  obtain ⟨genuine, eligible⟩ := Finset.mem_filter.mp entry
  rcases eligible with ⟨_, miss⟩ | ⟨_, _, miss⟩
  · exact (no_false_dyadic_ancestor_iff label _).mp miss j (by omega) positive
  · have odd := (mem_oddTriplingFailurePrefix.mp genuine).2.2.1
    have rewrite : ((3 * q - 1) / 2) / 2 ^ (j - 1) = (3 * q) / 2 ^ j := by
      rw [show (3 * q - 1) / 2 = (3 * q) / 2 by omega, Nat.div_div_eq_div_mul, Nat.mul_comm 2,
        ← Nat.pow_succ, show (j - 1).succ = j by omega]
    have good := (no_false_dyadic_ancestor_iff label _).mp miss (j - 1) (by omega)
    exact rewrite ▸ good (by rwa [rewrite])

/-- Once the triple fits in the cutoff, its ancestors from depth two
onward determine eligibility. If its half is false, that half is the
charging source instead of the triple. -/
theorem ancestor_tripling_failure_iff_deep_triple_ancestors_true (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (base : label 1 = true) {X q : Nat}
    (bound : 3 * q ≤ X) (pos : 0 < q) (odd : q % 2 = 1) (failure : FailedTripling label q) :
    q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) X ↔
      ∀ j, 2 ≤ j → 0 < (3 * q) / 2 ^ j → label ((3 * q) / 2 ^ j) = true := by
  let half := (3 * q - 1) / 2
  have half_eq : half = (3 * q) / 2 := by dsimp [half]; omega
  have nesting (k : Nat) : half / 2 ^ k = (3 * q) / 2 ^ (k + 1) := by
    rw [half_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
  constructor
  · exact ancestor_tripling_failure_has_true_deep_ancestors
  · intro deep
    have genuine : q ∈ oddTriplingFailurePrefix label ((2 * X + 1) / 3) :=
      mem_oddTriplingFailurePrefix.mpr ⟨by omega, pos, odd, failure⟩
    apply Finset.mem_filter.mpr ⟨genuine, ?_⟩
    have half_pos : 0 < half := by omega
    cases color : label half with
    | true =>
      have primitive : 3 * q ∈ primitiveFalsePrefix label X := Finset.mem_filter.mpr
        ⟨mem_falseStartPrefix.mpr ⟨bound, by omega, failure.2⟩, by omega, half_eq ▸ color⟩
      refine Or.inl ⟨primitive, (no_false_dyadic_ancestor_iff label _).mpr ?_⟩
      intro j level positive
      by_cases one : j = 1
      · simpa [one, ← half_eq] using color
      · exact deep j (by omega) positive
    | false =>
      have larger : 1 < half := by
        by_contra! small
        rw [show half = 1 by omega, base] at color
        contradiction
      have quarter_eq : half / 2 = (3 * q) / 4 := by exact nesting 1
      have quarter : label (half / 2) = true := by
        rw [quarter_eq]
        have positive : 0 < half / 2 := by omega
        rw [quarter_eq] at positive
        exact deep 2 le_rfl positive
      have half_odd : half % 2 = 1 := by
        by_contra! even
        have eq := halve (half / 2)
        rw [show 2 * (half / 2) = half by omega, color, quarter] at eq
        contradiction
      have primitive : half ∈ primitiveFalsePrefix label X := Finset.mem_filter.mpr
        ⟨mem_falseStartPrefix.mpr ⟨by omega, half_pos, color⟩, half_odd, quarter⟩
      refine Or.inr ⟨by omega, primitive, (no_false_dyadic_ancestor_iff label _).mpr ?_⟩
      intro j level positive
      rw [nesting j]
      exact deep (j + 1) (by omega) (by rwa [← nesting j])

/-- A cofactor cutoff alone suffices when the two source forms are
replaced by the true deep ancestors of the triple. -/
theorem deep_triple_ancestor_failure_harmonic_bound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (base : label 1 = true) (Q : Nat) :
    letI := Classical.propDecidable
    (∑ q ∈ (oddTriplingFailurePrefix label Q).filter
      (fun q => ∀ j, 2 ≤ j → 0 < (3 * q) / 2 ^ j → label ((3 * q) / 2 ^ j) = true), (1 : ℚ) / q) ≤ 3 := by
  classical
  apply le_trans _ (all_ancestor_tripling_failure_harmonic_mass_le_three label (3 * Q))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q entry
    obtain ⟨genuine, deep⟩ := Finset.mem_filter.mp entry
    obtain ⟨upper, positive, odd, failure⟩ := mem_oddTriplingFailurePrefix.mp genuine
    exact (ancestor_tripling_failure_iff_deep_triple_ancestors_true label halve base
      (Nat.mul_le_mul_left 3 upper) positive odd failure).mpr deep
  · intro _ _ _
    positivity

#print axioms false_dyadic_frontier_harmonic_mass_le_one
#print axioms all_ancestor_tripling_failure_harmonic_mass_le_three
#print axioms ancestor_tripling_failure_iff_deep_triple_ancestors_true
#print axioms deep_triple_ancestor_failure_harmonic_bound

end CollatzResearch
