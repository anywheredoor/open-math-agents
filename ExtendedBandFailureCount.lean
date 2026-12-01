import FiniteDirectedFailureCount

namespace CollatzResearch

open scoped Classical

private theorem false_start_member {label : Nat → Bool} {X n : Nat} :
    n ∈ falseStartPrefix label X ↔ n ≤ X ∧ 0 < n ∧ label n = false := by
  simp [falseStartPrefix, Nat.lt_succ_iff]

private theorem directed_failure_member {label : Nat → Bool} {X q : Nat} :
    q ∈ oddTriplingFailurePrefix label X ↔
      q ≤ X ∧ 0 < q ∧ q % 2 = 1 ∧ FailedTripling label q := by
  simp [oddTriplingFailurePrefix, Nat.lt_succ_iff]

/-- Below twice the first false start, the inverse and upper-source
alternatives share a single smaller-prefix count. Their odd parents
occupy disjoint classes modulo four. -/
theorem extended_false_band_le_filtered_parents_and_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (parent_eligible : Nat → Prop) [DecidablePred parent_eligible]
    (include_parent : ∀ n q, n₀ ≤ n → n ≤ X → label n = false →
      ((2 * n + 1 = 3 * q ∧ q % 4 = 1) ∨ (2 * n = 3 * q + 1 ∧ q % 4 = 3)) →
      label q = false → parent_eligible q)
    (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n₀ ≤ n → n ≤ X → label n = false →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible q) :
    (falseStartPrefix label X).card ≤
      ((falseStartPrefix label ((2 * X + 1) / 3)).filter (fun q => q % 2 = 1 ∧ parent_eligible q)).card +
      ((oddTriplingFailurePrefix label ((2 * X + 1) / 3)).filter eligible).card := by
  let P := (2 * X + 1) / 3
  let parents := (falseStartPrefix label P).filter (fun q => q % 2 = 1 ∧ parent_eligible q)
  let charges := (oddTriplingFailurePrefix label P).filter eligible
  let cofactor (n : Nat) :=
    if n % 3 = 0 then n / 3 else if n % 3 = 1 then (2 * n + 1) / 3 else (2 * n - 1) / 3
  have shape (n : Nat) (entry : n ∈ falseStartPrefix label X) :
      n₀ ≤ n ∧ n ≤ X ∧
        ((n = 3 * cofactor n ∧ label (cofactor n) = true) ∨
          (2 * n + 1 = 3 * cofactor n ∧ cofactor n % 4 = 1) ∨
          (2 * n = 3 * cofactor n + 1 ∧ cofactor n % 4 = 3 ∧ label (cofactor n) = false)) ∧
        cofactor n ∈ parents ∪ charges := by
    obtain ⟨upper, positive, bad⟩ := false_start_member.mp entry
    have lower : n₀ ≤ n := by
      by_contra! small
      rw [skip n positive small] at bad
      contradiction
    have odd : n % 2 = 1 := by
      by_contra! even
      have same := halve (n / 2)
      rw [show 2 * (n / 2) = n by omega, bad, skip (n / 2) (by omega) (by omega)] at same
      contradiction
    refine ⟨lower, upper, ?_, ?_⟩
    · by_cases zero : n % 3 = 0
      · simp only [cofactor, if_pos zero]
        exact Or.inl ⟨by omega, skip (n / 3) (by omega) (by omega)⟩
      by_cases one : n % 3 = 1
      · simp only [cofactor, if_neg zero, if_pos one]
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      simp only [cofactor, if_neg zero, if_neg one]
      refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      rw [show (2 * n - 1) / 3 = 2 * (n / 3) + 1 by omega, odd_step,
        show 3 * (n / 3) + 2 = n by omega]
      exact bad
    have parent_mem (q : Nat) (h : q ≤ P) (p : 0 < q) (q_odd : q % 2 = 1)
        (form : (2 * n + 1 = 3 * q ∧ q % 4 = 1) ∨ (2 * n = 3 * q + 1 ∧ q % 4 = 3))
        (q_bad : label q = false) : q ∈ parents ∪ charges :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨false_start_member.mpr ⟨h, p, q_bad⟩,
        q_odd, include_parent n q lower upper bad form q_bad⟩))
    have charge_mem (q : Nat) (h : q ≤ P) (p : 0 < q) (q_odd : q % 2 = 1)
        (form : n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1))
        (failure : FailedTripling label q) : q ∈ parents ∪ charges :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨directed_failure_member.mpr ⟨h, p, q_odd, failure⟩,
          include_failure n q lower upper bad form failure⟩))
    by_cases zero : n % 3 = 0
    · have form : n = 3 * (n / 3) := by omega
      have failure : FailedTripling label (n / 3) :=
        ⟨skip (n / 3) (by omega) (by omega), by rwa [← form]⟩
      simpa [cofactor, zero] using charge_mem (n / 3) (by dsimp [P]; omega)
        (by omega) (by omega) (Or.inl form) failure
    by_cases one : n % 3 = 1
    · have rise : label n = label (2 * n + 1) := by
        rcases odd_run_label_split label halve odd_step odd with small | good
        · rw [bad, skip ((n - 1) / 2) (by omega) (by omega)] at small
          contradiction
        · exact good
      let q := (2 * n + 1) / 3
      have form : 2 * n + 1 = 3 * q := by dsimp [q]; omega
      have mod : q % 4 = 1 := by omega
      have capped : q ≤ P := by dsimp [q, P]; omega
      have p : 0 < q := by dsimp [q]; omega
      have q_odd : q % 2 = 1 := by omega
      have lifted : label (3 * q) = false := by rw [← form, ← rise, bad]
      have at_q : q ∈ parents ∪ charges := by
        cases color : label q with
        | false => exact parent_mem q capped p q_odd (Or.inl ⟨form, mod⟩) color
        | true => exact charge_mem q capped p q_odd (Or.inr ⟨form, mod⟩) ⟨color, lifted⟩
      simpa [cofactor, zero, one, q] using at_q
    · let q := (2 * n - 1) / 3
      have form : q = 2 * (n / 3) + 1 := by dsimp [q]; omega
      have q_bad : label q = false := by
        rw [form, odd_step, show 3 * (n / 3) + 2 = n by omega, bad]
      simpa [cofactor, zero, one, q] using parent_mem q
        (by dsimp [q, P]; omega) (by omega) (by omega) (Or.inr ⟨by dsimp [q]; omega, by dsimp [q]; omega⟩) q_bad
  have counted : (falseStartPrefix label X).card ≤ (parents ∪ charges).card := by
    apply Finset.card_le_card_of_injOn cofactor
    · intro n hn
      exact (shape n hn).2.2.2
    · intro n hn m hm eq
      obtain ⟨n_lo, n_hi, n_form, _⟩ := shape n hn
      obtain ⟨m_lo, m_hi, m_form, _⟩ := shape m hm
      rw [eq] at n_form
      rcases n_form with ⟨direct, good⟩ | ⟨upper, upper_mod⟩ | ⟨inverse, inverse_mod, bad⟩ <;>
        rcases m_form with ⟨direct', good'⟩ | ⟨upper', upper_mod'⟩ | ⟨inverse', inverse_mod', bad'⟩ <;>
        first | omega | (rw [good] at bad'; contradiction) | (rw [good'] at bad; contradiction)
  exact counted.trans (Finset.card_union_le parents charges)

theorem extended_false_band_le_parents_and_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n₀ ≤ n → n ≤ X → label n = false →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible q) :
    (falseStartPrefix label X).card ≤
      ((falseStartPrefix label ((2 * X + 1) / 3)).filter (fun q => q % 2 = 1)).card +
      ((oddTriplingFailurePrefix label ((2 * X + 1) / 3)).filter eligible).card := by
  simpa using extended_false_band_le_filtered_parents_and_failures label halve odd_step
    least_pos band skip (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) eligible include_failure

#print axioms extended_false_band_le_filtered_parents_and_failures
#print axioms extended_false_band_le_parents_and_failures

/-- In the extended band, a charge arising through a smaller false
parent sits below the second cutoff. No third level is needed. -/
theorem extended_false_band_le_two_failure_cutoffs (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n₀ ≤ n → n ≤ X → label n = false →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible q) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix label X).card ≤
      ((oddTriplingFailurePrefix label P).filter eligible).card +
      (oddTriplingFailurePrefix label ((2 * P + 1) / 3)).card := by
  let P := (2 * X + 1) / 3
  have first := extended_false_band_le_parents_and_failures label halve odd_step
    least_pos band skip eligible include_failure
  have second : (falseStartPrefix label P).card ≤
      (oddTriplingFailurePrefix label ((2 * P + 1) / 3)).card :=
    first_false_band_le_directed_failures label halve odd_step least_pos (by dsimp [P]; omega) skip
  have filter := Finset.card_filter_le (falseStartPrefix label P) (fun q => q % 2 = 1)
  change (falseStartPrefix label X).card ≤
    ((oddTriplingFailurePrefix label P).filter eligible).card +
      (oddTriplingFailurePrefix label ((2 * P + 1) / 3)).card
  rw [Nat.add_comm]
  exact first.trans (Nat.add_le_add_right (filter.trans second) _)

/-- A source test valid throughout the full band also filters the
charges from smaller false parents. -/
theorem extended_false_band_le_two_filtered_cutoffs (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (eligible : Nat → Nat → Prop) [∀ Y, DecidablePred (eligible Y)]
    (include_failure : ∀ Y ≤ X, ∀ n q, n₀ ≤ n → n ≤ Y → label n = false →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible Y q) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix label X).card ≤
      ((oddTriplingFailurePrefix label P).filter (eligible X)).card +
      ((oddTriplingFailurePrefix label ((2 * P + 1) / 3)).filter (eligible P)).card := by
  let P := (2 * X + 1) / 3
  have first := extended_false_band_le_parents_and_failures label halve odd_step
    least_pos band skip (eligible X) (include_failure X le_rfl)
  have second := first_false_band_le_filtered_directed_failures label halve odd_step
    least_pos (X := P) (by dsimp [P]; omega) skip (eligible P) (by
      intro n q lower upper odd bad failure form
      apply include_failure P (by dsimp [P]; omega) n q lower upper bad _ failure
      rcases form with direct | lifted
      · exact Or.inl direct
      · exact Or.inr ⟨lifted, by omega⟩)
  have filter := Finset.card_filter_le (falseStartPrefix label P) (fun q => q % 2 = 1)
  change (falseStartPrefix label X).card ≤ _ + _
  rw [Nat.add_comm]
  exact first.trans (Nat.add_le_add_right (filter.trans second) _)

/-- A filter on the larger source of a false parent carries through to
the second cutoff as extra information about its charging source. -/
theorem extended_false_band_le_child_filtered_cutoffs (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (parent_eligible : Nat → Prop) [DecidablePred parent_eligible]
    (include_parent : ∀ n p, n₀ ≤ n → n ≤ X → label n = false →
      ((2 * n + 1 = 3 * p ∧ p % 4 = 1) ∨ (2 * n = 3 * p + 1 ∧ p % 4 = 3)) →
      label p = false → parent_eligible p)
    (eligible nested : Nat → Prop) [DecidablePred eligible] [DecidablePred nested]
    (include_failure : ∀ n q, n₀ ≤ n → n ≤ X → label n = false →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) → FailedTripling label q → eligible q)
    (include_nested : ∀ p q, n₀ ≤ p → p ≤ (2 * X + 1) / 3 → label p = false →
      (p = 3 * q ∨ (2 * p + 1 = 3 * q ∧ q % 4 = 1)) → FailedTripling label q →
      parent_eligible p → nested q) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix label X).card ≤
      ((oddTriplingFailurePrefix label P).filter eligible).card +
      ((oddTriplingFailurePrefix label ((2 * P + 1) / 3)).filter nested).card := by
  let P := (2 * X + 1) / 3
  have first := extended_false_band_le_filtered_parents_and_failures label halve odd_step
    least_pos band skip parent_eligible include_parent eligible include_failure
  have second := first_false_band_selected_le_filtered_directed_failures label halve odd_step
    least_pos (X := P) (by dsimp [P]; omega) skip (fun p => p % 2 = 1 ∧ parent_eligible p) nested (by
      intro p q lower upper odd bad chosen failure form
      apply include_nested p q lower upper bad _ failure chosen.2
      rcases form with direct | lifted
      · exact Or.inl direct
      · exact Or.inr ⟨lifted, by omega⟩)
  change (falseStartPrefix label X).card ≤ _ + _
  rw [Nat.add_comm]
  exact first.trans (Nat.add_le_add_right second _)

#print axioms extended_false_band_le_two_failure_cutoffs
#print axioms extended_false_band_le_two_filtered_cutoffs
#print axioms extended_false_band_le_child_filtered_cutoffs

end CollatzResearch
