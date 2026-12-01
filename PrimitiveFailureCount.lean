import FiniteDirectedFailureCount

namespace CollatzResearch

/-- An odd false start whose aligned even neighbor is true. -/
def primitiveFalsePrefix (label : Nat → Bool) (X : Nat) : Finset Nat :=
  (falseStartPrefix label X).filter (fun n => n % 2 = 1 ∧ label (n / 2) = true)

/-- A false anchor of a primitive start can be charged injectively. A
false direct cofactor uses its double to separate it from the odd
parent cases. A direct and a lifted failure cannot coincide, because
the smaller source would be the larger source's true anchor. -/
theorem primitive_false_prefix_selected_le_parents_and_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (X : Nat) (selected eligible : Nat → Prop) [DecidablePred selected] [DecidablePred eligible]
    (include_failure : ∀ n q, n ∈ (primitiveFalsePrefix label X).filter selected →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible q) :
    let P := (2 * X + 1) / 3
    ((primitiveFalsePrefix label X).filter selected).card ≤ (falseStartPrefix label P).card +
      ((oddTriplingFailurePrefix label P).filter eligible).card := by
  let P := (2 * X + 1) / 3
  let parents := falseStartPrefix label P
  let failures := (oddTriplingFailurePrefix label P).filter eligible
  let destination (n : Nat) :=
    if n % 3 = 0 then
      if label (n / 3) = false then 2 * (n / 3) else n / 3
    else if n % 3 = 1 then (2 * n + 1) / 3 else (2 * n - 1) / 3
  have route (n : Nat) (entry : n ∈ (primitiveFalsePrefix label X).filter selected) :
      let p := destination n
      p ∈ parents ∪ failures ∧
        ((p % 2 = 0 ∧ n = 3 * (p / 2)) ∨ (p % 2 = 1 ∧ n = 3 * p ∧ label p = true) ∨
          (p % 4 = 1 ∧ 2 * n + 1 = 3 * p) ∨ (p % 4 = 3 ∧ 2 * n = 3 * p + 1 ∧ label p = false)) := by
    obtain ⟨member, n_odd, anchor⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp entry).1
    obtain ⟨bound, positive, bad⟩ := mem_falseStartPrefix.mp member
    have parent (p : Nat) (upper : p ≤ P) (pos : 0 < p) (false_p : label p = false) :
        p ∈ parents ∪ failures := Finset.mem_union.mpr
      (Or.inl (mem_falseStartPrefix.mpr ⟨upper, pos, false_p⟩))
    have charge (q : Nat) (upper : q ≤ P) (pos : 0 < q) (odd : q % 2 = 1)
        (form : n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1))
        (failure : FailedTripling label q) : q ∈ parents ∪ failures := Finset.mem_union.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨mem_oddTriplingFailurePrefix.mpr ⟨upper, pos, odd, failure⟩,
        include_failure n q entry form failure⟩))
    by_cases zero : n % 3 = 0
    · let q := n / 3
      have form : n = 3 * q := by dsimp [q]; omega
      have q_pos : 0 < q := by omega
      have q_odd : q % 2 = 1 := by omega
      cases color : label q with
      | false =>
        have entry := parent (2 * q) (by dsimp [P]; omega) (by omega) ((halve q).trans color)
        have fixed : destination n = 2 * q := by
          simp [destination, zero, q, show label (n / 3) = false from color]
        change destination n ∈ _ ∧ _
        rw [fixed]
        exact ⟨entry, Or.inl ⟨by omega, by omega⟩⟩
      | true =>
        have failure : FailedTripling label q := ⟨color, form ▸ bad⟩
        have entry := charge q (by dsimp [P]; omega) q_pos q_odd (Or.inl form) failure
        have fixed : destination n = q := by
          simp [destination, zero, q, show label (n / 3) = true from color]
        change destination n ∈ _ ∧ _
        rw [fixed]
        exact ⟨entry, Or.inr (Or.inl ⟨q_odd, form, color⟩)⟩
    by_cases one : n % 3 = 1
    · let q := (2 * n + 1) / 3
      have form : 2 * n + 1 = 3 * q := by dsimp [q]; omega
      have mod : q % 4 = 1 := by omega
      have rise : label n = label (2 * n + 1) := by
        rcases odd_run_label_split label halve odd_step n_odd with lower | upper
        · rw [show (n - 1) / 2 = n / 2 by omega, anchor, bad] at lower
          contradiction
        · exact upper
      have at_q : q ∈ parents ∪ failures := by
        have bounded : q ≤ P := by dsimp [P]; omega
        cases color : label q with
        | false => exact parent q bounded (by omega) color
        | true =>
          have target_false : label (3 * q) = false := by rw [← form, ← rise, bad]
          exact charge q bounded (by omega) (by omega) (Or.inr ⟨form, mod⟩) ⟨color, target_false⟩
      have fixed : destination n = q := by simp [destination, one, q]
      change destination n ∈ _ ∧ _
      rw [fixed]
      exact ⟨at_q, Or.inr (Or.inr (Or.inl ⟨mod, form⟩))⟩
    · let q := (2 * n - 1) / 3
      have form : q = 2 * (n / 3) + 1 := by dsimp [q]; omega
      have false_q : label q = false := by
        rw [form, odd_step, show 3 * (n / 3) + 2 = n by omega, bad]
      have fixed : destination n = q := by simp [destination, zero, one, q]
      change destination n ∈ _ ∧ _
      rw [fixed]
      exact ⟨parent q (by dsimp [q, P]; omega) (by omega) false_q,
        Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp [q]; omega, false_q⟩))⟩
  have counted : ((primitiveFalsePrefix label X).filter selected).card ≤ (parents ∪ failures).card := by
    apply Finset.card_le_card_of_injOn destination
    · intro n hn
      exact (route n hn).1
    · intro n hn m hm eq
      obtain ⟨n_mem, n_odd, n_anchor⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      obtain ⟨m_mem, m_odd, m_anchor⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have n_bad := (mem_falseStartPrefix.mp n_mem).2.2
      have m_bad := (mem_falseStartPrefix.mp m_mem).2.2
      have n_anchor_ne : n / 2 ≠ m := by
        intro same
        rw [same, m_bad] at n_anchor
        contradiction
      have m_anchor_ne : m / 2 ≠ n := by
        intro same
        rw [same, n_bad] at m_anchor
        contradiction
      have n_route := (route n hn).2
      have m_route := (route m hm).2
      rw [eq] at n_route
      rcases n_route with ⟨parity, form⟩ | ⟨parity, form, good⟩ | ⟨parity, form⟩ | ⟨parity, form, bad⟩ <;>
        rcases m_route with ⟨parity', form'⟩ | ⟨parity', form', good'⟩ | ⟨parity', form'⟩ | ⟨parity', form', bad'⟩ <;>
        first | omega | (rw [good] at bad'; contradiction) | (rw [good'] at bad; contradiction)
  exact counted.trans (Finset.card_union_le _ _)

theorem primitive_false_prefix_le_parents_and_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (X : Nat) (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n ∈ primitiveFalsePrefix label X →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible q) :
    let P := (2 * X + 1) / 3
    (primitiveFalsePrefix label X).card ≤ (falseStartPrefix label P).card +
      ((oddTriplingFailurePrefix label P).filter eligible).card := by
  simpa using primitive_false_prefix_selected_le_parents_and_failures label halve odd_step X
    (fun _ => True) eligible (fun n q entry => include_failure n q (Finset.mem_filter.mp entry).1)

/-- The remaining false starts are inherited from a smaller anchor.
Both parities map injectively to false anchors within their own range. -/
theorem false_prefix_le_dyadic_parents_and_primitive (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (base : label 1 = true) (X : Nat) :
    (falseStartPrefix label X).card ≤ (falseStartPrefix label (X / 2)).card +
      (falseStartPrefix label ((X - 1) / 2)).card + (primitiveFalsePrefix label X).card := by
  let even := (falseStartPrefix label (X / 2)).image (2 * ·)
  let odd := (falseStartPrefix label ((X - 1) / 2)).image (fun p => 2 * p + 1)
  have cover : falseStartPrefix label X ⊆ (even ∪ odd) ∪ primitiveFalsePrefix label X := by
    intro n member
    obtain ⟨upper, positive, bad⟩ := mem_falseStartPrefix.mp member
    have high : 1 < n := by
      by_contra! low
      rw [show n = 1 by omega, base] at bad
      contradiction
    by_cases parity : n % 2 = 0
    · have form : 2 * (n / 2) = n := by omega
      have anchor := halve (n / 2)
      rw [form, bad] at anchor
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨n / 2, mem_falseStartPrefix.mpr ⟨by omega, by omega, anchor.symm⟩, form⟩))))
    · cases color : label (n / 2) with
      | true => exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨member, by omega, color⟩))
      | false =>
        have form : 2 * (n / 2) + 1 = n := by omega
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨n / 2, mem_falseStartPrefix.mpr ⟨by omega, by omega, color⟩, form⟩))))
  calc
    _ ≤ ((even ∪ odd) ∪ primitiveFalsePrefix label X).card := Finset.card_le_card cover
    _ ≤ (even ∪ odd).card + (primitiveFalsePrefix label X).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _

/-- A single global failure count suffices at the two-thirds cutoff. -/
theorem false_prefix_le_dyadic_parents_and_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true) (X : Nat) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix label X).card ≤ (falseStartPrefix label (X / 2)).card +
      (falseStartPrefix label ((X - 1) / 2)).card + (falseStartPrefix label P).card +
      (oddTriplingFailurePrefix label P).card := by
  have primitive := primitive_false_prefix_le_parents_and_failures label halve odd_step X
    (fun _ => True) (fun _ _ _ _ _ => trivial)
  have decomposition := false_prefix_le_dyadic_parents_and_primitive label halve base X
  simp only [Finset.filter_true] at primitive
  dsimp only at primitive ⊢
  omega

/-- Sources with a checked quotient representative and a fixed
remainder transport injectively to the smaller false prefix. -/
theorem primitive_false_prefix_covered_le_quotient (label : Nat → Bool)
    (X stride offset : Nat) (covered : Nat → Bool)
    (sound : ∀ n, covered n = true →
      0 < n / stride ∧ n % stride = offset ∧ label (n / stride) = label n) :
    ((primitiveFalsePrefix label X).filter (fun n => covered n = true)).card ≤
      (falseStartPrefix label (X / stride)).card := by
  apply Finset.card_le_card_of_injOn (fun n => n / stride)
  · intro n entry
    obtain ⟨primitive, found⟩ := Finset.mem_filter.mp entry
    obtain ⟨upper, _, bad⟩ := mem_falseStartPrefix.mp (Finset.mem_filter.mp primitive).1
    obtain ⟨positive, _, same⟩ := sound n found
    exact mem_falseStartPrefix.mpr ⟨Nat.div_le_div_right upper, positive, same.trans bad⟩
  · intro n hn m hm same
    change n / stride = m / stride at same
    have n_form := Nat.mod_add_div n stride
    have m_form := Nat.mod_add_div m stride
    rw [(sound n (Finset.mem_filter.mp hn).2).2.1, same] at n_form
    rw [(sound m (Finset.mem_filter.mp hm).2).2.1] at m_form
    exact n_form.symm.trans m_form

/-- Charge certified quotient sources to their smaller representatives,
and count only failures arising from the other primitive sources. -/
theorem false_prefix_le_dyadic_parents_and_filtered_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (X stride offset : Nat) (covered : Nat → Bool)
    (sound : ∀ n, covered n = true →
      0 < n / stride ∧ n % stride = offset ∧ label (n / stride) = label n)
    (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n ∈ primitiveFalsePrefix label X → covered n ≠ true →
      (n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) →
      FailedTripling label q → eligible q) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix label X).card ≤ (falseStartPrefix label (X / 2)).card +
      (falseStartPrefix label ((X - 1) / 2)).card + (falseStartPrefix label P).card +
      (falseStartPrefix label (X / stride)).card + ((oddTriplingFailurePrefix label P).filter eligible).card := by
  have decomposition := false_prefix_le_dyadic_parents_and_primitive label halve base X
  have known := primitive_false_prefix_covered_le_quotient label X stride offset covered sound
  have unknown := primitive_false_prefix_selected_le_parents_and_failures label halve odd_step X
    (fun n => ¬covered n = true) eligible (fun n q entry =>
      include_failure n q (Finset.mem_filter.mp entry).1 (Finset.mem_filter.mp entry).2)
  rw [← Finset.card_filter_add_card_filter_not (s := primitiveFalsePrefix label X)
    (fun n => covered n = true)] at decomposition
  dsimp only at unknown ⊢
  omega

/-- Actual directed failures with at least one uncovered primitive
source in the cutoff. -/
noncomputable def uncoveredPrimitiveFailures (label : Nat → Bool) (covered : Nat → Bool) (X : Nat) : Finset Nat :=
  (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).filter fun q =>
    (3 * q ∈ primitiveFalsePrefix label X ∧ ¬covered (3 * q) = true) ∨
      (q % 4 = 1 ∧ (3 * q - 1) / 2 ∈ primitiveFalsePrefix label X ∧ ¬covered ((3 * q - 1) / 2) = true)

private theorem primitive_failure_source_located {label : Nat → Bool} {covered : Nat → Bool}
    {X n q : Nat} (source : n ∈ primitiveFalsePrefix label X) (miss : ¬covered n = true)
    (form : n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1)) :
    (3 * q ∈ primitiveFalsePrefix label X ∧ ¬covered (3 * q) = true) ∨
      (q % 4 = 1 ∧ (3 * q - 1) / 2 ∈ primitiveFalsePrefix label X ∧ ¬covered ((3 * q - 1) / 2) = true) := by
  rcases form with direct | ⟨lift, parity⟩
  · exact Or.inl ⟨direct ▸ source, direct ▸ miss⟩
  · have restored : (3 * q - 1) / 2 = n := by omega
    exact Or.inr ⟨parity, restored.symm ▸ source, restored.symm ▸ miss⟩

/-- A bounded count for selected primitive starts can replace their
tripling charges, leaving the other charges in their original range. -/
theorem false_prefix_le_partitioned_primitive_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (X : Nat) (covered : Nat → Bool) :
    (falseStartPrefix label X).card ≤ (falseStartPrefix label (X / 2)).card +
      (falseStartPrefix label ((X - 1) / 2)).card + (falseStartPrefix label ((2 * X + 1) / 3)).card +
      ((primitiveFalsePrefix label X).filter (fun n => covered n = true)).card +
      (uncoveredPrimitiveFailures label covered X).card := by
  have decomposition := false_prefix_le_dyadic_parents_and_primitive label halve base X
  rw [← Finset.card_filter_add_card_filter_not (s := primitiveFalsePrefix label X)
    (fun n => covered n = true)] at decomposition
  have counted := primitive_false_prefix_selected_le_parents_and_failures label halve odd_step X
    (fun n => ¬covered n = true) _ (fun _ _ entry form _ =>
      primitive_failure_source_located (covered := covered) (Finset.mem_filter.mp entry).1
        (Finset.mem_filter.mp entry).2 form)
  unfold uncoveredPrimitiveFailures
  dsimp only at counted
  omega

/-- A source test that is false on every primitive start can be used
in the global recurrence without an extra prefix cost. -/
theorem false_prefix_le_filtered_primitive_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (X : Nat) (covered : Nat → Bool) (misses : ∀ n ∈ primitiveFalsePrefix label X, ¬covered n = true) :
    (falseStartPrefix label X).card ≤ (falseStartPrefix label (X / 2)).card +
      (falseStartPrefix label ((X - 1) / 2)).card + (falseStartPrefix label ((2 * X + 1) / 3)).card +
      (uncoveredPrimitiveFailures label covered X).card := by
  unfold uncoveredPrimitiveFailures
  have counted := primitive_false_prefix_le_parents_and_failures label halve odd_step X _
    (fun n _ source form _ => primitive_failure_source_located (covered := covered) source (misses n source) form)
  have decomposition := false_prefix_le_dyadic_parents_and_primitive label halve base X
  dsimp only at counted
  omega

theorem false_prefix_le_quarter_filtered_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (X : Nat) (covered : Nat → Bool)
    (sound : ∀ n, covered n = true →
      0 < n / 4 ∧ n % 4 = 3 ∧ label (n / 4) = label n) :
    (falseStartPrefix label X).card ≤ (falseStartPrefix label (X / 2)).card +
      (falseStartPrefix label ((X - 1) / 2)).card + (falseStartPrefix label ((2 * X + 1) / 3)).card +
      (falseStartPrefix label (X / 4)).card + (uncoveredPrimitiveFailures label covered X).card := by
  unfold uncoveredPrimitiveFailures
  apply false_prefix_le_dyadic_parents_and_filtered_tripling label halve odd_step base X 4 3 covered sound
  intro n q source miss form _
  exact primitive_failure_source_located source miss form

#print axioms primitive_false_prefix_le_parents_and_failures
#print axioms false_prefix_le_dyadic_parents_and_tripling
#print axioms false_prefix_le_dyadic_parents_and_filtered_tripling
#print axioms false_prefix_le_quarter_filtered_tripling
#print axioms false_prefix_le_filtered_primitive_tripling

end CollatzResearch
