import SharperTripling
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

namespace CollatzResearch

open scoped Classical

def falseStartPrefix (label : Nat → Bool) (X : Nat) : Finset Nat :=
  (Finset.range (X + 1)).filter (fun n => 0 < n ∧ label n = false)

noncomputable def oddTriplingFailurePrefix (label : Nat → Bool) (X : Nat) : Finset Nat :=
  (Finset.range (X + 1)).filter (fun q => 0 < q ∧ q % 2 = 1 ∧ FailedTripling label q)

theorem mem_falseStartPrefix {label : Nat → Bool} {X n : Nat} :
    n ∈ falseStartPrefix label X ↔ n ≤ X ∧ 0 < n ∧ label n = false := by
  simp [falseStartPrefix, Nat.lt_succ_iff]

theorem mem_oddTriplingFailurePrefix {label : Nat → Bool} {X n : Nat} :
    n ∈ oddTriplingFailurePrefix label X ↔ n ≤ X ∧ 0 < n ∧ n % 2 = 1 ∧ FailedTripling label n := by
  simp [oddTriplingFailurePrefix, Nat.lt_succ_iff]

/-- Counting the smaller-source alternatives by their fixed affine forms
bounds the whole false prefix by smaller false prefixes and actual failures. -/
theorem false_prefix_le_smaller_prefixes_and_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) (X : Nat) :
    (falseStartPrefix label X).card ≤
      2 * (falseStartPrefix label (X / 2)).card + (falseStartPrefix label (X / 3)).card +
      (falseStartPrefix label (2 * X / 3)).card + (falseStartPrefix label ((2 * X + 1) / 3)).card +
      2 * (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).card := by
  classical
  let even := (falseStartPrefix label (X / 2)).image (fun p => 2 * p)
  let triple := (falseStartPrefix label (X / 3)).image (fun p => 3 * p)
  let inverse := (falseStartPrefix label (2 * X / 3)).image (fun p => (3 * p + 1) / 2)
  let lower := (falseStartPrefix label (X / 2)).image (fun p => 2 * p + 1)
  let upper := (falseStartPrefix label ((2 * X + 1) / 3)).image (fun p => (3 * p - 1) / 2)
  let failTriple := (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).image (fun p => 3 * p)
  let failUpper := (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).image (fun p => (3 * p - 1) / 2)
  let cover := (((((even ∪ triple) ∪ inverse) ∪ lower) ∪ upper) ∪ failTriple) ∪ failUpper
  have subset : falseStartPrefix label X ⊆ cover := by
    intro n entry
    obtain ⟨bound, positive, bad⟩ := mem_falseStartPrefix.mp entry
    have higher : 1 < n := by
      by_contra! hn
      have eq : n = 1 := by omega
      simp [eq, base] at bad
    simp only [cover, Finset.mem_union]
    by_cases evenN : n % 2 = 0
    · have form : 2 * (n / 2) = n := by omega
      have parent : label (n / 2) = false := (halve _).symm.trans ((congrArg label form).trans bad)
      have member : n ∈ even := Finset.mem_image.mpr
        ⟨n / 2, mem_falseStartPrefix.mpr ⟨by omega, by omega, parent⟩, form⟩
      tauto
    by_cases three : n % 3 = 0
    · have form : 3 * (n / 3) = n := by omega
      cases parent : label (n / 3) with
      | false =>
        have member : n ∈ triple := Finset.mem_image.mpr
          ⟨n / 3, mem_falseStartPrefix.mpr ⟨by omega, by omega, parent⟩, form⟩
        tauto
      | true =>
        have fail : FailedTripling label (n / 3) := ⟨parent, (congrArg label form).trans bad⟩
        have member : n ∈ failTriple := Finset.mem_image.mpr
          ⟨n / 3, mem_oddTriplingFailurePrefix.mpr ⟨by omega, by omega, by omega, fail⟩, form⟩
        tauto
    by_cases two : n % 3 = 2
    · let p := 2 * (n / 3) + 1
      have badParent : label p = false := (odd_step _).trans
        ((congrArg label (show 3 * (n / 3) + 2 = n by omega)).trans bad)
      have capped : p ≤ 2 * X / 3 := by dsimp [p]; omega
      have form : (3 * p + 1) / 2 = n := by dsimp [p]; omega
      have member : n ∈ inverse := Finset.mem_image.mpr
        ⟨p, mem_falseStartPrefix.mpr ⟨capped, by dsimp [p]; omega, badParent⟩, form⟩
      tauto
    rcases odd_run_label_split label halve odd_step (by omega : n % 2 = 1) with drop | rise
    · have parent : label ((n - 1) / 2) = false := drop.symm.trans bad
      have member : n ∈ lower := Finset.mem_image.mpr
        ⟨(n - 1) / 2, mem_falseStartPrefix.mpr ⟨by omega, by omega, parent⟩, by omega⟩
      tauto
    · let p := (2 * n + 1) / 3
      have form : 3 * p = 2 * n + 1 := by dsimp [p]; omega
      have lifted : label (3 * p) = false := by rw [form, ← rise, bad]
      have capped : p ≤ (2 * X + 1) / 3 := by dsimp [p]; omega
      cases parent : label p with
      | false =>
        have member : n ∈ upper := Finset.mem_image.mpr
          ⟨p, mem_falseStartPrefix.mpr ⟨capped, by omega, parent⟩, by omega⟩
        tauto
      | true =>
        have member : n ∈ failUpper := Finset.mem_image.mpr
          ⟨p, mem_oddTriplingFailurePrefix.mpr ⟨capped, by omega, by omega, parent, lifted⟩, by omega⟩
        tauto
  have part1 := Finset.card_union_le even triple
  have part2 := Finset.card_union_le (even ∪ triple) inverse
  have part3 := Finset.card_union_le ((even ∪ triple) ∪ inverse) lower
  have part4 := Finset.card_union_le (((even ∪ triple) ∪ inverse) ∪ lower) upper
  have part5 := Finset.card_union_le ((((even ∪ triple) ∪ inverse) ∪ lower) ∪ upper) failTriple
  have part6 := Finset.card_union_le (((((even ∪ triple) ∪ inverse) ∪ lower) ∪ upper) ∪ failTriple) failUpper
  have image1 : even.card ≤ (falseStartPrefix label (X / 2)).card := Finset.card_image_le
  have image2 : triple.card ≤ (falseStartPrefix label (X / 3)).card := Finset.card_image_le
  have image3 : inverse.card ≤ (falseStartPrefix label (2 * X / 3)).card := Finset.card_image_le
  have image4 : lower.card ≤ (falseStartPrefix label (X / 2)).card := Finset.card_image_le
  have image5 : upper.card ≤ (falseStartPrefix label ((2 * X + 1) / 3)).card := Finset.card_image_le
  have image6 : failTriple.card ≤ (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).card := Finset.card_image_le
  have image7 : failUpper.card ≤ (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).card := Finset.card_image_le
  have counted := Finset.card_le_card subset
  dsimp only [cover] at counted
  omega

/-- In the first band above the least false start, count only failures
eligible for the two possible source forms. -/
theorem first_false_band_selected_le_filtered_directed_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (selected : Nat → Prop) [DecidablePred selected]
    (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n₀ ≤ n → n ≤ X → n % 2 = 1 → label n = false → selected n →
      FailedTripling label q → (n = 3 * q ∨ 2 * n + 1 = 3 * q) → eligible q) :
    ((falseStartPrefix label X).filter selected).card ≤
      ((oddTriplingFailurePrefix label ((2 * X + 1) / 3)).filter eligible).card := by
  let cofactor (n : Nat) := if n % 3 = 0 then n / 3 else (2 * n + 1) / 3
  have locate (n : Nat) (entry : n ∈ falseStartPrefix label X) :
      n₀ ≤ n ∧ n ≤ X ∧ n % 2 = 1 ∧ label n = false ∧
        (n = 3 * cofactor n ∨ 2 * n + 1 = 3 * cofactor n) ∧
        cofactor n ∈ oddTriplingFailurePrefix label ((2 * X + 1) / 3) := by
    obtain ⟨capped, positive, bad⟩ := mem_falseStartPrefix.mp entry
    have lower : n₀ ≤ n := by
      by_contra! small
      rw [skip n positive small] at bad
      contradiction
    have odd : n % 2 = 1 := by
      by_contra! even
      have form : 2 * (n / 2) = n := by omega
      have earlier := skip (n / 2) (by omega) (by omega)
      have alike := halve (n / 2)
      rw [form, bad, earlier] at alike
      contradiction
    refine ⟨lower, capped, odd, bad, ?_⟩
    by_cases three : n % 3 = 0
    · have form : n = 3 * (n / 3) := by omega
      have earlier := skip (n / 3) (by omega) (by omega)
      have charge : FailedTripling label (n / 3) := ⟨earlier, (congrArg label form.symm).trans bad⟩
      simp only [cofactor, if_pos three]
      exact ⟨Or.inl form, mem_oddTriplingFailurePrefix.mpr ⟨by omega, by omega, by omega, charge⟩⟩
    have not_two : n % 3 ≠ 2 := by
      intro two
      have earlier := skip (2 * (n / 3) + 1) (by omega) (by omega)
      have alike := odd_step (n / 3)
      rw [show 3 * (n / 3) + 2 = n by omega, bad, earlier] at alike
      contradiction
    have rise : label n = label (2 * n + 1) := by
      rcases odd_run_label_split label halve odd_step odd with drop | rise
      · have earlier := skip ((n - 1) / 2) (by omega) (by omega)
        rw [bad, earlier] at drop
        contradiction
      · exact rise
    let q := (2 * n + 1) / 3
    have form : 3 * q = 2 * n + 1 := by dsimp [q]; omega
    have charge : FailedTripling label q := ⟨skip q (by omega) (by omega), by rw [form, ← rise, bad]⟩
    simp only [cofactor, if_neg three]
    exact ⟨Or.inr form.symm, mem_oddTriplingFailurePrefix.mpr ⟨by omega, by omega, by omega, charge⟩⟩
  apply Finset.card_le_card_of_injOn cofactor
  · intro n hn
    obtain ⟨source, chosen⟩ := Finset.mem_filter.mp hn
    obtain ⟨lower, upper, odd, bad, form, failure⟩ := locate n source
    exact Finset.mem_filter.mpr ⟨failure,
      include_failure n (cofactor n) lower upper odd bad chosen (mem_oddTriplingFailurePrefix.mp failure).2.2.2 form⟩
  · intro n hn m hm same
    obtain ⟨nlo, nhi, _, _, ns, _⟩ := locate n (Finset.mem_filter.mp hn).1
    obtain ⟨mlo, mhi, _, _, ms, _⟩ := locate m (Finset.mem_filter.mp hm).1
    rcases ns with first | first <;> rcases ms with last | last <;> omega

theorem first_false_band_le_filtered_directed_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (eligible : Nat → Prop) [DecidablePred eligible]
    (include_failure : ∀ n q, n₀ ≤ n → n ≤ X → n % 2 = 1 → label n = false → FailedTripling label q →
      (n = 3 * q ∨ 2 * n + 1 = 3 * q) → eligible q) :
    (falseStartPrefix label X).card ≤
      ((oddTriplingFailurePrefix label ((2 * X + 1) / 3)).filter eligible).card := by
  simpa using first_false_band_selected_le_filtered_directed_failures label halve odd_step
    least_pos band skip (fun _ => True) eligible
    (fun n q lower upper odd bad _ => include_failure n q lower upper odd bad)

#print axioms first_false_band_selected_le_filtered_directed_failures

/-- Each false input in the first band has its own tripling failure. -/
theorem first_false_band_le_directed_failures (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    (falseStartPrefix label X).card ≤
      (oddTriplingFailurePrefix label ((2 * X + 1) / 3)).card := by
  simpa using first_false_band_le_filtered_directed_failures label halve odd_step
    least_pos band skip (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)

private theorem false_source_below_double (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) {n₀ X n : Nat} (least_pos : 1 < n₀)
    (cutoff : X < 2 * n₀) (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (entry : n ∈ falseStartPrefix label X) : n₀ ≤ n ∧ n ≤ X ∧ n % 2 = 1 ∧ label n = false := by
  obtain ⟨bound, positive, bad⟩ := mem_falseStartPrefix.mp entry
  have lower : n₀ ≤ n := by
    by_contra! small
    rw [skip n positive small] at bad
    contradiction
  refine ⟨lower, bound, ?_, bad⟩
  by_contra! even
  have same := halve (n / 2)
  rw [show 2 * (n / 2) = n by omega, bad, skip (n / 2) (by omega) (by omega)] at same
  contradiction

private theorem false_dyadic_odd_child (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ n : Nat} (lower : n₀ ≤ n) (least_pos : 1 < n₀) (bound : n < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) (odd : n % 2 = 1)
    (bad : label n = false) : label (2 * n + 1) = false := by
  rcases odd_run_label_split label halve odd_step odd with small | right
  · rw [bad, skip ((n - 1) / 2) (by omega) (by omega)] at small
    contradiction
  · exact right.symm.trans bad

/-- Below twice the least false start, doubling and the odd neighbor give
two disjoint new copies of the positive false prefix. -/
theorem false_prefix_triples_through_double (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (cutoff : X < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    3 * (falseStartPrefix label X).card ≤ (falseStartPrefix label (2 * X + 1)).card := by
  let A := falseStartPrefix label X
  let evens := A.image (fun n => 2 * n)
  let odds := A.image (fun n => 2 * n + 1)
  have parent {v : Nat} (member : v ∈ evens ∪ odds) :
      ∃ n ∈ A, 2 * n ≤ v ∧ v ≤ 2 * n + 1 ∧ label v = false := by
    rcases Finset.mem_union.mp member with even | odd
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp even
      exact ⟨n, hn, le_rfl, by omega, (halve n).trans (mem_falseStartPrefix.mp hn).2.2⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp odd
      obtain ⟨lower, upper, parity, bad⟩ := false_source_below_double label halve least_pos cutoff skip hn
      exact ⟨n, hn, by omega, le_rfl, false_dyadic_odd_child label halve odd_step lower least_pos
        (upper.trans_lt cutoff) skip parity bad⟩
  have disjoint_pair : Disjoint evens odds := Finset.disjoint_left.mpr (by
    intro v he ho
    obtain ⟨n, _, h₁⟩ := Finset.mem_image.mp he
    obtain ⟨m, _, h₂⟩ := Finset.mem_image.mp ho
    omega)
  have disjoint_base : Disjoint A (evens ∪ odds) := Finset.disjoint_left.mpr (by
    intro v original child
    obtain ⟨n, hn, above, _, _⟩ := parent child
    have lower := (false_source_below_double label halve least_pos cutoff skip hn).1
    have upper := (mem_falseStartPrefix.mp original).1
    omega)
  have subset : A ∪ (evens ∪ odds) ⊆ falseStartPrefix label (2 * X + 1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with base | child
    · obtain ⟨bound, positive, bad⟩ := mem_falseStartPrefix.mp base
      exact mem_falseStartPrefix.mpr ⟨by omega, positive, bad⟩
    · obtain ⟨n, hn, lower, upper, bad⟩ := parent child
      obtain ⟨bound, positive, _⟩ := mem_falseStartPrefix.mp hn
      exact mem_falseStartPrefix.mpr ⟨by omega, by omega, bad⟩
  have even_count : evens.card = A.card := Finset.card_image_of_injective A (by
    intro a b h; dsimp only at h; omega)
  have odd_count : odds.card = A.card := Finset.card_image_of_injective A (by
    intro a b h; dsimp only at h; omega)
  have counted := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint_base, Finset.card_union_of_disjoint disjoint_pair,
    even_count, odd_count] at counted
  change 3 * A.card ≤ _
  omega

/-- Each first-band false start supplies six false values. Only its
first shortcut can meet another source's dyadic pair. -/
theorem first_false_band_growth (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    6 * (falseStartPrefix label X).card ≤ (falseStartPrefix label (3 * X + 2)).card +
      (falseStartPrefix label ((3 * X + 1) / 4)).card := by
  let A := falseStartPrefix label X
  let firstStep (n : Nat) := (3 * n + 1) / 2
  let S := A.image firstStep
  let D₀ := A.image (fun n => 2 * n)
  let D₁ := A.image (fun n => 2 * n + 1)
  let D := D₀ ∪ D₁
  let T₀ := A.image (fun n => 3 * n + 1)
  let T₁ := A.image (fun n => 3 * n + 2)
  let T := T₀ ∪ T₁
  have source {n : Nat} (entry : n ∈ A) : n₀ ≤ n ∧ n ≤ X ∧ n % 2 = 1 ∧ label n = false := by
    exact false_source_below_double label halve least_pos (by omega) skip entry
  have false_values {n : Nat} (entry : n ∈ A) :
      label (firstStep n) = false ∧ label (2 * n) = false ∧ label (2 * n + 1) = false ∧
        label (3 * n + 1) = false ∧ label (3 * n + 2) = false := by
    obtain ⟨lower, upper, odd, bad⟩ := source entry
    have first_eq := odd_step (n / 2)
    rw [show 2 * (n / 2) + 1 = n by omega, show 3 * (n / 2) + 2 = firstStep n by dsimp [firstStep]; omega] at first_eq
    have first_bad := first_eq.symm.trans bad
    have right_bad := false_dyadic_odd_child label halve odd_step lower least_pos (by omega) skip odd bad
    have lifted := (halve (firstStep n)).trans first_bad
    rw [show 2 * firstStep n = 3 * n + 1 by dsimp [firstStep]; omega] at lifted
    exact ⟨first_bad, (halve n).trans bad, right_bad, lifted, (odd_step n).symm.trans right_bad⟩
  have step_bounds {v : Nat} (entry : v ∈ S) : X < v ∧ v ≤ (3 * X + 1) / 2 ∧ label v = false := by
    obtain ⟨n, member, rfl⟩ := Finset.mem_image.mp entry
    obtain ⟨lower, upper, _, _⟩ := source member
    exact ⟨by dsimp [firstStep]; omega, by dsimp [firstStep]; omega, (false_values member).1⟩
  have dyadic_bounds {v : Nat} (entry : v ∈ D) : v / 2 ∈ A ∧ 2 * n₀ ≤ v ∧ v ≤ 2 * X + 1 ∧ label v = false := by
    rcases Finset.mem_union.mp entry with h | h
    · obtain ⟨n, member, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨lower, upper, _, _⟩ := source member
      exact ⟨by simpa using member, by omega, by omega, (false_values member).2.1⟩
    · obtain ⟨n, member, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨lower, upper, _, _⟩ := source member
      exact ⟨by simpa only [show (2 * n + 1) / 2 = n by omega] using member,
        by omega, by omega, (false_values member).2.2.1⟩
  have ternary_bounds {v : Nat} (entry : v ∈ T) : 3 * n₀ < v ∧ v ≤ 3 * X + 2 ∧ label v = false := by
    rcases Finset.mem_union.mp entry with h | h
    · obtain ⟨n, member, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨lower, upper, _, _⟩ := source member
      exact ⟨by omega, by omega, (false_values member).2.2.2.1⟩
    · obtain ⟨n, member, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨lower, upper, _, _⟩ := source member
      exact ⟨by omega, by omega, (false_values member).2.2.2.2⟩
  have card_dyadic : D.card = A.card + A.card := by
    have disjoint : Disjoint D₀ D₁ := Finset.disjoint_left.mpr (by
      intro v left right
      obtain ⟨n, _, hn⟩ := Finset.mem_image.mp left
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp right
      omega)
    exact (Finset.card_union_of_disjoint disjoint).trans (congrArg₂ (· + ·)
      (Finset.card_image_of_injective A (by intro a b h; dsimp only at h; omega))
      (Finset.card_image_of_injective A (by intro a b h; dsimp only at h; omega)))
  have card_ternary : T.card = A.card + A.card := by
    have disjoint : Disjoint T₀ T₁ := Finset.disjoint_left.mpr (by
      intro v left right
      obtain ⟨n, _, hn⟩ := Finset.mem_image.mp left
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp right
      omega)
    exact (Finset.card_union_of_disjoint disjoint).trans (congrArg₂ (· + ·)
      (Finset.card_image_of_injective A (by intro a b h; dsimp only at h; omega))
      (Finset.card_image_of_injective A (by intro a b h; dsimp only at h; omega)))
  have card_step : S.card = A.card := Finset.card_image_of_injective A (by
    intro a b equal
    dsimp [firstStep] at equal
    omega)
  have disjoint_base : Disjoint A (S ∪ D) := Finset.disjoint_left.mpr (by
    intro v base spread
    have top := (source base).2.1
    rcases Finset.mem_union.mp spread with in_step | in_dyadic
    · have down := (step_bounds in_step).1
      omega
    · have down := (dyadic_bounds in_dyadic).2.1
      omega)
  have disjoint_ternary : Disjoint (A ∪ (S ∪ D)) T := Finset.disjoint_left.mpr (by
    intro v earlier later
    have low := (ternary_bounds later).1
    rcases Finset.mem_union.mp earlier with base | spread
    · have top := (source base).2.1
      omega
    · rcases Finset.mem_union.mp spread with step | dyadic
      · have top := (step_bounds step).2.1
        omega
      · have top := (dyadic_bounds dyadic).2.2.1
        omega)
  have overlap : (S ∩ D).card ≤ (falseStartPrefix label ((3 * X + 1) / 4)).card := by
    apply Finset.card_le_card_of_injOn (fun v : Nat => v / 2)
    · intro v member
      obtain ⟨in_step, in_dyadic⟩ := Finset.mem_inter.mp member
      have top := (step_bounds in_step).2.1
      obtain ⟨_, positive, bad⟩ := mem_falseStartPrefix.mp (dyadic_bounds in_dyadic).1
      change v / 2 ∈ falseStartPrefix label ((3 * X + 1) / 4)
      exact mem_falseStartPrefix.mpr ⟨by omega, positive, bad⟩
    · intro v hv w hw equal
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
      have n_odd := (source hn).2.2.1
      have m_odd := (source hm).2.2.1
      dsimp [firstStep] at equal ⊢
      omega
  have all_false : ((A ∪ (S ∪ D)) ∪ T) ⊆ falseStartPrefix label (3 * X + 2) := by
    intro v member
    rcases Finset.mem_union.mp member with earlier | ternary
    · rcases Finset.mem_union.mp earlier with base | spread
      · obtain ⟨lower, upper, _, bad⟩ := source base
        exact mem_falseStartPrefix.mpr ⟨by omega, by omega, bad⟩
      · rcases Finset.mem_union.mp spread with step | dyadic
        · obtain ⟨lower, upper, bad⟩ := step_bounds step
          exact mem_falseStartPrefix.mpr ⟨by omega, by omega, bad⟩
        · obtain ⟨_, lower, upper, bad⟩ := dyadic_bounds dyadic
          exact mem_falseStartPrefix.mpr ⟨by omega, by omega, bad⟩
    · obtain ⟨lower, upper, bad⟩ := ternary_bounds ternary
      exact mem_falseStartPrefix.mpr ⟨upper, by omega, bad⟩
  have inside := Finset.card_le_card all_false
  rw [Finset.card_union_of_disjoint disjoint_ternary, Finset.card_union_of_disjoint disjoint_base,
    card_ternary] at inside
  have union_count := Finset.card_union_add_card_inter S D
  rw [card_step, card_dyadic] at union_count
  change 6 * A.card ≤ _
  omega

end CollatzResearch

#print axioms CollatzResearch.false_prefix_le_smaller_prefixes_and_tripling
#print axioms CollatzResearch.first_false_band_le_directed_failures
#print axioms CollatzResearch.first_false_band_le_filtered_directed_failures
#print axioms CollatzResearch.first_false_band_growth
#print axioms CollatzResearch.false_prefix_triples_through_double
