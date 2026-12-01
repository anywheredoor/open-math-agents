import TriplingPrefixTransfer

namespace CollatzResearch

/-- Three trailing ones let the triple and the aligned half reach
the same ordinary orbit. -/
theorem triple_seven_mod_eight_label_eq_half (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (residue : n % 8 = 7) : label (3 * n) = label (n / 2) := by
  let t := n / 8
  have form : n = 8 * t + 7 := by dsimp [t]; omega
  have triple := odd_step (12 * t + 10)
  rw [show 2 * (12 * t + 10) + 1 = 3 * n by rw [form]; omega,
    show 3 * (12 * t + 10) + 2 = 2 * (2 * (9 * t + 8)) by omega, halve, halve] at triple
  have first := odd_step (2 * t + 1)
  rw [show 2 * (2 * t + 1) + 1 = n / 2 by rw [form]; omega,
    show 3 * (2 * t + 1) + 2 = 2 * (3 * t + 2) + 1 by omega] at first
  have second := odd_step (3 * t + 2)
  rw [show 3 * (3 * t + 2) + 2 = 9 * t + 8 by omega] at second
  exact triple.trans (first.trans second).symm

theorem false_frontier_seven_mod_eight_has_true_triple (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {X n : Nat} (frontier : n ∈ falseDyadicFrontierPrefix label X) (residue : n % 8 = 7) :
    label (3 * n) = true := by
  rw [triple_seven_mod_eight_label_eq_half label halve odd_step residue]
  exact (no_false_dyadic_ancestor_iff label n).mp (Finset.mem_filter.mp frontier).2 1 (by decide) (by omega)

private theorem quotient_prefixes_true {label : Nat → Bool} {n : Nat}
    (good : AllDyadicPrefixesTrue label n) (k : Nat) : AllDyadicPrefixesTrue label (n / 2 ^ k) := by
  intro j positive
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at positive ⊢
  exact good (k + j) positive

private theorem first_bad_quotient_of_triple (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {u : Nat} (good : AllDyadicPrefixesTrue label u) (bad : ¬AllDyadicPrefixesTrue label (3 * u)) :
    ∃ q, q ≤ u ∧ AllDyadicPrefixesTrue label q ∧
      q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) (3 * u) := by
  have exists_bad : ∃ j, 0 < (3 * u) / 2 ^ j ∧ label ((3 * u) / 2 ^ j) = false := by
    by_contra! no
    apply bad
    intro j pos
    cases tested : label ((3 * u) / 2 ^ j) with
    | true => rfl
    | false => exact False.elim (no j pos tested)
  obtain ⟨j, pos, color⟩ := exists_bad
  obtain ⟨k, _, source⟩ := exists_first_false_dyadic_prefix label pos color
  obtain ⟨d, _, charge⟩ := false_tripling_prefix_charges_to_true_prefix label halve odd_step base good source
  exact ⟨u / 2 ^ d, Nat.div_le_self _ _, quotient_prefixes_true good d, charge⟩

private theorem frontier_quotient_prefixes_true {label : Nat → Bool} {X n k : Nat}
    (source : n ∈ falseDyadicFrontierPrefix label X) (depth : 0 < k) :
    AllDyadicPrefixesTrue label (n / 2 ^ k) := by
  intro j positive
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at positive ⊢
  exact (no_false_dyadic_ancestor_iff label n).mp (Finset.mem_filter.mp source).2
    (k + j) (by omega) positive

private theorem frontier_of_false_with_true_half_prefixes {label : Nat → Bool} {n : Nat}
    (positive : 0 < n) (bad : label n = false) (good : AllDyadicPrefixesTrue label (n / 2)) :
    n ∈ falseDyadicFrontierPrefix label n := by
  apply Finset.mem_filter.mpr ⟨mem_falseStartPrefix.mpr ⟨le_rfl, positive, bad⟩, ?_⟩
  apply (no_false_dyadic_ancestor_iff label n).mpr
  intro j depth ancestor_pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero depth.ne'
  have nesting : n / 2 ^ k.succ = (n / 2) / 2 ^ k := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
  rw [nesting] at ancestor_pos ⊢
  exact good k ancestor_pos

/-- A first false prefix in this short-odd-run class either exposes a
small forward failure or transfers to a new first false prefix. -/
theorem frontier_sixteen_eleven_transfers_or_charges_small (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {X s : Nat} (source : 16 * s + 11 ∈ falseDyadicFrontierPrefix label X) :
    (∃ Y q, q ≤ 3 * s + 2 ∧ AllDyadicPrefixesTrue label q ∧
      q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) Y) ∨
    18 * s + 13 ∈ falseDyadicFrontierPrefix label (18 * s + 13) := by
  classical
  let a := 2 * s + 1
  let u := 3 * s + 2
  let m := 18 * s + 13
  have a_true : AllDyadicPrefixesTrue label a := by
    have aligned : a = (16 * s + 11) / 2 ^ 3 := by dsimp [a]; omega
    rw [aligned]
    exact frontier_quotient_prefixes_true source (by decide)
  have next : shortcut a = u := by dsimp [a, u]; simp [shortcut]; omega
  by_cases u_true : AllDyadicPrefixesTrue label u
  · by_cases triple : AllDyadicPrefixesTrue label (3 * u)
    · have bad := (mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1).2.2
      have first := odd_step (8 * s + 5)
      have second := odd_step (12 * s + 8)
      rw [show 2 * (8 * s + 5) + 1 = 16 * s + 11 by omega,
        show 3 * (8 * s + 5) + 2 = 2 * (12 * s + 8) + 1 by omega, bad, second,
        show 3 * (12 * s + 8) + 2 = 2 * m by dsimp [m]; omega, halve] at first
      apply Or.inr
      apply frontier_of_false_with_true_half_prefixes (by dsimp [m]; omega) first.symm
      rwa [show m / 2 = 3 * u by dsimp [m, u]; omega]
    · obtain ⟨q, cap, prefixes, entry⟩ := first_bad_quotient_of_triple label halve odd_step base u_true triple
      exact Or.inl ⟨3 * u, q, cap, prefixes, entry⟩
  · have bad : ¬AllDyadicPrefixesTrue label (shortcut a) := by rwa [next]
    obtain ⟨j, _, charge⟩ := shortcut_leaves_all_true_prefixes label halve odd_step base a_true bad
    have upper : a ≤ u := by dsimp [a, u]; omega
    exact Or.inl ⟨3 * a, a / 2 ^ j, (Nat.div_le_self _ _).trans upper, quotient_prefixes_true a_true j, charge⟩

theorem frontier_eight_one_descends_or_charges_small (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {X s : Nat} (source : 8 * s + 1 ∈ falseDyadicFrontierPrefix label X) :
    (∃ q, q ≤ s ∧ AllDyadicPrefixesTrue label q ∧
      q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) (3 * s)) ∨
    6 * s + 1 ∈ falseDyadicFrontierPrefix label (6 * s + 1) := by
  classical
  have good : AllDyadicPrefixesTrue label s := by
    have aligned : (8 * s + 1) / 2 ^ 3 = s := by omega
    have known := frontier_quotient_prefixes_true (k := 3) source (by decide)
    rwa [aligned] at known
  by_cases triple : AllDyadicPrefixesTrue label (3 * s)
  · have bad := (mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1).2.2
    have first := odd_step (4 * s)
    rw [show 2 * (4 * s) + 1 = 8 * s + 1 by omega,
      show 3 * (4 * s) + 2 = 2 * (6 * s + 1) by omega, halve, bad] at first
    refine Or.inr (frontier_of_false_with_true_half_prefixes (by omega) first.symm ?_)
    rwa [show (6 * s + 1) / 2 = 3 * s by omega]
  · exact Or.inl (first_bad_quotient_of_triple label halve odd_step base good triple)

private theorem three_mod_sixteen_label_eq_half (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (16 * t + 3) = label ((16 * t + 3) / 2) := by
  have a := odd_step (8 * t + 1)
  have b := odd_step (12 * t + 2)
  have c := odd_step (4 * t)
  have d := odd_step (3 * t)
  rw [show 2 * (8 * t + 1) + 1 = 16 * t + 3 by omega,
    show 3 * (8 * t + 1) + 2 = 2 * (12 * t + 2) + 1 by omega, b,
    show 3 * (12 * t + 2) + 2 = 2 * (2 * (9 * t + 2)) by omega, halve, halve] at a
  rw [show 2 * (4 * t) + 1 = (16 * t + 3) / 2 by omega,
    show 3 * (4 * t) + 2 = 2 * (2 * (3 * t) + 1) by omega, halve, d,
    show 3 * (3 * t) + 2 = 9 * t + 2 by omega] at c
  exact a.trans c.symm

/-- A false odd number with a true aligned half has one of three suffixes. -/
theorem odd_false_with_true_half_suffix (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (odd : n % 2 = 1) (bad : label n = false) (half : label (n / 2) = true) :
    n % 8 = 1 ∨ n % 8 = 7 ∨ n % 16 = 11 := by
  have primitive : n ∈ primitiveFalsePrefix label n :=
    Finset.mem_filter.mpr ⟨mem_falseStartPrefix.mpr ⟨le_rfl, by omega, bad⟩, odd, half⟩
  have no_five := primitive_false_not_five_mod_eight label halve odd_step primitive
  have no_three : n % 16 ≠ 3 := by
    intro residue
    have same := three_mod_sixteen_label_eq_half label halve odd_step (n / 16)
    rw [show 16 * (n / 16) + 3 = n by omega, bad, half] at same
    contradiction
  omega

/-- A false dyadic frontier point outside the reverse residue has two
possible shortcut transfers, each with a bounded forward alternative. -/
theorem false_frontier_transfer_cases (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {X n : Nat} (source : n ∈ falseDyadicFrontierPrefix label X) :
    (n % 8 = 7 ∧ label (3 * n) = true) ∨
    (∃ Y q, q ≤ (3 * n) / 16 ∧ AllDyadicPrefixesTrue label q ∧
      q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) Y) ∨
    (n % 8 = 1 ∧ (3 * n + 1) / 4 ∈ falseDyadicFrontierPrefix label ((3 * n + 1) / 4)) ∨
    (n % 16 = 11 ∧ (9 * n + 5) / 8 ∈ falseDyadicFrontierPrefix label ((9 * n + 5) / 8)) := by
  obtain ⟨entry, miss⟩ := Finset.mem_filter.mp source
  obtain ⟨_, pos, bad⟩ := mem_falseStartPrefix.mp entry
  have large : 1 < n := by
    by_contra! small
    rw [show n = 1 by omega, base] at bad
    contradiction
  have half := (no_false_dyadic_ancestor_iff label n).mp miss 1 (by decide) (by omega)
  change label (n / 2) = true at half
  have odd : n % 2 = 1 := by
    by_contra! even
    have same := halve (n / 2)
    rw [show 2 * (n / 2) = n by omega, half, bad] at same
    contradiction
  have primitive : n ∈ primitiveFalsePrefix label X := Finset.mem_filter.mpr ⟨entry, odd, half⟩
  have cannot_five := primitive_false_not_five_mod_eight label halve odd_step primitive
  by_cases seven : n % 8 = 7
  · exact Or.inl ⟨seven, false_frontier_seven_mod_eight_has_true_triple label halve odd_step source seven⟩
  by_cases one : n % 8 = 1
  · let s := n / 8
    have form : n = 8 * s + 1 := by dsimp [s]; omega
    have src : 8 * s + 1 ∈ falseDyadicFrontierPrefix label X := by rwa [← form]
    rcases frontier_eight_one_descends_or_charges_small label halve odd_step base src with small | moved
    · obtain ⟨q, cap, prefixes, failure⟩ := small
      exact Or.inr (Or.inl ⟨3 * s, q, by omega, prefixes, failure⟩)
    · have target : (3 * n + 1) / 4 = 6 * s + 1 := by rw [form]; omega
      exact Or.inr (Or.inr (Or.inl ⟨one, target.symm ▸ moved⟩))
  have three : n % 8 = 3 := by omega
  let s := n / 16
  have eleven : n % 16 = 11 := by
    by_contra! other
    have form : n = 16 * s + 3 := by dsimp [s]; omega
    have same := three_mod_sixteen_label_eq_half label halve odd_step s
    rw [← form, bad, half] at same
    contradiction
  have form : n = 16 * s + 11 := by dsimp [s]; omega
  have src : 16 * s + 11 ∈ falseDyadicFrontierPrefix label X := by rwa [← form]
  rcases frontier_sixteen_eleven_transfers_or_charges_small label halve odd_step base src with small | moved
  · obtain ⟨Y, q, cap, prefixes, failure⟩ := small
    exact Or.inr (Or.inl ⟨Y, q, by omega, prefixes, failure⟩)
  · have target : (9 * n + 5) / 8 = 18 * s + 13 := by rw [form]; omega
    exact Or.inr (Or.inr (Or.inr ⟨eleven, target.symm ▸ moved⟩))

/-- The (27mod64) sources transfer to a reverse failure unless
they expose an earlier forward failure with convergent prefixes. -/
theorem frontier_sixtyfour_twentyseven_forward_or_reverse (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {X t : Nat} (source : 64 * t + 27 ∈ falseDyadicFrontierPrefix label X) :
    (∃ Y q, q ≤ 12 * t + 5 ∧ AllDyadicPrefixesTrue label q ∧
      q ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) Y) ∨
    (72 * t + 31 ∈ falseDyadicFrontierPrefix label (72 * t + 31) ∧ label (3 * (72 * t + 31)) = true) := by
  have src : 16 * (4 * t + 1) + 11 ∈ falseDyadicFrontierPrefix label X := by
    rwa [show 16 * (4 * t + 1) + 11 = 64 * t + 27 by omega]
  have result := frontier_sixteen_eleven_transfers_or_charges_small label halve odd_step base src
  rw [show 3 * (4 * t + 1) + 2 = 12 * t + 5 by omega,
    show 18 * (4 * t + 1) + 13 = 72 * t + 31 by omega] at result
  rcases result with small | frontier
  · exact Or.inl small
  · exact Or.inr ⟨frontier, false_frontier_seven_mod_eight_has_true_triple label halve odd_step frontier (by omega)⟩

/-- A run of transfers in the class (11mod16) consumes three
binary factors of the translated starting value at each step. -/
theorem repeated_eleven_mod_sixteen_transfer_scale {n k : Nat}
    (steps : ∀ i < k, (((fun m : Nat => (9 * m + 5) / 8)^[i]) n) % 16 = 11) :
    (8 : Nat) ^ k * (((fun m : Nat => (9 * m + 5) / 8)^[k]) n + 5) = 9 ^ k * (n + 5) := by
  let f (m : Nat) := (9 * m + 5) / 8
  have transfer (m : Nat) (residue : m % 16 = 11) : 8 * (f m + 5) = 9 * (m + 5) := by
    dsimp [f]
    omega
  change 8 ^ k * ((f^[k]) n + 5) = 9 ^ k * (n + 5)
  induction k with
  | zero => simp
  | succ k ih =>
    have previous := ih (fun j h => steps j (by omega))
    have residue := steps k (by omega)
    change ((f^[k]) n) % 16 = 11 at residue
    rw [Function.iterate_succ_apply']
    calc
      _ = 8 ^ k * (8 * (f ((f^[k]) n) + 5)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = 8 ^ k * (9 * ((f^[k]) n + 5)) := by rw [transfer _ residue]
      _ = 9 * (8 ^ k * ((f^[k]) n + 5)) := by ac_rfl
      _ = _ := by rw [previous, Nat.pow_succ]; ac_rfl

theorem repeated_eleven_mod_sixteen_transfer_requires_divisibility {n k : Nat}
    (steps : ∀ i < k, (((fun m : Nat => (9 * m + 5) / 8)^[i]) n) % 16 = 11) :
    (8 : Nat) ^ k ∣ n + 5 := by
  let f (m : Nat) := (9 * m + 5) / 8
  have scaled := repeated_eleven_mod_sixteen_transfer_scale steps
  have multiple : 8 ^ k ∣ 9 ^ k * (n + 5) := ⟨(f^[k]) n + 5, scaled.symm⟩
  exact (((show Nat.Coprime 8 9 by decide).pow_left k).pow_right k).dvd_of_dvd_mul_left multiple

#print axioms triple_seven_mod_eight_label_eq_half
#print axioms frontier_sixtyfour_twentyseven_forward_or_reverse
#print axioms false_frontier_transfer_cases
#print axioms repeated_eleven_mod_sixteen_transfer_scale
#print axioms repeated_eleven_mod_sixteen_transfer_requires_divisibility

end CollatzResearch
