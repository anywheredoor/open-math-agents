import FiniteDirectedFailureCount
import SmallerUnitRoutes
import BasinVariation

namespace CollatzResearch

private def crestResidue (a : Nat) : Nat :=
  if 0 < a ∧ a % 2 = 0 then (3 * crestResidue (a / 2)) % 4 else a % 4
termination_by a
decreasing_by omega

private theorem crest_residue_even_part (k u : Nat) (odd : u % 2 = 1) :
    crestResidue (2 ^ k * u) = (3 ^ k * u) % 4 := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.one_mul]
    rw [crestResidue, if_neg (by omega)]
  | succ k ih =>
    have scale : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [pow_succ', Nat.mul_assoc]
    have positive : 0 < 2 ^ k * u := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    rw [scale, crestResidue, if_pos (by omega), show 2 * (2 ^ k * u) / 2 = 2 ^ k * u by omega,
      ih, Nat.mul_mod_mod, pow_succ', Nat.mul_assoc]

/-- For an odd `n = 2^(k+1) * u - 1` with `u` odd, this is `3^k * u mod 4`. -/
def oddCrestDigit (n : Nat) : Nat := crestResidue ((n + 1) / 2)

theorem odd_crest_digit_of_form {n k u : Nat} (form : n + 1 = 2 ^ (k + 1) * u) (odd : u % 2 = 1) :
    oddCrestDigit n = (3 ^ k * u) % 4 := by
  have part : (n + 1) / 2 = 2 ^ k * u := by
    rw [form, pow_succ', Nat.mul_assoc]
    omega
  simpa only [oddCrestDigit, part] using crest_residue_even_part k u odd

/-- Two unread bits above the initial odd-run length suffice to fix the
crest digit on a progression. -/
theorem odd_crest_digit_lift {n k u : Nat} (form : n + 1 = 2 ^ (k + 1) * u)
    (odd : u % 2 = 1) (t : Nat) :
    oddCrestDigit (n + 2 ^ (k + 3) * t) = oddCrestDigit n := by
  have scale : 2 ^ (k + 3) = 2 ^ (k + 1) * 4 := by
    rw [show k + 3 = k + 1 + 2 by omega, pow_add]
    rfl
  have lifted : n + 2 ^ (k + 3) * t + 1 = 2 ^ (k + 1) * (u + 4 * t) := by
    calc
      _ = (n + 1) + 2 ^ (k + 3) * t := by ac_rfl
      _ = _ := by rw [form, scale, Nat.mul_add, Nat.mul_assoc]
  have multiple : (3 ^ k * (4 * t)) % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨3 ^ k * t, by ac_rfl⟩
  rw [odd_crest_digit_of_form lifted (by omega), odd_crest_digit_of_form form odd,
    Nat.mul_add, Nat.add_mod, multiple, Nat.add_zero, Nat.mod_mod]

/-- Every odd false source below twice the first false start has the
rising crest, since a drop would join it to the smaller half. -/
theorem false_crest_digit_below_double (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ n : Nat} (least_pos : 1 < n₀) (band : n < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (lower : n₀ ≤ n) (odd : n % 2 = 1) (bad : label n = false) :
    oddCrestDigit n = 1 := by
  obtain ⟨k, u, part, u_odd⟩ := power_two_odd_part ((n + 1) / 2) (by omega : 0 < (n + 1) / 2)
  have form : n + 1 = 2 ^ (k + 1) * u := by
    rw [pow_succ', Nat.mul_assoc, ← part]
    omega
  rw [odd_crest_digit_of_form form u_odd]
  have product_odd : (3 ^ k * u) % 2 = 1 := Nat.odd_iff.mp
    (((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr u_odd))
  by_contra wrong
  have drop : (3 ^ k * u) % 4 = 3 := by omega
  have same := odd_run_drop_by_crest label halve odd_step form drop
  rw [bad, skip ((n - 1) / 2) (by omega) (by omega)] at same
  contradiction

/-- This specializes the crest test to the shorter first band. -/
theorem first_band_false_crest_digit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X n : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (lower : n₀ ≤ n) (upper : n ≤ X) (odd : n % 2 = 1) (bad : label n = false) :
    oddCrestDigit n = 1 :=
  false_crest_digit_below_double label halve odd_step least_pos (by omega) skip lower odd bad

#print axioms false_crest_digit_below_double

/-- The even endpoint of the initial odd run has precisely one factor of
two. The corresponding accelerated odd step divides by four. -/
theorem first_band_false_initial_run_end (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X n : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true)
    (lower : n₀ ≤ n) (upper : n ≤ X) (odd : n % 2 = 1) (bad : label n = false) :
    ∃ k u, n + 1 = 2 ^ (k + 1) * u ∧ u % 2 = 1 ∧ ((shortcut^[k + 1]) n) % 4 = 2 := by
  obtain ⟨k, u, part, u_odd⟩ := power_two_odd_part ((n + 1) / 2) (by omega : 0 < (n + 1) / 2)
  have form : n + 1 = 2 ^ (k + 1) * u := by
    rw [pow_succ', Nat.mul_assoc, ← part]
    omega
  have flag := first_band_false_crest_digit label halve odd_step least_pos band skip lower upper odd bad
  rw [odd_crest_digit_of_form form u_odd] at flag
  refine ⟨k, u, form, u_odd, ?_⟩
  rw [show n = 2 ^ (k + 1) * u - 1 by omega, all_odd_stretch (by omega : 0 < u), pow_succ', Nat.mul_assoc]
  omega

private theorem false_below_double_is_odd (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    {n₀ n : Nat} (positive : 0 < n) (bound : n < 2 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) (bad : label n = false) : n % 2 = 1 := by
  by_contra! even
  have color := halve (n / 2)
  rw [show 2 * (n / 2) = n by omega, bad, skip (n / 2) (by omega) (by omega)] at color
  contradiction

private theorem least_false_mod_four (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (least_pos : 1 < n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) : n₀ % 4 = 3 := by
  have odd := false_below_double_is_odd label halve (by omega) (by omega) skip first
  by_contra! wrong
  let t := n₀ / 4
  have form : 2 * (2 * t) + 1 = n₀ := by dsimp [t]; omega
  have smaller : 3 * t + 1 < n₀ := by dsimp [t] at form ⊢; omega
  have color := odd_step (2 * t)
  rw [form, show 3 * (2 * t) + 2 = 2 * (3 * t + 1) by omega, halve, first,
    skip (3 * t + 1) (by omega) smaller] at color
  contradiction

/-- An even mixed triple with false outer labels rolls back to the same
orientation at three quarters of its index, or to a tripling out of the
false set. An odd one supplies an earlier adjacent false pair. -/
theorem false_outer_mixed_predecessor (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {m : Nat} (mixed : mixedTriple label m) (bad : label m = false) :
    (m % 2 = 1 ∧ label ((m - 1) / 2) = false ∧ label ((m + 1) / 2) = false) ∨
    ∃ q, m = 4 * q ∧ label q = false ∧
      ((mixedTriple label (3 * q) ∧ label (3 * q) = false) ∨ label (3 * q) = true) := by
  have next := mixed.1.symm.trans bad
  by_cases even : m % 2 = 0
  · have detected := mixed_triple_boundary label halve odd_step mixed
    rw [if_pos even] at detected
    let q := m / 4
    have form : m = 4 * q := by have four := detected.1; dsimp [q]; omega
    have double_form : 2 * (2 * q) = m := by omega
    have q_bad := ((halve (2 * q)).trans (halve q)).symm.trans ((congrArg label double_form).trans bad)
    have next_form : 2 * (2 * q) + 1 = m + 1 := by omega
    have right : label (3 * q + 1) = false := by
      have adjacent := odd_step (2 * q)
      rw [next_form, show 3 * (2 * q) + 2 = 2 * (3 * q + 1) by omega, halve] at adjacent
      exact adjacent.symm.trans next
    have middle : label (3 * m + 2) = true := by
      cases result : label (3 * m + 2) with
      | true => rfl
      | false => exact (mixed.2 (bad.trans result.symm)).elim
    have shifted : label (9 * q + 2) = true := by
      have image := (odd_step (3 * q)).symm
      rw [show 3 * (3 * q) + 2 = 9 * q + 2 by omega] at image
      have half_form : 3 * m + 2 = 2 * (2 * (3 * q) + 1) := by omega
      exact image.trans ((halve _).symm.trans ((congrArg label half_form.symm).trans middle))
    refine Or.inr ⟨q, form, q_bad, ?_⟩
    cases color : label (3 * q) with
    | true => exact Or.inr rfl
    | false =>
      left
      refine ⟨⟨color.trans right.symm, ?_⟩, rfl⟩
      rw [show 3 * (3 * q) + 2 = 9 * q + 2 by omega, shifted, color]
      decide
  · have odd : m % 2 = 1 := by omega
    have left_bad : label ((m - 1) / 2) = false := by
      rcases odd_run_label_split label halve odd_step odd with lower | upper
      · exact lower.symm.trans bad
      · exact (mixed.2 (upper.trans (odd_step m))).elim
    have right_form : 2 * ((m + 1) / 2) = m + 1 := by omega
    exact Or.inl ⟨odd, left_bad, (halve _).symm.trans ((congrArg label right_form).trans next)⟩

/-- Repeated even rollbacks end at an earlier adjacent false pair or a
tripling out of the false set. -/
theorem false_outer_mixed_terminal (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {m : Nat} (positive : 0 < m) (mixed : mixedTriple label m) (bad : label m = false) :
    (∃ p, 2 * p + 1 ≤ m ∧ label p = false ∧ label (p + 1) = false) ∨
    (∃ q, 0 < q ∧ 4 * q ≤ m ∧ label q = false ∧ label (3 * q) = true) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases false_outer_mixed_predecessor label halve odd_step mixed bad with odd | even
    · obtain ⟨parity, left, right⟩ := odd
      have form : (m - 1) / 2 + 1 = (m + 1) / 2 := by omega
      exact Or.inl ⟨(m - 1) / 2, by omega, left, form.symm ▸ right⟩
    · obtain ⟨q, form, q_bad, earlier | outgoing⟩ := even
      · rcases ih (3 * q) (by omega) (by omega) earlier.1 earlier.2 with left | right
        · obtain ⟨p, limit, first, second⟩ := left
          exact Or.inl ⟨p, by omega, first, second⟩
        · obtain ⟨r, rp, limit, first, second⟩ := right
          exact Or.inr ⟨r, rp, by omega, first, second⟩
      · exact Or.inr ⟨q, by omega, by omega, q_bad, outgoing⟩

/-- The first mixed triple has convergent outer starts. A mixed triple
with nonconvergent outer starts cannot occur below four times the least
nonconvergent start. -/
theorem first_mixed_triple_orientation_gap (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ : Nat} (least_pos : 1 < n₀) (first : label n₀ = false)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) :
    (∀ m < (n₀ - 1) / 2, ¬ mixedTriple label m) ∧
    mixedTriple label ((n₀ - 1) / 2) ∧ label ((n₀ - 1) / 2) = true ∧
    ∀ m < 4 * n₀, mixedTriple label m → label m = true := by
  have least_mod := least_false_mod_four label halve odd_step least_pos first skip
  let seed := (n₀ - 1) / 2
  have seed_form : 2 * seed + 1 = n₀ := by dsimp [seed]; omega
  have seed_true : label seed = true := skip seed (by omega) (by omega)
  refine ⟨?_, ?_, seed_true, ?_⟩
  · intro m below mixed
    have left := mixed.1.trans (skip (m + 1) (by omega) (by omega))
    have middle := (odd_step m).symm.trans (skip (2 * m + 1) (by omega) (by omega))
    exact mixed.2 (left.trans middle.symm)
  · change label seed = label (seed + 1) ∧ label seed ≠ label (3 * seed + 2)
    rw [seed_true, skip (seed + 1) (by omega) (by omega), ← odd_step seed, seed_form, first]
    decide
  · intro m bound mixed
    cases color : label m with
    | true => rfl
    | false =>
      exfalso
      have next : label (m + 1) = false := mixed.1.symm.trans color
      have positive : 0 < m := by
        by_contra! zero
        have one : m + 1 = 1 := by omega
        rw [one, skip 1 (by omega) least_pos] at next
        contradiction
      rcases false_outer_mixed_predecessor label halve odd_step mixed color with odd | even
      · obtain ⟨parity, smaller_bad, p_bad⟩ := odd
        let p := (m + 1) / 2
        have lower : (m - 1) / 2 = p - 1 := by dsimp [p]; omega
        rw [lower] at smaller_bad
        by_cases p_small : p < 2 * n₀
        · have p_odd := false_below_double_is_odd label halve (by omega) p_small skip p_bad
          have p_lower : n₀ ≤ p := by
            by_contra! small
            rw [skip p (by omega) small] at p_bad
            contradiction
          have even_parent : 2 * ((p - 1) / 2) = p - 1 := by omega
          have same := (congrArg label even_parent.symm).trans (halve ((p - 1) / 2))
          rw [smaller_bad, skip ((p - 1) / 2) (by omega) (by omega)] at same
          contradiction
        · have edge : p = 2 * n₀ := by omega
          have shape : (2 * n₀ - 1) + 1 = 2 ^ (0 + 1) * n₀ := by
            change (2 * n₀ - 1) + 1 = 2 * n₀
            omega
          have crest : (3 ^ 0 * n₀) % 4 = 3 := by simpa only [pow_zero, Nat.one_mul] using least_mod
          have drop := odd_run_drop_by_crest label halve odd_step shape crest
          have index : (2 * n₀ - 1 - 1) / 2 = n₀ - 1 := by omega
          rw [index, skip (n₀ - 1) (by omega) (by omega)] at drop
          rw [edge, drop] at smaller_bad
          contradiction
      · obtain ⟨q, form, q_bad, _⟩ := even
        rw [skip q (by omega) (by omega)] at q_bad
        contradiction

/-- The two source forms place a failed cofactor in different bands.
Each band has its own cutoff for a size-decreasing comparison. -/
def firstBandTriplingEligible (n₀ X depth clock period q : Nat) : Bool :=
  (decide (n₀ ≤ 3 * q ∧ 3 * q ≤ X ∧ oddCrestDigit (3 * q) = 1) &&
    !boundedForwardTriplingCovered 2 depth clock period q) ||
  (decide (2 * n₀ + 1 ≤ 3 * q ∧ 3 * q ≤ 2 * X + 1 ∧ q % 4 = 1 ∧
      oddCrestDigit ((3 * q - 1) / 2) = 1) &&
    (!boundedForwardTriplingCovered 1 depth clock period q && !boundedForwardUpperSourceCovered clock period q))

theorem first_false_band_le_remaining_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n₀ X : Nat} (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (skip : ∀ n, 0 < n → n < n₀ → label n = true) (depth clock period : Nat) :
    (falseStartPrefix label X).card ≤
      ((oddTriplingFailurePrefix label ((2 * X + 1) / 3)).filter
        (fun q => firstBandTriplingEligible n₀ X depth clock period q = true)).card := by
  apply first_false_band_le_filtered_directed_failures label halve odd_step least_pos band skip
  intro n q lower upper odd bad fails form
  have crest := first_band_false_crest_digit label halve odd_step least_pos band skip lower upper odd bad
  have not_covered (ratio : Nat) (small : ratio * (q + 1) ≤ n₀ + 1) :
      boundedForwardTriplingCovered ratio depth clock period q = false := by
    cases tested : boundedForwardTriplingCovered ratio depth clock period q with
    | false => rfl
    | true =>
      obtain ⟨v, positive, bound, failure⟩ :=
        bounded_forward_tripling_covered_failure label halve odd_step tested fails
      rw [skip v positive (by omega)] at failure
      contradiction
  simp only [firstBandTriplingEligible, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  rcases form with same | same
  · exact Or.inl ⟨⟨by omega, by omega, same ▸ crest⟩, not_covered 2 (by omega)⟩
  · have source : (3 * q - 1) / 2 = n := by omega
    have not_upper : boundedForwardUpperSourceCovered clock period q = false := by
      cases tested : boundedForwardUpperSourceCovered clock period q with
      | false => rfl
      | true =>
        obtain ⟨v, positive, bound, failure⟩ :=
          bounded_forward_upper_source_covered_failure label halve odd_step tested (source.symm ▸ bad)
        rw [skip v positive (by omega)] at failure
        contradiction
    exact Or.inr ⟨⟨by omega, by omega, by omega, source.symm ▸ crest⟩, not_covered 1 (by omega), not_upper⟩

/-- Recursion certifies progressions missed by a one-word test in both bands. -/
theorem first_band_recursive_examples :
    (boundedTriplingCovered 2 1 1024 73 = false ∧ boundedTriplingCovered 2 8 1024 73 = true) ∧
    (boundedTriplingCovered 1 1 1024 67 = false ∧ boundedTriplingCovered 1 8 1024 67 = true) := by
  decide

/-- The upper source can give a descent independently of the tripled head. -/
theorem first_band_forward_examples :
    boundedForwardTriplingCovered 2 0 16 1024 3 = true ∧
    boundedForwardTriplingCovered 1 8 16 1024 9 = false ∧
    boundedForwardUpperSourceCovered 16 1024 9 = true := by
  decide

end CollatzResearch

#print axioms CollatzResearch.first_false_band_le_remaining_tripling
#print axioms CollatzResearch.first_band_false_crest_digit
#print axioms CollatzResearch.first_band_false_initial_run_end
#print axioms CollatzResearch.first_mixed_triple_orientation_gap
#print axioms CollatzResearch.false_outer_mixed_terminal
#print axioms CollatzResearch.odd_crest_digit_lift
#print axioms CollatzResearch.first_band_recursive_examples
#print axioms CollatzResearch.first_band_forward_examples
