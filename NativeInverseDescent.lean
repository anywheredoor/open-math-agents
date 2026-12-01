import AffineOrbitPaths

namespace CollatzResearch

private def smallerBranch (input output : AffineBranch) : Prop :=
  0 < output.2 ∧ output.2 < input.2 ∧ output.1 ≤ input.1

private instance (input output : AffineBranch) : Decidable (smallerBranch input output) := by
  unfold smallerBranch
  infer_instance

private def acceptedAtSite (test : AffineBranch → Prop)
    [DecidablePred test] (site : AffineBranch) : Option AffineBranch :=
  if test site then some site
  else do
    let visitor ← checkedMove site .inverseOdd
    if test visitor then some visitor else none

private def smallerAtSite (input : AffineBranch) : AffineBranch → Option AffineBranch :=
  acceptedAtSite (smallerBranch input)

private def nativeMove (site : AffineBranch) : OrbitMove :=
  if site.2 % 2 = 0 then .half else .odd

private def searchAlongNative (search : AffineBranch → Option AffineBranch)
    (site : AffineBranch) : Nat → Option AffineBranch
  | 0 => search site
  | steps + 1 =>
    match search site with
    | some visitor => some visitor
    | none => do
      let next ← checkedMove site (nativeMove site)
      searchAlongNative search next steps

private def smallerThroughInverse (input site : AffineBranch) : Nat → Option AffineBranch
  | 0 => if smallerBranch input site then some site else none
  | steps + 1 =>
    if smallerBranch input site then some site
    else if input.1 * 3 ^ (steps + 1) < site.1 * 2 ^ (steps + 1) then none
    else [OrbitMove.inverseOdd, .double].findSome? fun move => do
      let parent ← checkedMove site move
      smallerThroughInverse input parent steps

private theorem native_move_preserves_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat)
    {a b : AffineBranch} {move : OrbitMove} (verified : checkedMove a move = some b) :
    label (affineValue a t) = label (affineValue b t) :=
  checkedPath_sound label halve odd (word := [move])
    (by simp [checkedPath, verified]) t

private theorem accepted_at_site_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat)
    {test : AffineBranch → Prop} [DecidablePred test]
    {site visitor : AffineBranch} (found : acceptedAtSite test site = some visitor) :
    test visitor ∧ label (affineValue site t) = label (affineValue visitor t) := by
  unfold acceptedAtSite at found
  split at found
  next small =>
    cases Option.some.inj found
    exact ⟨small, rfl⟩
  next =>
    cases step : checkedMove site .inverseOdd with
    | none => simp [step] at found
    | some next =>
      rw [step] at found
      change (if test next then some next else none) = some visitor at found
      split at found
      next small =>
        cases Option.some.inj found
        exact ⟨small, native_move_preserves_label label halve odd t step⟩
      next => contradiction

private theorem search_along_native_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat)
    {site visitor : AffineBranch} {search : AffineBranch → Option AffineBranch}
    {test : AffineBranch → Prop}
    (sound : ∀ {a b}, search a = some b →
      test b ∧ label (affineValue a t) = label (affineValue b t))
    (steps : Nat) (found : searchAlongNative search site steps = some visitor) :
    test visitor ∧ label (affineValue site t) = label (affineValue visitor t) := by
  induction steps generalizing site with
  | zero => exact sound found
  | succ steps ih =>
    cases here : search site with
    | some first =>
      have eq : first = visitor := by simpa [searchAlongNative, here] using found
      exact sound (eq ▸ here)
    | none =>
      cases step : checkedMove site (nativeMove site) with
      | none => simp [searchAlongNative, here, step] at found
      | some next =>
        obtain ⟨accepted, same⟩ := ih (by simpa [searchAlongNative, here, step] using found)
        exact ⟨accepted, (native_move_preserves_label label halve odd t step).trans same⟩

private theorem smaller_through_inverse_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat)
    {input site visitor : AffineBranch} (steps : Nat)
    (found : smallerThroughInverse input site steps = some visitor) :
    smallerBranch input visitor ∧ label (affineValue site t) = label (affineValue visitor t) := by
  induction steps generalizing site with
  | zero =>
    simp only [smallerThroughInverse] at found
    split at found
    next small =>
      cases Option.some.inj found
      exact ⟨small, rfl⟩
    next => contradiction
  | succ steps ih =>
    simp only [smallerThroughInverse] at found
    split at found
    next small =>
      cases Option.some.inj found
      exact ⟨small, rfl⟩
    next =>
      split at found
      next => contradiction
      next =>
        obtain ⟨move, _, work⟩ := List.exists_of_findSome?_eq_some found
        cases h : checkedMove site move with
        | none => simp [h] at work
        | some parent =>
          rw [h] at work
          change smallerThroughInverse input parent steps = some visitor at work
          obtain ⟨smaller, same⟩ := ih work
          exact ⟨smaller, (native_move_preserves_label label halve odd t h).trans same⟩

private def nativeSearchCovered (search : AffineBranch → AffineBranch → Option AffineBranch)
    (period steps n : Nat) : Bool :=
  let input := (period, n % period)
  (searchAlongNative (search input) input steps).isSome

private theorem native_search_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {search : AffineBranch → AffineBranch → Option AffineBranch} {period steps n : Nat}
    {test : AffineBranch → AffineBranch → Prop}
    (sound : ∀ {input a b} t, search input a = some b →
      test input b ∧ label (affineValue a t) = label (affineValue b t))
    (covered : nativeSearchCovered search period steps n = true) :
    ∃ b, test (period, n % period) b ∧ label (affineValue b (n / period)) = label n := by
  let input := (period, n % period)
  let t := n / period
  have input_value : affineValue input t = n := by
    change period * (n / period) + n % period = n
    rw [Nat.add_comm, Nat.mod_add_div]
  change (searchAlongNative (search input) input steps).isSome = true at covered
  cases trace : searchAlongNative (search input) input steps with
  | none => simp [trace] at covered
  | some visitor =>
    obtain ⟨accepted, same⟩ := search_along_native_sound label halve odd t (sound t) steps trace
    exact ⟨visitor, accepted, same.symm.trans (congrArg label input_value)⟩

private theorem native_descent_covered_at_threshold (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (threshold : AffineBranch → AffineBranch)
    {search : AffineBranch → AffineBranch → Option AffineBranch} {period steps n : Nat}
    (sound : ∀ {input a b} t, search input a = some b →
      smallerBranch (threshold input) b ∧ label (affineValue a t) = label (affineValue b t))
    (covered : nativeSearchCovered search period steps n = true) :
    ∃ m, 0 < m ∧ m < affineValue (threshold (period, n % period)) (n / period) ∧ label m = label n := by
  obtain ⟨visitor, ⟨positive, intercept, slope⟩, same⟩ :=
    native_search_covered_sound label halve odd sound covered
  refine ⟨affineValue visitor (n / period), ?_, ?_, same⟩
  · change 0 < visitor.1 * (n / period) + visitor.2
    omega
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ slope) intercept

private theorem native_descent_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {search : AffineBranch → AffineBranch → Option AffineBranch} {period steps n : Nat}
    (sound : ∀ {input a b} t, search input a = some b →
      smallerBranch input b ∧ label (affineValue a t) = label (affineValue b t))
    (covered : nativeSearchCovered search period steps n = true) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n := by
  have found := native_descent_covered_at_threshold label halve odd id sound covered
  simpa only [id, affineValue, Nat.add_comm (period * (n / period)), Nat.mod_add_div] using found

def nativeInverseDescentCovered (steps n : Nat) : Bool :=
  nativeSearchCovered smallerAtSite (2 ^ steps) steps n

theorem native_inverse_descent_eq_of_mod {steps n m : Nat}
    (same : n % 2 ^ steps = m % 2 ^ steps) :
    nativeInverseDescentCovered steps n = nativeInverseDescentCovered steps m := by
  unfold nativeInverseDescentCovered nativeSearchCovered
  rw [same]

private def nearbyReverseBranch (input site : AffineBranch) : Prop :=
  site.1 % 8 = 0 ∧ site.2 % 8 = 7 ∧ 6 * site.1 ≤ 11 * input.1 ∧ 6 * site.2 ≤ 11 * input.2

private instance (input site : AffineBranch) : Decidable (nearbyReverseBranch input site) := by
  unfold nearbyReverseBranch
  infer_instance

def nativeNearbyReverseCovered (steps n : Nat) : Bool :=
  nativeSearchCovered
    (fun input => acceptedAtSite (fun site => smallerBranch input site ∨ nearbyReverseBranch input site))
    (2 ^ steps) steps n

theorem native_nearby_reverse_eq_of_mod {steps n m : Nat}
    (same : n % 2 ^ steps = m % 2 ^ steps) :
    nativeNearbyReverseCovered steps n = nativeNearbyReverseCovered steps m := by
  unfold nativeNearbyReverseCovered nativeSearchCovered
  rw [same]

/-- The search either finds a smaller representative or a close
representative ending in three ones. All comparisons hold on every lift. -/
theorem native_nearby_reverse_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {steps n : Nat} (covered : nativeNearbyReverseCovered steps n = true) :
    (∃ m, 0 < m ∧ m < n ∧ label m = label n) ∨
      (∃ p, p % 8 = 7 ∧ 6 * p ≤ 11 * n ∧ label p = label n) := by
  let M := 2 ^ steps
  let t := n / M
  let input : AffineBranch := (M, n % M)
  have source : affineValue input t = n := by
    change M * (n / M) + n % M = n
    rw [Nat.add_comm, Nat.mod_add_div]
  obtain ⟨site, good, same⟩ := native_search_covered_sound label halve odd
    (fun u => accepted_at_site_sound label halve odd u
      (test := fun b => smallerBranch _ b ∨ nearbyReverseBranch _ b)) covered
  change smallerBranch input site ∨ nearbyReverseBranch input site at good
  rcases good with ⟨positive, intercept, slope⟩ | ⟨div, suffix, slope, intercept⟩
  · apply Or.inl
    refine ⟨affineValue site t, by change 0 < site.1 * t + site.2; omega, ?_, same⟩
    rw [← source]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ slope) intercept
  · apply Or.inr
    refine ⟨affineValue site t, ?_, ?_, same⟩
    · change (site.1 * t + site.2) % 8 = 7
      rw [Nat.add_mod, Nat.mul_mod, div, Nat.zero_mul]
      simp [suffix]
    · rw [← source]
      simp only [affineValue, Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right t slope) intercept

def nativeWithInverseBudgetCovered (steps inverseSteps n : Nat) : Bool :=
  nativeSearchCovered (fun input site => smallerThroughInverse input site inverseSteps) (2 ^ steps) steps n

def nativeMixedDescentCovered (steps inverseSteps ternaryDigits n : Nat) : Bool :=
  nativeSearchCovered (fun input site => smallerThroughInverse input site inverseSteps)
    (2 ^ steps * 3 ^ ternaryDigits) steps n

private def halfNativeThreshold (input : AffineBranch) : AffineBranch :=
  (input.1 / 2, input.2 / 2 + 1)

/-- The same guarded search with comparison against half the original
source, on a modulus with one more binary digit than the native clock. -/
def nativeHalfDescentCovered (steps inverseSteps ternaryDigits n : Nat) : Bool :=
  nativeSearchCovered
    (fun input site => smallerThroughInverse (halfNativeThreshold input) site inverseSteps)
    (2 ^ (steps + 1) * 3 ^ ternaryDigits) steps n

/-- A certified path follows the native orbit and optionally takes one
odd inverse. Each detected binary class has a smaller positive representative. -/
theorem native_inverse_descent_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {steps n : Nat}
    (covered : nativeInverseDescentCovered steps n = true) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n :=
  native_descent_covered_sound label halve odd
    (fun t => accepted_at_site_sound label halve odd t (test := smallerBranch _)) covered

/-- Each successful bounded reverse search gives a smaller positive start
with the same label, uniformly on the whole binary class. -/
theorem native_with_inverse_budget_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {steps inverseSteps n : Nat}
    (covered : nativeWithInverseBudgetCovered steps inverseSteps n = true) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n :=
  native_descent_covered_sound label halve odd
    (fun t => smaller_through_inverse_sound label halve odd t inverseSteps) covered

/-- A mixed binary and ternary refinement can support additional odd
inverses while keeping the certificate valid for every lift. -/
theorem native_mixed_descent_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {steps inverseSteps ternaryDigits n : Nat}
    (covered : nativeMixedDescentCovered steps inverseSteps ternaryDigits n = true) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n :=
  native_descent_covered_sound label halve odd
    (fun t => smaller_through_inverse_sound label halve odd t inverseSteps) covered

/-- A successful half-size search bounds its representative by half
the source, uniformly on every detected affine class. -/
theorem native_half_descent_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {steps inverseSteps ternaryDigits n : Nat}
    (covered : nativeHalfDescentCovered steps inverseSteps ternaryDigits n = true) :
    ∃ m, 0 < m ∧ 2 * m ≤ n ∧ label m = label n := by
  let p := 2 ^ (steps + 1) * 3 ^ ternaryDigits
  obtain ⟨m, positive, smaller, same⟩ :=
    native_descent_covered_at_threshold label halve odd halfNativeThreshold
      (fun t => smaller_through_inverse_sound label halve odd t inverseSteps) covered
  change m < p / 2 * (n / p) + (n % p / 2 + 1) at smaller
  have even : 2 * (p / 2) = p := by
    have form : p = 2 * (2 ^ steps * 3 ^ ternaryDigits) := by
      dsimp [p]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ steps) 2, Nat.mul_assoc]
    omega
  have doubled : 2 * m ≤ 2 * (p / 2 * (n / p) + n % p / 2) := by omega
  rw [Nat.mul_add, ← Nat.mul_assoc, even] at doubled
  have bound : p * (n / p) + 2 * (n % p / 2) ≤ n := by
    calc
      _ ≤ p * (n / p) + n % p := Nat.add_le_add_left (by omega) _
      _ = n := by rw [Nat.add_comm, Nat.mod_add_div]
  exact ⟨m, positive, Nat.le_trans doubled bound, same⟩

private def advanceNative (site : AffineBranch) : Nat → Option AffineBranch
  | 0 => some site
  | steps + 1 => do
    let next ← checkedMove site (nativeMove site)
    advanceNative next steps

private def nativeSitesJoin (left right : AffineBranch) : Nat → Bool
  | 0 => decide (left = right)
  | steps + 1 =>
    if left = right then true else
      match checkedMove left (nativeMove left), checkedMove right (nativeMove right) with
      | some next_left, some next_right => nativeSitesJoin next_left next_right steps
      | _, _ => false

private theorem advance_native_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat)
    {site finish : AffineBranch} (steps : Nat) (accepted : advanceNative site steps = some finish) :
    label (affineValue site t) = label (affineValue finish t) := by
  induction steps generalizing site with
  | zero =>
    have same : site = finish := by simpa [advanceNative] using accepted
    rw [same]
  | succ steps ih =>
    cases move : checkedMove site (nativeMove site) with
    | none => simp [advanceNative, move] at accepted
    | some next =>
      have tail : advanceNative next steps = some finish := by simpa [advanceNative, move] using accepted
      exact (native_move_preserves_label label halve odd t move).trans (ih tail)

private theorem native_sites_join_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat)
    {left right : AffineBranch} (steps : Nat) (accepted : nativeSitesJoin left right steps = true) :
    label (affineValue left t) = label (affineValue right t) := by
  induction steps generalizing left right with
  | zero =>
    have same : left = right := by simpa [nativeSitesJoin] using accepted
    rw [same]
  | succ steps ih =>
    by_cases same : left = right
    · rw [same]
    cases move_left : checkedMove left (nativeMove left) with
    | none => cases move_right : checkedMove right (nativeMove right) <;>
        simp [nativeSitesJoin, same, move_left, move_right] at accepted
    | some next_left =>
      cases move_right : checkedMove right (nativeMove right) with
      | none => simp [nativeSitesJoin, same, move_left, move_right] at accepted
      | some next_right =>
        have tail : nativeSitesJoin next_left next_right steps = true := by
          simpa [nativeSitesJoin, same, move_left, move_right] using accepted
        exact (native_move_preserves_label label halve odd t move_left).trans
          ((ih tail).trans (native_move_preserves_label label halve odd t move_right).symm)

/-- Compare the source after its extra clock with its aligned dyadic
quotient, checking both affine orbits uniformly across the residue. -/
def nativeAlignedJoinCovered (shift steps n : Nat) : Bool :=
  let stride := 2 ^ shift
  let period := 2 ^ steps * stride
  let r := n % period
  decide (0 < r / stride) &&
    match advanceNative (period, r) shift with
    | none => false
    | some site => nativeSitesJoin site (2 ^ steps, r / stride) steps

theorem native_aligned_join_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {shift steps n : Nat}
    (covered : nativeAlignedJoinCovered shift steps n = true) :
    0 < n / (2 ^ shift) ∧ label (n / (2 ^ shift)) = label n := by
  let stride := 2 ^ shift
  let period := 2 ^ steps * stride
  let r := n % period
  let t := n / period
  obtain ⟨positive, joined⟩ := Bool.and_eq_true_iff.mp covered
  have good : 0 < r / stride := of_decide_eq_true positive
  have source : affineValue (period, r) t = n := by
    change period * (n / period) + n % period = n
    rw [Nat.add_comm, Nat.mod_add_div]
  have quotient : affineValue (2 ^ steps, r / stride) t = n / stride := by
    rw [← source]
    change 2 ^ steps * t + r / stride = (period * t + r) / stride
    have folded : period * t = stride * (2 ^ steps * t) := by dsimp [period]; ac_rfl
    rw [folded, Nat.mul_add_div (Nat.two_pow_pos shift)]
  refine ⟨by rw [← quotient]; change 0 < 2 ^ steps * t + r / stride; omega, ?_⟩
  change (match advanceNative (period, r) shift with
    | none => false
    | some site => nativeSitesJoin site (2 ^ steps, r / stride) steps) = true at joined
  cases first : advanceNative (period, r) shift with
  | none => simp [first] at joined
  | some site =>
    have meet : nativeSitesJoin site (2 ^ steps, r / stride) steps = true := by simpa [first] using joined
    have same := (advance_native_sound label halve odd t shift first).trans
      (native_sites_join_sound label halve odd t steps meet)
    rw [source, quotient] at same
    exact same.symm

theorem native_aligned_join_examples :
    nativeAlignedJoinCovered 2 8 587 = true ∧ nativeAlignedJoinCovered 4 1 21 = true := by
  decide

/-- A common native site of a cofactor and its triple excludes an
actual directed tripling failure on the whole verified cylinder. -/
def nativeTriplingJoinCovered (steps q : Nat) : Bool :=
  let period := 2 ^ steps
  let r := q % period
  nativeSitesJoin (period, r) (3 * period, 3 * r) steps

theorem native_tripling_join_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {steps q : Nat}
    (covered : nativeTriplingJoinCovered steps q = true) : label q = label (3 * q) := by
  let period := 2 ^ steps
  let r := q % period
  let t := q / period
  have first : affineValue (period, r) t = q := by
    change period * (q / period) + q % period = q
    rw [Nat.add_comm, Nat.mod_add_div]
  have triple : affineValue (3 * period, 3 * r) t = 3 * q := by
    change (3 * period) * t + 3 * r = 3 * q
    rw [Nat.mul_assoc, ← Nat.mul_add]
    exact congrArg (3 * ·) first
  have same := native_sites_join_sound label halve odd t steps covered
  rwa [first, triple] at same

/-- This branch expands after nine shortcuts but the odd inverse of its
ninth site has a smaller slope and intercept. -/
theorem native_inverse_descent_covers_411 : nativeInverseDescentCovered 9 411 = true := by
  decide

/-- This representative needs the longer reverse search within the two
specified clock bounds. -/
theorem native_with_inverse_budget_covers_251 :
    nativeWithInverseBudgetCovered 14 6 251 = true ∧ nativeInverseDescentCovered 14 251 = false := by
  decide

#print axioms native_inverse_descent_covered_sound
#print axioms native_with_inverse_budget_covered_sound
#print axioms native_mixed_descent_covered_sound
#print axioms native_half_descent_covered_sound
#print axioms native_aligned_join_covered_sound
#print axioms native_aligned_join_examples
#print axioms native_tripling_join_covered_sound
#print axioms native_inverse_descent_covers_411

end CollatzResearch
