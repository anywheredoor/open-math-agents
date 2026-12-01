import TriplingBinaryCover

namespace CollatzResearch

private inductive ComparisonMove where
  | ordinary (move : OrbitMove)
  | tripling

private def comparisonMove (symbol : Char) : Option ComparisonMove :=
  match symbol with
  | 'H' => some (.ordinary .half)
  | 'O' => some (.ordinary .odd)
  | 'I' => some (.ordinary .inverseOdd)
  | 'D' => some (.ordinary .double)
  | 'C' => some .tripling
  | _ => none

private def tripleCoefficients (branch : AffineBranch) : AffineBranch :=
  (3 * branch.1, 3 * branch.2)

private def comparisonTrace (start : AffineBranch) : List ComparisonMove →
    Option (AffineBranch × List AffineBranch)
  | [] => some (start, [])
  | .ordinary move :: word => do
    let next ← checkedMove start move
    comparisonTrace next word
  | .tripling :: word => do
    let (finish, charges) ← comparisonTrace (tripleCoefficients start) word
    some (finish, start :: charges)

/-- Interpret a word of ordinary shortcut moves and directed tripling moves,
recording the affine cofactors at the tripling moves. -/
def checkedComparisonWord (start : AffineBranch) (word : String) :
    Option (AffineBranch × List AffineBranch) := do
  let moves ← word.toList.mapM comparisonMove
  comparisonTrace start moves

private theorem comparison_trace_invariant (allowed keep : AffineBranch → Prop)
    (ordinary : ∀ {a b move}, checkedMove a move = some b → keep a → keep b)
    (charged : ∀ {c}, allowed c → keep c → keep (tripleCoefficients c))
    {word : List ComparisonMove} {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : comparisonTrace start word = some (finish, charges))
    (guards : ∀ c ∈ charges, allowed c) (initial : keep start) : keep finish := by
  induction word generalizing start charges finish with
  | nil =>
    simp only [comparisonTrace, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact initial
  | cons move rest ih =>
    cases move with
    | ordinary hop =>
      cases edge : checkedMove start hop with
      | none => simp [comparisonTrace, edge] at accepted
      | some next =>
        have trace : comparisonTrace next rest = some (finish, charges) := by
          simpa [comparisonTrace, edge] using accepted
        exact ih trace guards (ordinary edge initial)
    | tripling =>
      cases trace : comparisonTrace (tripleCoefficients start) rest with
      | none => simp [comparisonTrace, trace] at accepted
      | some result =>
        obtain ⟨next, more⟩ := result
        simp only [comparisonTrace, trace] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        exact ih trace (fun c member => guards c (List.mem_cons_of_mem _ member))
          (charged (guards start List.mem_cons_self) initial)

/-- A checked comparison preserves any invariant closed under ordinary moves
and under tripling at the allowed cofactors. -/
theorem checked_comparison_word_invariant (allowed keep : AffineBranch → Prop)
    (ordinary : ∀ {a b move}, checkedMove a move = some b → keep a → keep b)
    (charged : ∀ {c}, allowed c → keep c → keep (3 * c.1, 3 * c.2))
    {word : String} {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : checkedComparisonWord start word = some (finish, charges))
    (guards : ∀ c ∈ charges, allowed c) (initial : keep start) : keep finish := by
  unfold checkedComparisonWord at accepted
  cases decode : word.toList.mapM comparisonMove with
  | none => simp [decode] at accepted
  | some moves =>
    rw [decode] at accepted
    exact comparison_trace_invariant allowed keep ordinary charged (word := moves) accepted guards initial

private theorem comparison_trace_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {word : List ComparisonMove} {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : comparisonTrace start word = some (finish, charges)) (t : Nat)
    (good : label (affineValue start t) = true) (bad : label (affineValue finish t) = false) :
    ∃ c ∈ charges, FailedTripling label (affineValue c t) := by
  induction word generalizing start charges finish with
  | nil =>
    simp only [comparisonTrace, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    rw [good] at bad
    contradiction
  | cons move rest ih =>
    cases move with
    | ordinary hop =>
      cases checked : checkedMove start hop with
      | none => simp [comparisonTrace, checked] at accepted
      | some next =>
        have trace : comparisonTrace next rest = some (finish, charges) := by
          simpa [comparisonTrace, checked] using accepted
        have edge := checkedPath_sound label halve odd_step (word := [hop])
          (start := start) (finish := next) (by simp [checkedPath, checked]) t
        exact ih trace (edge.symm.trans good) bad
    | tripling =>
      cases trace : comparisonTrace (tripleCoefficients start) rest with
      | none => simp [comparisonTrace, trace] at accepted
      | some result =>
        obtain ⟨next, next_charges⟩ := result
        simp only [comparisonTrace, trace] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        cases color : label (affineValue (tripleCoefficients start) t) with
        | true =>
          obtain ⟨c, member, failure⟩ := ih trace color bad
          exact ⟨c, List.mem_cons_of_mem _ member, failure⟩
        | false =>
          have scale : affineValue (tripleCoefficients start) t = 3 * affineValue start t := by
            simp only [affineValue, tripleCoefficients, Nat.mul_add, Nat.mul_assoc]
          exact ⟨start, List.mem_cons_self, good, by simpa only [scale] using color⟩

theorem checked_comparison_word_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {word : String} {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : checkedComparisonWord start word = some (finish, charges)) (t : Nat)
    (good : label (affineValue start t) = true) (bad : label (affineValue finish t) = false) :
    ∃ c ∈ charges, FailedTripling label (affineValue c t) := by
  unfold checkedComparisonWord at accepted
  cases decode : word.toList.mapM comparisonMove with
  | none => simp [decode] at accepted
  | some moves =>
    rw [decode] at accepted
    exact comparison_trace_failure label halve odd_step (word := moves) accepted t good bad

private def ordinarySymbol : OrbitMove → Char
  | .half => 'H'
  | .odd => 'O'
  | .inverseOdd => 'I'
  | .double => 'D'

private def comparisonSymbol : ComparisonMove → Char
  | .ordinary move => ordinarySymbol move
  | .tripling => 'C'

private theorem decode_comparison_symbols (moves : List ComparisonMove) :
    (moves.map comparisonSymbol).mapM comparisonMove = some moves := by
  induction moves with
  | nil => rfl
  | cons move tail ih =>
    have first : comparisonMove (comparisonSymbol move) = some move := by
      cases move with
      | tripling => rfl
      | ordinary move => cases move <;> rfl
    simp [List.mapM_cons, first, ih]

private theorem comparison_trace_split_skipping {word : List ComparisonMove}
    {start finish : AffineBranch} {charges : List AffineBranch}
    (skip : AffineBranch → Prop) (ordinary_skip : ∀ c, skip c → ∃ path, checkedPath c path = some (tripleCoefficients c))
    (accepted : comparisonTrace start word = some (finish, charges)) :
    (∃ ordinary, checkedPath start ordinary = some finish) ∨
      ∃ c ∈ charges, ¬ skip c ∧ (∃ ordinary, checkedPath start ordinary = some c) ∧
        ∃ tail remaining, comparisonTrace (tripleCoefficients c) tail = some (finish, remaining) ∧ remaining ⊆ charges := by
  classical
  induction word generalizing start charges finish with
  | nil =>
    simp only [comparisonTrace, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact Or.inl ⟨[], rfl⟩
  | cons move rest ih =>
    cases move with
    | ordinary hop =>
      cases edge : checkedMove start hop with
      | none => simp [comparisonTrace, edge] at accepted
      | some next =>
        have trace : comparisonTrace next rest = some (finish, charges) := by
          simpa [comparisonTrace, edge] using accepted
        rcases ih trace with ⟨ordinary, correct⟩ | ⟨c, member, keep, ⟨ordinary, correct⟩, tail, remaining, verified, subset⟩
        · exact Or.inl ⟨hop :: ordinary, by simpa [checkedPath, edge] using correct⟩
        · exact Or.inr ⟨c, member, keep, ⟨hop :: ordinary, by simpa [checkedPath, edge] using correct⟩,
            tail, remaining, verified, subset⟩
    | tripling =>
      cases trace : comparisonTrace (tripleCoefficients start) rest with
      | none => simp [comparisonTrace, trace] at accepted
      | some result =>
        obtain ⟨next, more⟩ := result
        simp only [comparisonTrace, trace] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        by_cases harmless : skip start
        · obtain ⟨bridge, correct_bridge⟩ := ordinary_skip start harmless
          rcases ih trace with ⟨ordinary, correct⟩ | ⟨c, member, keep, ⟨ordinary, correct⟩, tail, remaining, verified, subset⟩
          · exact Or.inl ⟨bridge ++ ordinary, checked_paths_append correct_bridge correct⟩
          · exact Or.inr ⟨c, List.mem_cons_of_mem _ member, keep,
              ⟨bridge ++ ordinary, checked_paths_append correct_bridge correct⟩,
              tail, remaining, verified, fun _ h => List.mem_cons_of_mem _ (subset h)⟩
        · exact Or.inr ⟨start, List.mem_cons_self, harmless, ⟨[], rfl⟩, rest, more, trace,
            fun _ h => List.mem_cons_of_mem _ h⟩

/-- Follow ordinary moves, bypassing the given redundant charges, and return
an ordinary path to the destination or the first remaining charge and its tail. -/
theorem checked_comparison_word_split_skipping {word : String}
    {start finish : AffineBranch} {charges : List AffineBranch}
    (skip : AffineBranch → Prop)
    (ordinary_skip : ∀ c, skip c → ∃ path, checkedPath c path = some (3 * c.1, 3 * c.2))
    (accepted : checkedComparisonWord start word = some (finish, charges)) :
    (∃ ordinary, checkedPath start ordinary = some finish) ∨
      ∃ c ∈ charges, ¬ skip c ∧ (∃ ordinary, checkedPath start ordinary = some c) ∧
        ∃ tail remaining, checkedComparisonWord (3 * c.1, 3 * c.2) tail = some (finish, remaining) ∧
          remaining ⊆ charges := by
  unfold checkedComparisonWord at accepted
  cases decode : word.toList.mapM comparisonMove with
  | none => simp [decode] at accepted
  | some moves =>
    rw [decode] at accepted
    rcases comparison_trace_split_skipping (word := moves) skip ordinary_skip accepted with
      ordinary | ⟨c, member, keep, first, tail, remaining, verified, subset⟩
    · exact Or.inl ordinary
    · refine Or.inr ⟨c, member, keep, first, String.ofList (tail.map comparisonSymbol), remaining, ?_, subset⟩
      unfold checkedComparisonWord
      rw [String.toList_ofList, decode_comparison_symbols]
      exact verified

/-- Skip charges that already have an ordinary affine path to their triples. -/
theorem checked_comparison_word_ordinary_prefix_skipping {word : String}
    {start finish : AffineBranch} {charges : List AffineBranch}
    (skip : AffineBranch → Prop)
    (ordinary_skip : ∀ c, skip c → ∃ path, checkedPath c path = some (3 * c.1, 3 * c.2))
    (accepted : checkedComparisonWord start word = some (finish, charges)) :
    ∃ target, (target = finish ∨ target ∈ charges ∧ ¬ skip target) ∧
      ∃ ordinary, checkedPath start ordinary = some target := by
  rcases checked_comparison_word_split_skipping skip ordinary_skip accepted with
    ordinary | ⟨c, member, keep, first, _, _, _, _⟩
  · exact ⟨finish, Or.inl rfl, ordinary⟩
  · exact ⟨c, Or.inr ⟨member, keep⟩, first⟩

/-- Before the first charge a checked comparison word follows only ordinary
edges. With no charge its ordinary prefix already reaches the destination. -/
theorem checked_comparison_word_ordinary_prefix {word : String}
    {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : checkedComparisonWord start word = some (finish, charges)) :
    ∃ target, (target = finish ∨ target ∈ charges) ∧ ∃ ordinary, checkedPath start ordinary = some target := by
  obtain ⟨target, which, path, correct⟩ := checked_comparison_word_ordinary_prefix_skipping
    (fun _ => False) (by simp) accepted
  exact ⟨target, which.imp id And.left, path, correct⟩

private theorem comparison_trace_ordinary_suffix {word : List ComparisonMove}
    {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : comparisonTrace start word = some (finish, charges)) :
    (∃ path, checkedPath start path = some finish) ∨
      ∃ c ∈ charges, ∃ path, checkedPath (tripleCoefficients c) path = some finish := by
  induction word generalizing start charges finish with
  | nil =>
    have same : start = finish := by simpa [comparisonTrace] using congrArg (Option.map Prod.fst) accepted
    exact Or.inl ⟨[], by simpa [checkedPath] using same⟩
  | cons next rest ih =>
    cases next with
    | ordinary move =>
      cases checked : checkedMove start move with
      | none => simp [comparisonTrace, checked] at accepted
      | some mid =>
        have trace : comparisonTrace mid rest = some (finish, charges) := by
          simpa [comparisonTrace, checked] using accepted
        rcases ih trace with ⟨path, done⟩ | terminal
        · exact Or.inl ⟨move :: path, by simpa [checkedPath, checked] using done⟩
        · exact Or.inr terminal
    | tripling =>
      cases trace : comparisonTrace (tripleCoefficients start) rest with
      | none => simp [comparisonTrace, trace] at accepted
      | some result =>
        obtain ⟨mid, remaining⟩ := result
        simp only [comparisonTrace, trace] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        rcases ih trace with ⟨path, done⟩ | ⟨c, member, path, done⟩
        · exact Or.inr ⟨start, List.mem_cons_self, path, done⟩
        · exact Or.inr ⟨c, List.mem_cons_of_mem _ member, path, done⟩

/-- An ordinary tail reaches the endpoint from the triple of the last charge. -/
theorem checked_comparison_word_ordinary_suffix {word : String}
    {start finish : AffineBranch} {charges : List AffineBranch}
    (accepted : checkedComparisonWord start word = some (finish, charges)) :
    (∃ path, checkedPath start path = some finish) ∨
      ∃ c ∈ charges, ∃ path, checkedPath (3 * c.1, 3 * c.2) path = some finish := by
  unfold checkedComparisonWord at accepted
  cases decoded : word.toList.mapM comparisonMove with
  | none => simp [decoded] at accepted
  | some moves =>
    rw [decoded] at accepted
    exact comparison_trace_ordinary_suffix (word := moves) accepted

private theorem decode_ordinary_symbols (moves : List OrbitMove) :
    (moves.map ordinarySymbol).mapM comparisonMove = some (moves.map ComparisonMove.ordinary) := by
  induction moves with
  | nil => rfl
  | cons move tail ih =>
    have first : comparisonMove (ordinarySymbol move) = some (.ordinary move) := by cases move <;> rfl
    simp [List.mapM_cons, first, ih]

private theorem comparison_trace_ordinary_append {start target : AffineBranch} {moves : List OrbitMove}
    (accepted : checkedPath start moves = some target) (tail : List ComparisonMove) :
    comparisonTrace start (moves.map ComparisonMove.ordinary ++ tail) = comparisonTrace target tail := by
  induction moves generalizing start with
  | nil =>
    have same : start = target := by simpa only [checkedPath, Option.some.injEq] using accepted
    simp only [List.map_nil, List.nil_append, same]
  | cons move rest ih =>
    cases checked : checkedMove start move with
    | none => simp [checkedPath, checked] at accepted
    | some next =>
      have remaining : checkedPath next rest = some target := by simpa [checkedPath, checked] using accepted
      simpa [comparisonTrace, checked] using ih remaining

/-- Join two checked ordinary paths with one directed tripling charge. -/
theorem checked_comparison_word_of_two_paths {start charge finish : AffineBranch} {before after : List OrbitMove}
    (first : checkedPath start before = some charge)
    (last : checkedPath (3 * charge.1, 3 * charge.2) after = some finish) :
    ∃ word, checkedComparisonWord start word = some (finish, [charge]) := by
  refine ⟨String.ofList (before.map ordinarySymbol ++ 'C' :: after.map ordinarySymbol), ?_⟩
  have decode : ((before.map ordinarySymbol) ++ 'C' :: after.map ordinarySymbol).mapM comparisonMove =
      some (before.map ComparisonMove.ordinary ++ .tripling :: after.map ComparisonMove.ordinary) := by
    rw [List.mapM_append, List.mapM_cons, decode_ordinary_symbols, decode_ordinary_symbols]
    rfl
  unfold checkedComparisonWord
  rw [String.toList_ofList, decode]
  change comparisonTrace start (before.map ComparisonMove.ordinary ++ .tripling ::
    after.map ComparisonMove.ordinary) = _
  rw [comparison_trace_ordinary_append first]
  have tail := comparison_trace_ordinary_append last []
  simp only [comparisonTrace, tripleCoefficients, List.append_nil] at tail ⊢
  rw [tail]
  rfl

private theorem comparison_trace_append {first last : List ComparisonMove}
    {source middle finish : AffineBranch} {firstCharges lastCharges : List AffineBranch}
    (left : comparisonTrace source first = some (middle, firstCharges))
    (right : comparisonTrace middle last = some (finish, lastCharges)) :
    comparisonTrace source (first ++ last) = some (finish, firstCharges ++ lastCharges) := by
  induction first generalizing source firstCharges with
  | nil =>
    simp only [comparisonTrace, Option.some.injEq, Prod.mk.injEq] at left
    obtain ⟨rfl, rfl⟩ := left
    simpa only [List.nil_append] using right
  | cons move more ih =>
    cases move with
    | ordinary hop =>
      cases checked : checkedMove source hop with
      | none => simp [comparisonTrace, checked] at left
      | some next =>
        have accepted : comparisonTrace next more = some (middle, firstCharges) := by
          simpa [comparisonTrace, checked] using left
        simpa [comparisonTrace, checked] using ih accepted
    | tripling =>
      cases checked : comparisonTrace (tripleCoefficients source) more with
      | none => simp [comparisonTrace, checked] at left
      | some result =>
        obtain ⟨next, charges⟩ := result
        simp only [comparisonTrace, checked] at left
        obtain ⟨rfl, rfl⟩ := left
        have accepted := ih checked
        simp [comparisonTrace, accepted]

theorem checked_comparison_word_append {first last : String}
    {source middle finish : AffineBranch} {firstCharges lastCharges : List AffineBranch}
    (left : checkedComparisonWord source first = some (middle, firstCharges))
    (right : checkedComparisonWord middle last = some (finish, lastCharges)) :
    checkedComparisonWord source (first ++ last) = some (finish, firstCharges ++ lastCharges) := by
  unfold checkedComparisonWord at left right ⊢
  cases firstParse : first.toList.mapM comparisonMove with
  | none => simp [firstParse] at left
  | some before =>
    cases lastParse : last.toList.mapM comparisonMove with
    | none => simp [lastParse] at right
    | some after =>
      simp only [firstParse, lastParse] at left right
      simpa [String.toList_append, List.mapM_append, firstParse, lastParse] using
        comparison_trace_append (first := before) (last := after) left right

private theorem checked_comparison_word_of_ordinary {source target : AffineBranch} {path : List OrbitMove}
    (correct : checkedPath source path = some target) :
    ∃ word, checkedComparisonWord source word = some (target, []) := by
  refine ⟨String.ofList (path.map ordinarySymbol), ?_⟩
  unfold checkedComparisonWord
  rw [String.toList_ofList, decode_ordinary_symbols]
  change comparisonTrace source (path.map ComparisonMove.ordinary) = some (target, [])
  have trace := comparison_trace_ordinary_append correct []
  simpa only [List.append_nil, comparisonTrace] using trace

/-- Change a comparison word's endpoints using ordinary paths, keeping its charges. -/
theorem checked_comparison_word_rebase {source left right target : AffineBranch}
    {word : String} {charges : List AffineBranch} {before after : List OrbitMove}
    (first : checkedPath source before = some left)
    (middle : checkedComparisonWord left word = some (right, charges))
    (last : checkedPath right after = some target) :
    ∃ revised, checkedComparisonWord source revised = some (target, charges) := by
  obtain ⟨pre, pre_ok⟩ := checked_comparison_word_of_ordinary first
  obtain ⟨post, post_ok⟩ := checked_comparison_word_of_ordinary last
  refine ⟨(pre ++ word) ++ post, ?_⟩
  simpa only [List.nil_append, List.append_nil] using
    checked_comparison_word_append (checked_comparison_word_append pre_ok middle) post_ok

private structure UnitReplacement where
  modulus : Nat
  first : Nat
  word : String

private def replacementTrace (r : UnitReplacement) : Option (AffineBranch × List AffineBranch) :=
  checkedComparisonWord (r.modulus, r.first) r.word

private def checkedOffset (r : UnitReplacement) (c : AffineBranch) : Prop :=
  (2 * c.1 = 3 * r.modulus ∧ 2 * c.2 = 3 * r.first + 1) ∨
    (3 * c.1) % r.modulus = 0 ∧
      ∃ v ∈ ([1, 5, 7] : List Nat), 3 * c.2 = (3 * c.1 / r.modulus) * r.first + 3 * v

private instance (r : UnitReplacement) (c : AffineBranch) : Decidable (checkedOffset r c) := by
  unfold checkedOffset
  infer_instance

private def checkedCoefficient (r : UnitReplacement) (charge : AffineBranch) : Bool :=
  decide (charge.1 % 6 = 0 ∧ (charge.2 % 6 = 1 ∨ charge.2 % 6 = 5) ∧
    charge.1 ≤ 65 * r.modulus ∧ charge.2 ≤ 65 * r.first ∧ checkedOffset r charge ∧ 0 < charge.1)

/-- The four ternary congruences preserved by the unit replacement words. -/
def UnitReplacementResidue (m u : Nat) : Prop :=
  u ≡ 1 [MOD m] ∨ u ≡ 5 [MOD m] ∨ u ≡ 7 [MOD m] ∨ 2 * u ≡ 1 [MOD m]

private theorem checked_offset_sound {row : UnitReplacement} {c : AffineBranch} {q t : Nat}
    (fit : q = affineValue (row.modulus, row.first) t) (checked : checkedOffset row c)
    (r : Nat) (multiple : 3 ^ (r + 1) ∣ q) : UnitReplacementResidue (3 ^ r) (affineValue c t) := by
  rcases checked with ⟨slope, intercept⟩ | ⟨zero, v, member, intercept⟩
  · have linear : 2 * affineValue c t = 3 * q + 1 := by
      rw [fit]
      simp only [affineValue, Nat.mul_add, ← Nat.mul_assoc, slope, intercept, Nat.add_assoc]
    have q_small : q ≡ 0 [MOD 3 ^ r] := Nat.modEq_zero_iff_dvd.mpr
      ((pow_dvd_pow 3 (Nat.le_succ r)).trans multiple)
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [linear]
    simpa only [Nat.mul_zero, zero_add] using (q_small.mul_left 3).add_right 1
  · let a := 3 * c.1 / row.modulus
    change 3 * c.2 = a * row.first + 3 * v at intercept
    have slope : 3 * c.1 = a * row.modulus := by
      have div := Nat.mod_add_div (3 * c.1) row.modulus
      simp only [zero, zero_add] at div
      simpa only [a, Nat.mul_comm] using div.symm
    have linear : 3 * affineValue c t = a * q + 3 * v := by
      rw [fit]
      simp only [affineValue, Nat.mul_add, ← Nat.mul_assoc, slope, intercept, Nat.add_assoc]
    have large : q ≡ 0 [MOD 3 ^ (r + 1)] := Nat.modEq_zero_iff_dvd.mpr multiple
    have scaled : 3 * affineValue c t ≡ 3 * v [MOD 3 ^ (r + 1)] := by
      rw [linear]
      simpa only [Nat.mul_zero, zero_add] using (large.mul_left a).add_right (3 * v)
    rw [pow_succ'] at scaled
    have residue : affineValue c t ≡ v [MOD 3 ^ r] := Nat.ModEq.mul_left_cancel' (by decide) scaled
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact Or.inl residue
    · exact Or.inr (Or.inl residue)
    · exact Or.inr (Or.inr (Or.inl residue))

private def checkedReplacement (r : UnitReplacement) : Bool :=
  match replacementTrace r with
  | none => false
  | some (endpoint, charges) => decide (r.modulus ∣ 144 ∧ endpoint = (3 * r.modulus, 3 * r.first)) &&
    charges.all (checkedCoefficient r)

-- Section 6 of rStation Paper 232 supplies these six replacements.
private def unitReplacements : List UnitReplacement := [
  ⟨12, 9, "ODDICOCOHHIIICOHHII"⟩,
  ⟨48, 15, "OCOHHIDDI"⟩,
  ⟨48, 39, "ODDICOOOHHIDIIDICOCOOHHIDICOOHHIDIDIDIIICOHHHHHHI"⟩,
  ⟨72, 3, "ODDIDICOOHHOHHIDI"⟩,
  ⟨72, 27, "ODDIDICOOHHOHHIDI"⟩,
  ⟨72, 51, "ODDIDDDICOOOOHHIDIIICOHHHHOHHIDI"⟩]

private theorem unit_replacements_checked : ∀ r ∈ unitReplacements, checkedReplacement r = true := by
  decide

private theorem unit_replacements_cover_nonunits : ∀ v : Fin 144, v.val % 6 = 3 →
    ∃ r ∈ unitReplacements, v.val % r.modulus = r.first := by
  decide

private def unitFailureTemplates : List (AffineBranch × AffineBranch) :=
  ((1, 0), (1, 0)) :: unitReplacements.flatMap fun row =>
    (replacementTrace row).toList.flatMap fun (_, charges) =>
      charges.map fun charge => ((row.modulus, row.first), charge)

private theorem failed_tripling_has_unit_failure_via_template (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} (positive : 0 < q) (odd : q % 2 = 1) (fails : FailedTripling label q) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ≤ 65 * q ∧ FailedTripling label u ∧
      (∀ r, 3 ^ (r + 1) ∣ q → UnitReplacementResidue (3 ^ r) u) ∧
      ∃ pair ∈ unitFailureTemplates, 0 < pair.2.1 ∧
        ∃ t, q = affineValue pair.1 t ∧ u = affineValue pair.2 t := by
  by_cases nonunit : q % 3 = 0
  · have residue : (q % 144) % 6 = 3 := by
      rw [Nat.mod_mod_of_dvd q (by decide : 6 ∣ 144)]
      omega
    obtain ⟨r, member, row_residue⟩ := unit_replacements_cover_nonunits
      ⟨q % 144, Nat.mod_lt _ (by decide)⟩ residue
    have certified := unit_replacements_checked r member
    cases trace : replacementTrace r with
    | none => simp [checkedReplacement, trace] at certified
    | some result =>
      obtain ⟨endpoint, charges⟩ := result
      have valid : (r.modulus ∣ 144 ∧ endpoint = (3 * r.modulus, 3 * r.first)) ∧
          ∀ c ∈ charges, checkedCoefficient r c = true := by
        simpa only [checkedReplacement, trace, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using certified
      have base_residue : q % r.modulus = r.first := by
        change (q % 144) % r.modulus = r.first at row_residue
        rwa [Nat.mod_mod_of_dvd q valid.1.1] at row_residue
      let t := q / r.modulus
      have fit : q = affineValue (r.modulus, r.first) t := by
        have division := Nat.mod_add_div q r.modulus
        rw [base_residue] at division
        simpa only [affineValue, t, Nat.add_comm] using division.symm
      have finish : affineValue endpoint t = 3 * q := by
        rw [valid.1.2, fit]
        simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
      have good : label (affineValue (r.modulus, r.first) t) = true := by simpa only [← fit] using fails.1
      have bad : label (affineValue endpoint t) = false := by simpa only [finish] using fails.2
      obtain ⟨c, occurs, failure⟩ := checked_comparison_word_failure label halve odd_step
        (show checkedComparisonWord (r.modulus, r.first) r.word = some (endpoint, charges) from trace) t good bad
      have bound : c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧
          c.1 ≤ 65 * r.modulus ∧ c.2 ≤ 65 * r.first ∧ checkedOffset r c ∧ 0 < c.1 := by
        simpa only [checkedCoefficient, decide_eq_true_eq] using valid.2 c occurs
      obtain ⟨slope, unit, slope_bound, const_bound, offset, slope_positive⟩ := bound
      let u := affineValue c t
      have unit_residue : u % 6 = c.2 % 6 := by
        dsimp [u, affineValue]
        rw [Nat.add_mod, Nat.mul_mod, slope, Nat.zero_mul, Nat.zero_add, Nat.mod_mod]
      have weight : u ≤ 65 * q := by
        have left := Nat.mul_le_mul_right t slope_bound
        have sum := Nat.add_le_add left const_bound
        simpa only [u, affineValue, fit, Nat.mul_add, Nat.mul_assoc] using sum
      refine ⟨u, by omega, by omega, by omega, weight, failure, checked_offset_sound fit offset,
        ((r.modulus, r.first), c), ?_, slope_positive, t, fit, rfl⟩
      right
      apply List.mem_flatMap.mpr
      refine ⟨r, member, ?_⟩
      rw [trace]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.mem_map.mpr ⟨c, occurs, rfl⟩
  · refine ⟨q, positive, odd, nonunit, by omega, fails, ?_, ((1, 0), (1, 0)), ?_, by decide,
      q, by simp [affineValue], by simp [affineValue]⟩
    · intro r multiple
      have three : 3 ∣ q := (pow_dvd_pow 3 (show 1 ≤ r + 1 by omega)).trans multiple
      omega
    · exact List.mem_cons_self

/-- One finite list of affine templates suffices to select a positive odd unit
failure of bounded size for every positive odd failure. -/
theorem finite_affine_unit_failure_transfers : ∃ templates : List (AffineBranch × AffineBranch),
    ∀ (label : Nat → Bool), (∀ n, label (2 * n) = label n) →
    (∀ n, label (2 * n + 1) = label (3 * n + 2)) →
    ∀ q, 0 < q → q % 2 = 1 → FailedTripling label q →
      ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ≤ 65 * q ∧ FailedTripling label u ∧
        ∃ pair ∈ templates, 0 < pair.2.1 ∧
          ∃ t, q = affineValue pair.1 t ∧ u = affineValue pair.2 t := by
  refine ⟨unitFailureTemplates, ?_⟩
  intro label halve odd_step q positive odd fails
  obtain ⟨u, up, uo, unit, weight, failure, _, template⟩ :=
    failed_tripling_has_unit_failure_via_template label halve odd_step positive odd fails
  exact ⟨u, up, uo, unit, weight, failure, template⟩

/-- The unit replacement words turn every failed comparison into a failed
comparison at an odd cofactor prime to three, with a bounded size loss. -/
theorem failed_tripling_has_unit_failure_with_residue (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} (positive : 0 < q) (odd : q % 2 = 1) (fails : FailedTripling label q) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ≤ 65 * q ∧ FailedTripling label u ∧
      ∀ r, 3 ^ (r + 1) ∣ q → UnitReplacementResidue (3 ^ r) u := by
  obtain ⟨u, up, uo, unit, weight, failure, residue, _⟩ :=
    failed_tripling_has_unit_failure_via_template label halve odd_step positive odd fails
  exact ⟨u, up, uo, unit, weight, failure, residue⟩

theorem failed_tripling_has_unit_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} (positive : 0 < q) (odd : q % 2 = 1) (fails : FailedTripling label q) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ≤ 65 * q ∧ FailedTripling label u := by
  obtain ⟨u, up, uo, unit, weight, failure, _⟩ :=
    failed_tripling_has_unit_failure_with_residue label halve odd_step positive odd fails
  exact ⟨u, up, uo, unit, weight, failure⟩

end CollatzResearch

#print axioms CollatzResearch.failed_tripling_has_unit_failure
#print axioms CollatzResearch.failed_tripling_has_unit_failure_with_residue
#print axioms CollatzResearch.finite_affine_unit_failure_transfers
