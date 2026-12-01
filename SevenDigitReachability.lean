import AffineReverseEnumeration
import AffineDescentObstruction

namespace CollatzResearch

private def sevenDigitCofactor (c : AffineBranch) : Prop :=
  0 < c.1 ∧ c.1 % 6 = 0 ∧ c.2 % 2 = 1 ∧ c.2 % 3 ≠ 0 ∧ c.1 ≤ 17496

private def cofactorOfShift (branch : AffineBranch) : Option AffineBranch :=
  if branch.1 % 6 = 0 ∧ branch.1 ≤ 17496 ∧ branch.2 % 2 = 0 ∧ branch.2 % 3 ≠ 1 then
    some (branch.1, branch.2 - 1)
  else none

private def candidateCofactors (base : AffineBranch) : List AffineBranch :=
  (List.range 13).flatMap fun s => (List.range 13).flatMap fun h =>
    if 0 < s ∧ s + h ≤ 12 ∧ base.1 % (3 ^ (s + 1)) = 0 ∧
        base.1 * 2 ^ (s + h) ≤ 17496 * 3 ^ s then
      (reverseShiftBranches (base.1, base.2 + 1) 12 s h).filterMap cofactorOfShift
    else []

private theorem odd_three_power (i : Nat) : (3 : Nat) ^ i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; omega

private theorem even_start_has_odd_step {x y s h : Nat} (trace : AffineShiftSteps x y s h)
    (even : x % 2 = 0) (nonempty : 0 < s + h) : 0 < s := by
  cases trace with
  | done => omega
  | odd => omega
  | half step _ => omega

private theorem candidate_cofactor_complete {base c : AffineBranch} {t j : Nat}
    (slope : base.1 = 3 ^ j) (allowed : sevenDigitCofactor c)
    (normal : AffineNormalizes c (affineSubstitute base 1 t)) :
    ∃ p ∈ candidateCofactors base, c = affineSubstitute p 1 t := by
  obtain ⟨positive, sixth, odd, unit, bound⟩ := allowed
  have endpoint : (affineSubstitute base 1 t).1 = 3 ^ j := by simpa [affineSubstitute] using slope
  obtain ⟨i, s, d, clock, dp, total, form, _, _⟩ := unit_slope_decomposition positive (by omega) normal endpoint
  have ip : 0 < i := by
    by_contra absent
    have iz : i = 0 := by omega
    have parity := odd_three_power d
    rw [iz, pow_zero, Nat.one_mul] at form
    omega
  have imax : i ≤ 12 := by
    by_contra large
    have a : (2 : Nat) ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have b : (3 : Nat) ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) dp
    have low := Nat.mul_le_mul a b
    rw [← form] at low
    change 24576 ≤ c.1 at low
    omega
  have counted := affine_normalization_counted_trace normal form (by rw [total]; exact endpoint)
  have sp := even_start_has_odd_step counted (by omega) (by omega)
  have seed : affineValue (base.1, base.2 + 1) t = (affineSubstitute base 1 t).2 + 1 := by
    simp [affineValue, affineSubstitute, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have factors : 3 ^ (s + 1) ∣ base.1 := by
    rw [slope]
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨p, member, value, pp, _⟩ := reverse_shift_branches_complete counted seed (by omega)
    (fuel := 12) (r := 1) (by omega) factors
  have relation := reverse_shift_branch_slope member
  have pslope : p.1 = c.1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := s))
    rw [relation, slope, form, ← total, pow_add, show s + (i - s) = i by omega]
    rw [Nat.mul_comm (3 ^ s * 3 ^ d) (2 ^ i), Nat.mul_comm (3 ^ s) (3 ^ d), Nat.mul_assoc]
  have even_p : p.2 % 2 = 0 := by
    have a : p.1 % 2 = 0 := by omega
    have v : affineValue p t % 2 = p.2 % 2 := by simp [affineValue, Nat.add_mod, Nat.mul_mod, a]
    omega
  have unit_p : p.2 % 3 ≠ 1 := by
    have a : p.1 % 3 = 0 := by omega
    have v : affineValue p t % 3 = p.2 % 3 := by simp [affineValue, Nat.add_mod, Nat.mul_mod, a]
    omega
  have guard : p.1 % 6 = 0 ∧ p.1 ≤ 17496 ∧ p.2 % 2 = 0 ∧ p.2 % 3 ≠ 1 := by
    exact ⟨by omega, by omega, even_p, unit_p⟩
  refine ⟨(p.1, p.2 - 1), ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨s, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨i - s, List.mem_range.mpr (by omega), ?_⟩
    have budget : base.1 * 2 ^ (s + (i - s)) ≤ 17496 * 3 ^ s := by
      rw [← relation, pslope]
      exact Nat.mul_le_mul_right _ bound
    rw [if_pos (show 0 < s ∧ s + (i - s) ≤ 12 ∧ base.1 % (3 ^ (s + 1)) = 0 ∧
        base.1 * 2 ^ (s + (i - s)) ≤ 17496 * 3 ^ s from
        ⟨sp, by omega, Nat.mod_eq_zero_of_dvd factors, budget⟩)]
    exact List.mem_filterMap.mpr ⟨p, member, by simp [cofactorOfShift, guard]⟩
  · apply Prod.ext
    · simpa [affineSubstitute] using pslope.symm
    · change c.2 = p.1 * t + (p.2 - 1)
      change p.1 * t + p.2 = c.2 + 1 at value
      omega

private def boundedNormalForm (branch : AffineBranch) : Nat → Option AffineBranch
  | 0 => if branch.1 % 2 = 1 then some branch else none
  | fuel + 1 =>
    if branch.1 % 2 = 1 then some branch else
      (affineForward branch).bind fun next => boundedNormalForm next fuel

private theorem bounded_normal_form_sound {start finish : AffineBranch} {fuel : Nat}
    (computed : boundedNormalForm start fuel = some finish) : AffineNormalizes start finish := by
  induction fuel generalizing start with
  | zero =>
    by_cases odd : start.1 % 2 = 1
    · have same : start = finish := by simpa [boundedNormalForm, odd] using computed
      subst finish
      exact .done odd
    · simp [boundedNormalForm, odd] at computed
  | succ fuel ih =>
    by_cases odd : start.1 % 2 = 1
    · have same : start = finish := by simpa [boundedNormalForm, odd] using computed
      subst finish
      exact .done odd
    · cases edge : affineForward start with
      | none => simp [boundedNormalForm, odd, edge] at computed
      | some next =>
        have later : boundedNormalForm next fuel = some finish := by
          simpa [boundedNormalForm, odd, edge] using computed
        exact .step edge (ih later)

private theorem affine_normalizes_translate {start finish : AffineBranch}
    (normal : AffineNormalizes start finish) (t : Nat) :
    AffineNormalizes (affineSubstitute start 1 t) (affineSubstitute finish 1 t) := by
  induction normal with
  | done odd => exact .done (by simpa [affineSubstitute] using odd)
  | @step start next finish edge _ ih =>
    let move : OrbitMove := if start.2 % 2 = 0 then .half else .odd
    have path : checkedPath start [move] = some next := by
      simpa [checkedPath, move, affineForward] using edge
    exact (affine_normalizes_along_path (checked_path_substitute path 1 t)).mpr ih

private def tripleBranch (branch : AffineBranch) : AffineBranch := (3 * branch.1, 3 * branch.2)

private def cofactorRowClosed (nodes : List AffineBranch) (node : AffineBranch) : Bool :=
  (candidateCofactors node).all fun cofactor =>
    match boundedNormalForm (tripleBranch cofactor) 12 with
    | some next => decide (next ∈ nodes)
    | none => false

private def cofactorClosed (nodes : List AffineBranch) : Bool :=
  nodes.all (cofactorRowClosed nodes)

private theorem normalized_comparison_stays_in {nodes : List AffineBranch} {base target rank : AffineBranch}
    {t : Nat} (slopes : ∀ a ∈ nodes, ∃ j, a.1 = 3 ^ j) (closed : cofactorClosed nodes = true)
    (initial : base ∈ nodes) (rankSlope : rank.1 = 17496)
    (targetOdd : (affineSubstitute target 1 t).1 % 2 = 1)
    (word : HasRankedUnitComparison rank (affineSubstitute base 1 t) (affineSubstitute target 1 t)) :
    target ∈ nodes := by
  obtain ⟨steps, charges, guards, accepted⟩ := word
  let keep (a : AffineBranch) := ∃ n ∈ nodes, AffineNormalizes a (affineSubstitute n 1 t)
  have ordinary {a b move} (edge : checkedMove a move = some b) (source : keep a) : keep b := by
    obtain ⟨n, member, normal⟩ := source
    exact ⟨n, member, (affine_normalizes_along_move edge).mp normal⟩
  have charged {c} (allowed : sevenDigitCofactor c) (source : keep c) : keep (3 * c.1, 3 * c.2) := by
    obtain ⟨n, member, normal⟩ := source
    obtain ⟨j, jp⟩ := slopes n member
    obtain ⟨a, candidate, ha⟩ := candidate_cofactor_complete jp allowed normal
    subst c
    have record := List.all_eq_true.mp (List.all_eq_true.mp closed n member) a candidate
    cases hc : boundedNormalForm (tripleBranch a) 12 with
    | none => simp [hc] at record
    | some y =>
      have yn : y ∈ nodes := by simpa [hc] using record
      refine ⟨y, yn, ?_⟩
      rw [← affine_substitute_triple]
      exact affine_normalizes_translate (bounded_normal_form_sound hc) t
  obtain ⟨j, jp⟩ := slopes base initial
  have init : keep (affineSubstitute base 1 t) :=
    ⟨base, initial, .done (by simpa [affineSubstitute, jp] using odd_three_power j)⟩
  have allowed : ∀ c ∈ charges, sevenDigitCofactor c := by
    intro c member
    obtain ⟨positive, sixth, unit, bound, _⟩ := guards c member
    exact ⟨positive, sixth, by omega, by omega, rankSlope ▸ bound⟩
  obtain ⟨n, member, normal⟩ := checked_comparison_word_invariant sevenDigitCofactor keep
    ordinary charged accepted allowed init
  have same := affine_normal_form_unique normal (.done targetOdd)
  have slopes_eq := congrArg Prod.fst same
  have intercept_eq := congrArg Prod.snd same
  simp only [affineSubstitute, Nat.mul_one] at slopes_eq intercept_eq
  rw [slopes_eq] at intercept_eq
  have nt : n = target := Prod.ext slopes_eq (by omega)
  exact nt ▸ member

private def firstNodes : List AffineBranch :=
  [(2187, 1348), (2187, 1349), (6561, 4042), (6561, 4043), (6561, 4046),
   (19683, 12125), (19683, 12127), (19683, 12128), (59049, 36373), (59049, 36374),
   (59049, 36377), (59049, 36379), (59049, 36382), (59049, 36386), (59049, 36389),
   (177147, 109160), (177147, 109187), (177147, 109228), (177147, 109241)]

private def secondNodes : List AffineBranch :=
  firstNodes.map fun p => (p.1, p.2 + p.1 / 3)

private theorem first_nodes_closed : cofactorClosed firstNodes = true := by
  simp only [cofactorClosed, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, firstNodes]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem second_nodes_closed : cofactorClosed secondNodes = true := by
  simp only [cofactorClosed, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, secondNodes,
    firstNodes, List.map_cons, List.map_nil]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem seven_digit_nodes_have_power_slopes {a : AffineBranch}
    (member : a ∈ firstNodes ∨ a ∈ secondNodes) : ∃ j, a.1 = 3 ^ j := by
  have check : (firstNodes ++ secondNodes).all (fun n => decide (n.1 ∈ [3 ^ 7, 3 ^ 8, 3 ^ 9, 3 ^ 10, 3 ^ 11])) = true := by decide
  have here := of_decide_eq_true (List.all_eq_true.mp check a (List.mem_append.mpr member))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with h | h | h | h | h
  · exact ⟨7, h⟩
  · exact ⟨8, h⟩
  · exact ⟨9, h⟩
  · exact ⟨10, h⟩
  · exact ⟨11, h⟩

/-- The two seven-digit terminal classes are separated from their targets
even when the intercept restriction is omitted from the closure check. -/
theorem seven_digit_ninefold_avoids_two_terminal_classes (t z : Nat) (hz : z = 2187 * t + 1349 ∨ z = 2187 * t + 2078) :
    ¬ HasRankedUnitComparison (17496, 8 * z - 9) (2187, z) (19683, 9 * z - 10) := by
  intro h
  rcases hz with rfl | rfl
  · have left : (2187, 2187 * t + 1349) = affineSubstitute (2187, 1349) 1 t := rfl
    have right : (19683, 9 * (2187 * t + 1349) - 10) = affineSubstitute (19683, 12131) 1 t := by
      exact Prod.ext rfl (by change 9 * (2187 * t + 1349) - 10 = 19683 * t + 12131; omega)
    rw [left, right] at h
    have member := normalized_comparison_stays_in (fun a mem => seven_digit_nodes_have_power_slopes (Or.inl mem))
      first_nodes_closed (by decide) rfl (by exact (by decide : 19683 % 2 = 1)) h
    exact (by decide : (19683, 12131) ∉ firstNodes) member
  · have left : (2187, 2187 * t + 2078) = affineSubstitute (2187, 2078) 1 t := rfl
    have right : (19683, 9 * (2187 * t + 2078) - 10) = affineSubstitute (19683, 18692) 1 t := by
      exact Prod.ext rfl (by change 9 * (2187 * t + 2078) - 10 = 19683 * t + 18692; omega)
    rw [left, right] at h
    have member := normalized_comparison_stays_in (fun a mem => seven_digit_nodes_have_power_slopes (Or.inr mem))
      second_nodes_closed (by decide) rfl (by exact (by decide : 19683 % 2 = 1)) h
    exact (by decide : (19683, 18692) ∉ secondNodes) member

end CollatzResearch

#print axioms CollatzResearch.seven_digit_ninefold_avoids_two_terminal_classes
