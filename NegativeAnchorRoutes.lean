import SmallerUnitRoutes

namespace CollatzResearch

-- These ordinary joins were found by comparing the two integer paths
-- from a negative start and its triple, then lifting to positive starts.
private def negativeAnchorRoutes2048 : List SmallerUnitRoute := [
  ⟨2048, 283, "OOHOOOOOOHHIDIIIIDDIDI"⟩,
  ⟨2048, 391, "OOOHOHHHHHODDIIIDDDDDI"⟩,
  ⟨2048, 939, "OOHOHOHOOHHIDDDIDIDIDI"⟩,
  ⟨2048, 1681, "OHOHHOHOOHHIDDDDDIDDII"⟩]

private def negativeAnchorRoutes4096 : List SmallerUnitRoute := [
  ⟨4096, 795, "OOHOOOOOOOHHIDIIIIIDDIDI"⟩,
  ⟨4096, 1575, "OOOHOOHHHHHODDIIDIIDDDDI"⟩,
  ⟨4096, 1927, "OOOHOHHHHOHODDIIIIDDDDDI"⟩,
  ⟨4096, 2233, "OHOOHOHHOOHHIDDDDDIDIDII"⟩,
  ⟨4096, 2991, "OOOOHOHHHHHODDIIIDDDIDDI"⟩,
  ⟨4096, 3851, "OOHOHHOHOOHHIDDDDDIIDIDI"⟩]

private theorem negative_anchor_routes_2048_checked : negativeAnchorRoutes2048.all checkedSmallerUnitRoute = true := by
  decide +kernel

private theorem negative_anchor_routes_4096_checked : negativeAnchorRoutes4096.all checkedSmallerUnitRoute = true := by
  decide +kernel

private def negativeAnchorRoutes : List SmallerUnitRoute := negativeAnchorRoutes2048 ++ negativeAnchorRoutes4096

private theorem negative_anchor_routes_checked : negativeAnchorRoutes.all checkedSmallerUnitRoute = true := by
  simp only [negativeAnchorRoutes, List.all_append, negative_anchor_routes_2048_checked,
    negative_anchor_routes_4096_checked, Bool.and_self]

-- A second construction changes the affine clock at the negative cycle
-- through -17, then translates the certificate to a positive progression.
private theorem charged_negative_anchor_route :
    ∃ word, checkedSmallerUnitRoute ⟨18874368, 18874181, word⟩ = true := by
  have a : checkedComparisonWord (18874368, 18874181) "OHHHOHHOOHHOHDIDDI" =
      some ((1990656, 1990637), []) := by decide +kernel
  have b : checkedComparisonWord (1990656, 1990637) "IDDIDDDIICOHOOOHOO" =
      some ((107495424, 107494361), [(12582912, 12582787)]) := by decide +kernel
  have c : checkedComparisonWord (107495424, 107494361) "OHOOHHHHHHHHOHDIDD" =
      some ((2834352, 2834324), []) := by decide +kernel
  have d : checkedComparisonWord (2834352, 2834324) "DDDDDDIIDIIDDIIII" =
      some ((56623104, 56622543), []) := by decide +kernel
  have joined := checked_comparison_word_append (checked_comparison_word_append a b)
    (checked_comparison_word_append c d)
  refine ⟨_, checked_smaller_unit_route_of_certificate joined ?_⟩
  intro p member
  change p ∈ [(12582912, 12582787)] at member
  simp only [List.mem_singleton] at member
  subst p
  decide

def NegativeAnchorRouteCovered (q : Nat) : Prop :=
  negativeAnchorRoutes.any (fun row => q % row.modulus == row.first) = true ∨ q % 18874368 = 18874181

theorem negative_anchor_route_failure_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat}
    (covered : NegativeAnchorRouteCovered q) (fails : FailedTripling label q) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < q ∧ FailedTripling label p := by
  rcases covered with ordinary | charged
  · obtain ⟨row, member, residue⟩ := List.any_eq_true.mp ordinary
    have checked := List.all_eq_true.mp negative_anchor_routes_checked row member
    exact checked_route_has_smaller_unit label halve shortcutOdd checked (beq_iff_eq.mp residue) fails
  · obtain ⟨word, checked⟩ := charged_negative_anchor_route
    exact checked_route_has_smaller_unit label halve shortcutOdd checked charged fails

end CollatzResearch

#print axioms CollatzResearch.negative_anchor_route_failure_has_smaller_unit
