import RecoveredMixed1063
import ShiftedMixedUnitRoutes

namespace CollatzResearch

private def refinedUnitRouteBlock1 : List SmallerUnitRoute := [
  ⟨52488, 167, "OOOIIIDDIDIIIIDIICOHOHHOOHHHOHHHDDDIDICOOHHOODDI"⟩,
  ⟨52488, 1807, "OOOIIDDIIDIIIIDIICOHOHHOOHHOOHHHDICOODDI"⟩]

private theorem refined_unit_route_block1_checked :
    refinedUnitRouteBlock1.all checkedSmallerUnitRoute = true := by
  decide

private def refinedUnitRouteBlock2 : List SmallerUnitRoute := [
  ⟨52488, 4135, "OOOIIIDIDDIDIIIIICOHHOOHHHOHOOOHDIIICOHHHDICOODDI"⟩,
  ⟨52488, 5647, "OOOIIDDIIIDIIDIIICOHHHHOOOOHHOOHDIIICOHHHDICOODDI"⟩]

private theorem refined_unit_route_block2_checked :
    refinedUnitRouteBlock2.all checkedSmallerUnitRoute = true := by
  decide

private def refinedUnitRouteBlock3 : List SmallerUnitRoute := [
  ⟨52488, 7159, "OOOIIDDIIIDIDIIIICOHHOHHHHOOHHHOIDICOOHDICOODDI"⟩,
  ⟨52488, 11183, "OOOIIIDDIDIIIDIIICOHHHHOHOHOHOOHDIIDIDIDIDDICOOOHOHHOHHOODDI"⟩]

private theorem refined_unit_route_block3_checked :
    refinedUnitRouteBlock3.all checkedSmallerUnitRoute = true := by
  decide

private def refinedUnitRouteBlock4 : List SmallerUnitRoute := [
  ⟨52488, 12695, "OOOIIIDDIDIIDIIIICOHHOHHOOOHHHHHDDDIDICOOHHOODDI"⟩,
  ⟨52488, 12823, "OOOIIDDIIDIIIDIIICOHHHHOHOHHHOOHDIIDDDIDICOOHHOOHHHDICOODDI"⟩]

private theorem refined_unit_route_block4_checked :
    refinedUnitRouteBlock4.all checkedSmallerUnitRoute = true := by
  decide

private def refinedUnitRouteBlock5 : List SmallerUnitRoute := [
  ⟨52488, 13327, "OOOIIIDDDIDIIIIIICOHHOOOHHHOOHHHDICOODDI"⟩,
  ⟨52488, 14335, "OOOIIDDIIDIIDIIIICOHHOHHOOOOOHOHDIDIIIIIDDIICOHOOHOOHOHHODDI"⟩]

private theorem refined_unit_route_block5_checked :
    refinedUnitRouteBlock5.all checkedSmallerUnitRoute = true := by
  decide

private def refinedUnitRouteBlock6 : List SmallerUnitRoute := [
  ⟨52488, 15319, "OOOIIIDIDIIICOHHHHHHOOIDDDDIDIIICOHHHHHOOOOIIIIDICOOHOOHDIIDIDDIDIIIDICOOHOOOOOHOHHHHDDI"⟩]

private theorem refined_unit_route_block6_checked :
    refinedUnitRouteBlock6.all checkedSmallerUnitRoute = true := by
  decide

private def refinedUnitRoutes : List SmallerUnitRoute :=
  refinedUnitRouteBlock1 ++ refinedUnitRouteBlock2 ++ refinedUnitRouteBlock3 ++
    refinedUnitRouteBlock4 ++ refinedUnitRouteBlock5 ++ refinedUnitRouteBlock6

private theorem refined_unit_routes_checked : refinedUnitRoutes.all checkedSmallerUnitRoute = true := by
  simp only [refinedUnitRoutes, List.all_append,
    refined_unit_route_block1_checked, refined_unit_route_block2_checked, refined_unit_route_block3_checked,
    refined_unit_route_block4_checked, refined_unit_route_block5_checked, refined_unit_route_block6_checked,
    Bool.and_self]

def RefinedMixedUnitRouteCovered (q : Nat) : Prop :=
  q % 52488 = 1063 ∨
    refinedUnitRoutes.any (fun row => q % row.modulus == row.first) = true ∨ ShiftedMixedUnitRouteCovered q

theorem refined_mixed_route_failure_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat}
    (covered : RefinedMixedUnitRouteCovered q) (fails : FailedTripling label q) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < q ∧ FailedTripling label p := by
  rcases covered with first | (rest | shifted)
  · obtain ⟨word, checked⟩ := recovered_mixed_1063_route
    exact checked_route_has_smaller_unit label halve shortcutOdd checked first fails
  · obtain ⟨row, member, residue⟩ := List.any_eq_true.mp rest
    have checked := List.all_eq_true.mp refined_unit_routes_checked row member
    exact checked_route_has_smaller_unit label halve shortcutOdd checked (beq_iff_eq.mp residue) fails
  · exact shifted_mixed_route_failure_has_smaller_unit label halve shortcutOdd shifted fails

end CollatzResearch

#print axioms CollatzResearch.refined_mixed_route_failure_has_smaller_unit
