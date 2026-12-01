import SmallerUnitRoutes

namespace CollatzResearch

private def shiftedMixedRouteBlock1 : List SmallerUnitRoute := [
  ⟨52488, 21631, "OOOIIIDIDDIDIIIIICOHHOOHHHOHOOOHDIIICOHHHDICOODDI"⟩,
  ⟨52488, 23143, "OOOIIDDIIIDIIDIIICOHHHHOOOOHHOOHDIIICOHHHDICOODDI"⟩]

private theorem shifted_mixed_route_block1_checked :
    shiftedMixedRouteBlock1.all checkedSmallerUnitRoute = true := by
  decide

private def shiftedMixedRouteBlock2 : List SmallerUnitRoute := [
  ⟨52488, 24655, "OOOIIDDIIIDIDIIIICOHHOHHHHOOHHHOIDICOOHDICOODDI"⟩,
  ⟨52488, 28679, "OOOIIIDDIDIIIDIIICOHHHHOHOHOHOOHDIIDIDIDIDDICOOOHOHHOHHOODDI"⟩]

private theorem shifted_mixed_route_block2_checked :
    shiftedMixedRouteBlock2.all checkedSmallerUnitRoute = true := by
  decide

private def shiftedMixedRouteBlock3 : List SmallerUnitRoute := [
  ⟨52488, 30191, "OOOIIIDDIDIIDIIIICOHHOHHOOOHHHHHDDDIDICOOHHOODDI"⟩,
  ⟨52488, 30319, "OOOIIDDIIDIIIDIIICOHHHHOHOHHHOOHDIIDDDIDICOOHHOOHHHDICOODDI"⟩]

private theorem shifted_mixed_route_block3_checked :
    shiftedMixedRouteBlock3.all checkedSmallerUnitRoute = true := by
  decide

private def shiftedMixedRouteBlock4 : List SmallerUnitRoute := [
  ⟨52488, 31831, "OOOIIDDIIDIIDIIIICOHHOHHOOOOOHOHDIDIIIIIDDIICOHOOHOOHOHHODDI"⟩,
  ⟨52488, 35159, "OOOIIIDDIDIIIIDIICOHOHHOOHHHOHHHDDDIDICOOHHOODDI"⟩]

private theorem shifted_mixed_route_block4_checked :
    shiftedMixedRouteBlock4.all checkedSmallerUnitRoute = true := by
  decide

private def shiftedMixedRouteBlock5 : List SmallerUnitRoute := [
  ⟨52488, 36799, "OOOIIDDIIDIIIIDIICOHOHHOOHHOOHHHDICOODDI"⟩,
  ⟨52488, 48319, "OOOIIIDDDIDIIIIIICOHHOOOHHHOOHHHDICOODDI"⟩]

private theorem shifted_mixed_route_block5_checked :
    shiftedMixedRouteBlock5.all checkedSmallerUnitRoute = true := by
  decide

private def shiftedMixedRouteBlock6 : List SmallerUnitRoute := [
  ⟨52488, 50311, "OOOIIIDIDIIICOHHHHHHOOIDDDDIDIIICOHHHHHOOOOIIIIDICOOHOOHDIIDIDDIDIIIDICOOHOOOOOHOHHHHDDI"⟩]

private theorem shifted_mixed_route_block6_checked :
    shiftedMixedRouteBlock6.all checkedSmallerUnitRoute = true := by
  decide

private def shiftedMixedRoutes : List SmallerUnitRoute :=
  shiftedMixedRouteBlock1 ++ shiftedMixedRouteBlock2 ++ shiftedMixedRouteBlock3 ++
    shiftedMixedRouteBlock4 ++ shiftedMixedRouteBlock5 ++ shiftedMixedRouteBlock6

private theorem shifted_mixed_routes_checked : shiftedMixedRoutes.all checkedSmallerUnitRoute = true := by
  simp only [shiftedMixedRoutes, List.all_append,
    shifted_mixed_route_block1_checked, shifted_mixed_route_block2_checked, shifted_mixed_route_block3_checked,
    shifted_mixed_route_block4_checked, shifted_mixed_route_block5_checked, shifted_mixed_route_block6_checked, Bool.and_self]

def ShiftedMixedUnitRouteCovered (q : Nat) : Prop :=
  shiftedMixedRoutes.any (fun row => q % row.modulus == row.first) = true

theorem shifted_mixed_route_failure_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat}
    (covered : ShiftedMixedUnitRouteCovered q) (fails : FailedTripling label q) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < q ∧ FailedTripling label p := by
  obtain ⟨row, member, residue⟩ := List.any_eq_true.mp covered
  have checked := List.all_eq_true.mp shifted_mixed_routes_checked row member
  exact checked_route_has_smaller_unit label halve shortcutOdd checked (beq_iff_eq.mp residue) fails

end CollatzResearch

#print axioms CollatzResearch.shifted_mixed_route_failure_has_smaller_unit
