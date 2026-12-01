import RefinedMixedUnitRoutes
import NineDigitUnitRoutes
import NegativeAnchorRoutes

namespace CollatzResearch

private def deepMixedUnitRoutes1 : List SmallerUnitRoute := [
  ⟨17496, 4351, "OOOIIDDIIIDIIIICOHHOHHOHOOOHDIIICOHHHDICOODDI"⟩,
  ⟨17496, 10183, "OOOIIDDIIIDIIIICOHHOHHOHOOOHDIIICOHHHDICOODDI"⟩]

private theorem deep_mixed_unit_routes1_checked : deepMixedUnitRoutes1.all checkedSmallerUnitRoute = true := by
  decide

private def deepMixedUnitRoutes2 : List SmallerUnitRoute := [
  ⟨17496, 9887, "OOOIIIDDIDIIIIICOHHOOHHHOHHHDDDIDICOOHHOODDI"⟩,
  ⟨17496, 15719, "OOOIIIDDIDIIIIICOHHOOHHHOHHHDDDIDICOOHHOODDI"⟩]

private theorem deep_mixed_unit_routes2_checked : deepMixedUnitRoutes2.all checkedSmallerUnitRoute = true := by
  decide

private def deepMixedUnitRoutes3 : List SmallerUnitRoute := [
  ⟨17496, 11527, "OOOIIDDIIDIIIIICOHHOOHHOOHHHDICOODDI"⟩,
  ⟨17496, 17359, "OOOIIDDIIDIIIIICOHHOOHHOOHHHDICOODDI"⟩]

private theorem deep_mixed_unit_routes3_checked : deepMixedUnitRoutes3.all checkedSmallerUnitRoute = true := by
  decide

private def deepMixedUnitRoutes : List SmallerUnitRoute :=
  deepMixedUnitRoutes1 ++ deepMixedUnitRoutes2 ++ deepMixedUnitRoutes3

private theorem deep_mixed_unit_routes_checked : deepMixedUnitRoutes.all checkedSmallerUnitRoute = true := by
  simp only [deepMixedUnitRoutes, List.all_append, deep_mixed_unit_routes1_checked,
    deep_mixed_unit_routes2_checked, deep_mixed_unit_routes3_checked, Bool.and_self]

def MixedUnitRouteCovered (q : Nat) : Prop :=
  ((q % 72 = 47 ∨ q % 72 = 71) ∨ (q % 216 = 103 ∨ q % 216 = 175)) ∨
    (deepMixedUnitRoutes.any (fun row => q % row.modulus == row.first) = true ∨
      RefinedMixedUnitRouteCovered q ∨ NineDigitUnitRouteCovered q ∨ NegativeAnchorRouteCovered q)

theorem mixed_residue_failure_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat}
    (covered : MixedUnitRouteCovered q) (fails : FailedTripling label q) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < q ∧ FailedTripling label p := by
  rcases covered with (first | second) | (deep | refined | nine | negative)
  · let t := q / 24
    have form : q = 24 * t + 23 := by dsimp [t]; omega
    have unit : (16 * t + 15) % 3 ≠ 0 := by dsimp [t]; omega
    have descent := (failed_tripling_mixed_residue_compressions label halve shortcutOdd t).1
    exact ⟨16 * t + 15, by omega, by omega, unit, by omega, descent.mp (form ▸ fails)⟩
  · let t := q / 72
    have form : q = 72 * t + 31 := by dsimp [t]; omega
    have unit : (64 * t + 27) % 3 ≠ 0 := by dsimp [t]; omega
    have descent := (failed_tripling_mixed_residue_compressions label halve shortcutOdd t).2
    exact ⟨64 * t + 27, by omega, by omega, unit, by omega, descent.mp (form ▸ fails)⟩
  · obtain ⟨row, member, residue⟩ := List.any_eq_true.mp deep
    have checked := List.all_eq_true.mp deep_mixed_unit_routes_checked row member
    exact checked_route_has_smaller_unit label halve shortcutOdd checked (beq_iff_eq.mp residue) fails
  · exact refined_mixed_route_failure_has_smaller_unit label halve shortcutOdd refined fails
  · exact nine_digit_route_failure_has_smaller_unit label halve shortcutOdd nine fails
  · exact negative_anchor_route_failure_has_smaller_unit label halve shortcutOdd negative fails

end CollatzResearch

#print axioms CollatzResearch.failed_tripling_mixed_residue_compressions
#print axioms CollatzResearch.mixed_residue_failure_has_smaller_unit
