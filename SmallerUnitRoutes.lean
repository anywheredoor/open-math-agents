import UnitTripling

namespace CollatzResearch

structure SmallerUnitRoute where
  modulus : Nat
  first : Nat
  word : String

private def checkedCharge (row : SmallerUnitRoute) (c : AffineBranch) : Bool :=
  decide (c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧ c.1 ≤ row.modulus ∧ c.2 < row.first)

private def routeShape (row : SmallerUnitRoute) : Prop :=
  row.modulus ∣ 1024 ∧ row.modulus % 2 = 0 ∧ row.first % 2 = 1 ∧ row.first < row.modulus

private instance (row : SmallerUnitRoute) : Decidable (routeShape row) := by
  unfold routeShape
  infer_instance

def checkedSmallerUnitRoute (row : SmallerUnitRoute) : Bool :=
  match checkedComparisonWord (row.modulus, row.first) row.word with
  | none => false
  | some (finish, charges) =>
      decide (finish = (3 * row.modulus, 3 * row.first)) &&
        charges.all (checkedCharge row)

theorem checked_smaller_unit_route_of_certificate {a b : Nat} {word : String} {charges : List AffineBranch}
    (accepted : checkedComparisonWord (a, b) word = some ((3 * a, 3 * b), charges))
    (guards : ∀ c ∈ charges, c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧ c.1 ≤ a ∧ c.2 < b) :
    checkedSmallerUnitRoute ⟨a, b, word⟩ = true := by
  simp only [checkedSmallerUnitRoute, accepted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨True.intro, ?_⟩
  intro c member
  simpa only [checkedCharge, decide_eq_true_eq] using guards c member

private def checkedRoute (row : SmallerUnitRoute) : Bool :=
  decide (routeShape row) && checkedSmallerUnitRoute row

-- Each string is an affine path, with C denoting a directed tripling move.
private def unitRouteBlock1 : List SmallerUnitRoute := [
  ⟨32, 23, "OOOHHIDDDI"⟩,
  ⟨64, 15, "OOOOHHIDIDDI"⟩,
  ⟨64, 25, "OHOOHHICODDIDII"⟩,
  ⟨64, 51, "OOHHICOHODDIIDI"⟩,
  ⟨128, 45, "OHHCOOHHICODDIDIII"⟩,
  ⟨128, 59, "OOHOOHHIDDDIDI"⟩,
  ⟨128, 65, "OHCOOHHIDDDII"⟩,
  ⟨128, 67, "OOHHICOOHODDIIIDI"⟩]

private theorem unitRouteBlock1_checked : unitRouteBlock1.all checkedRoute = true := by
  decide

private def unitRouteBlock2 : List SmallerUnitRoute := [
  ⟨128, 81, "OHCOOOHHIDIDDII"⟩,
  ⟨128, 93, "OHHOOHHICODDDDIII"⟩,
  ⟨128, 95, "OOOOOHHIDIIDDI"⟩,
  ⟨128, 97, "OHOHCOHHIDDDDII"⟩,
  ⟨128, 105, "OHCOHHICOHODDIIDII"⟩,
  ⟨256, 5, "OHHHCOOHHICODDDDIIII"⟩,
  ⟨256, 33, "OHOHOOHHIDDDDDII"⟩,
  ⟨256, 35, "OOHHICOOOHODDIIIIDI"⟩]

private theorem unitRouteBlock2_checked : unitRouteBlock2.all checkedRoute = true := by
  decide

private def unitRouteBlock3 : List SmallerUnitRoute := [
  ⟨256, 63, "OOOOOOHHIDIIIDDI"⟩,
  ⟨256, 73, "OHCOHHICOOHODDIIIDII"⟩,
  ⟨256, 125, "OHHCOHHICOHODDIDDIII"⟩,
  ⟨256, 129, "OHCOOHHIDDDII"⟩,
  ⟨256, 147, "OOHHOOHHICODDIDIIDI"⟩,
  ⟨256, 177, "OHCOOOOHHIDIIDDII"⟩,
  ⟨256, 219, "OOHOOOHHIDIDDIDI"⟩,
  ⟨256, 235, "OOHOHCOHHIDDIDIDI"⟩]

private theorem unitRouteBlock3_checked : unitRouteBlock3.all checkedRoute = true := by
  decide

private def unitRouteBlock4 : List SmallerUnitRoute := [
  ⟨512, 3, "OOHHHCOOHHICODDIDIIIDI"⟩,
  ⟨512, 13, "OHHCOOOOHHIDIICOHODDIIDIII"⟩,
  ⟨512, 41, "OHCOHHOOHHICODDIDIIDII"⟩,
  ⟨512, 83, "OOHHICOHHCOHODDIIDIIDI"⟩,
  ⟨512, 99, "OOHHICOOOOHODDIIIIIDI"⟩,
  ⟨512, 137, "OHCOHHICOOOHODDIIIIDII"⟩,
  ⟨512, 171, "OOHOHCOOHHIDIDIDIDI"⟩,
  ⟨512, 197, "OHHHCOCOHHIICOHODDIDDIIII"⟩]

private theorem unitRouteBlock4_checked : unitRouteBlock4.all checkedRoute = true := by
  decide

private def unitRouteBlock5 : List SmallerUnitRoute := [
  ⟨512, 257, "OHCOOHHIDDDII"⟩,
  ⟨512, 269, "OHHOHHICOOHODDIICOHODDIIDIII"⟩,
  ⟨512, 285, "OHHCOHCOOHHIDIDDDIII"⟩,
  ⟨512, 317, "OHHCOHHICOOHODDIIDDIII"⟩,
  ⟨512, 333, "OHHCOOOHHIDICOOHODDIIIDIII"⟩,
  ⟨512, 363, "OOHOHOOHHIDDDIDIDI"⟩,
  ⟨512, 383, "OOOOOOOHHIDIIIIDDI"⟩,
  ⟨512, 401, "OHOHHCOOHHIDDDIDDII"⟩]

private theorem unitRouteBlock5_checked : unitRouteBlock5.all checkedRoute = true := by
  decide

private def unitRouteBlock6 : List SmallerUnitRoute := [
  ⟨512, 411, "OOHOOOOHHIDIIDDIDI"⟩,
  ⟨512, 497, "OHCOOOOOHHIDIIIDDII"⟩,
  ⟨1024, 131, "OOHHICOOHHCOHODDIIDIIIDI"⟩,
  ⟨1024, 141, "OHHOHHICOOOHCODDIDIIDIII"⟩,
  ⟨1024, 145, "OHOHHOHCOHHIDDDDIDDII"⟩,
  ⟨1024, 169, "OHCOHHICOHHCOHODDIIDIIDII"⟩,
  ⟨1024, 205, "OHHOHHOHHOIDDIICOHOOHDIDDICOOOHODDIIIIDIII"⟩,
  ⟨1024, 211, "OOHHICOHHCOOHODDIIIDIIDI"⟩,
  ⟨1024, 229, "OHHHCOHCOOHHIDICODDIDIIII"⟩]

private theorem unitRouteBlock6_checked : unitRouteBlock6.all checkedRoute = true := by
  decide

private def unitRouteBlock7 : List SmallerUnitRoute := [
  ⟨1024, 255, "OOOOOOOOHHIDIIIIIDDI"⟩,
  ⟨1024, 267, "OOHOHHCOOHHIDDDIIDIDI"⟩,
  ⟨1024, 273, "OHOHHOHHICOHODDIDDIDDII"⟩,
  ⟨1024, 299, "OOHOHCOOOHHIDIIDIDIDI"⟩,
  ⟨1024, 325, "OHHHCOOOHHIDICOOHODDIIDDIIII"⟩,
  ⟨1024, 369, "OHCOOOOOOHHIDIIIIDDII"⟩,
  ⟨1024, 413, "OHHCOHCOOOHHIDIIDDDIII"⟩,
  ⟨1024, 419, "OOHHICOOOHHHCODDIDIIIIDI"⟩]

private theorem unitRouteBlock7_checked : unitRouteBlock7.all checkedRoute = true := by
  decide

private def unitRouteBlock8 : List SmallerUnitRoute := [
  ⟨1024, 427, "OOHOHOHCOHHIDDIDIDIDI"⟩,
  ⟨1024, 457, "OHCOHHHCOOHHICODDIDIIIDII"⟩,
  ⟨1024, 483, "OOHHICOOOOOHODDIIIIIIDI"⟩,
  ⟨1024, 513, "OHCOOHHIDDDII"⟩,
  ⟨1024, 521, "OHCOHHICOOOOHODDIIIIIDII"⟩,
  ⟨1024, 539, "OOHOOOOOHHIDIIIDDIDI"⟩,
  ⟨1024, 541, "OHHCOHOHCOHHIDDIDDDIII"⟩,
  ⟨1024, 651, "OOHOHHOOHHICODDIDIIDIDI"⟩]

private theorem unitRouteBlock8_checked : unitRouteBlock8.all checkedRoute = true := by
  decide

private def unitRouteBlock9 : List SmallerUnitRoute := [
  ⟨1024, 697, "OHCOHOHOOHHIDDDIDIDII"⟩,
  ⟨1024, 765, "OHHOOCOHHHHICODDIDIDDIII"⟩,
  ⟨1024, 785, "OHOHHCOOOHHIDIDDIDDII"⟩,
  ⟨1024, 817, "OHOHHHOOHHICODDDDIIDDII"⟩,
  ⟨1024, 957, "OHHCOHHICOOOHODDIIIDDIII"⟩]

private theorem unitRouteBlock9_checked : unitRouteBlock9.all checkedRoute = true := by
  decide

private def smallerUnitRoutes : List SmallerUnitRoute :=
  unitRouteBlock1 ++ unitRouteBlock2 ++ unitRouteBlock3 ++ unitRouteBlock4 ++
    unitRouteBlock5 ++ unitRouteBlock6 ++ unitRouteBlock7 ++ unitRouteBlock8 ++ unitRouteBlock9

private theorem smaller_unit_routes_checked : smallerUnitRoutes.all checkedRoute = true := by
  simp only [smallerUnitRoutes, List.all_append,
    unitRouteBlock1_checked, unitRouteBlock2_checked, unitRouteBlock3_checked, unitRouteBlock4_checked,
    unitRouteBlock5_checked, unitRouteBlock6_checked, unitRouteBlock7_checked, unitRouteBlock8_checked, unitRouteBlock9_checked, Bool.and_self]

def smallerUnitRouteCovered (q : Nat) : Bool :=
  smallerUnitRoutes.any (fun row => q % row.modulus == row.first)

private theorem checked_route_shape {row : SmallerUnitRoute} (member : row ∈ smallerUnitRoutes) :
    routeShape row := by
  have checked := List.all_eq_true.mp smaller_unit_routes_checked row member
  have valid : routeShape row ∧ checkedSmallerUnitRoute row = true := by
    simpa only [checkedRoute, Bool.and_eq_true, decide_eq_true_eq] using checked
  exact valid.1

theorem smaller_unit_route_periodic (q : Nat) :
    smallerUnitRouteCovered (q % 1024) = true ↔ smallerUnitRouteCovered q = true := by
  simp only [smallerUnitRouteCovered, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, member, residue⟩
    exact ⟨row, member, (Nat.mod_mod_of_dvd q (checked_route_shape member).1).symm.trans residue⟩
  · rintro ⟨row, member, residue⟩
    exact ⟨row, member, (Nat.mod_mod_of_dvd q (checked_route_shape member).1).trans residue⟩

private def rowRepresentatives (row : SmallerUnitRoute) : List Nat :=
  (List.range (1024 / row.modulus)).map fun k => row.modulus * k + row.first

private def smallerUnitRouteRepresentatives : List Nat :=
  smallerUnitRoutes.flatMap rowRepresentatives

private theorem mem_route_representatives {n : Nat} :
    n ∈ smallerUnitRouteRepresentatives ↔ n < 1024 ∧ n % 2 = 1 ∧ smallerUnitRouteCovered n = true := by
  simp only [smallerUnitRouteRepresentatives, rowRepresentatives, List.mem_flatMap, List.mem_map, List.mem_range,
    smallerUnitRouteCovered, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, member, k, hk, rfl⟩
    obtain ⟨divides, even, odd, first⟩ := checked_route_shape member
    have top : row.modulus * (1024 / row.modulus) = 1024 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_cancel divides
    have below : row.modulus * (k + 1) ≤ 1024 := top ▸ Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 1024 / row.modulus)
    refine ⟨?_, ?_, row, member, ?_⟩
    · rw [Nat.mul_add, Nat.mul_one] at below
      omega
    · rw [Nat.add_mod, Nat.mul_mod, even, Nat.zero_mul, Nat.zero_add, Nat.mod_mod, odd]
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt first
  · rintro ⟨below, _, row, member, remainder⟩
    obtain ⟨divides, _, _, first⟩ := checked_route_shape member
    have positive : 0 < row.modulus := by omega
    refine ⟨row, member, n / row.modulus, (Nat.div_lt_iff_lt_mul positive).mpr ?_, ?_⟩
    · simpa only [Nat.div_mul_cancel divides] using below
    · have split := Nat.mod_add_div n row.modulus
      simpa only [remainder, Nat.add_comm] using split

private def separatedRows (a b : SmallerUnitRoute) : Prop :=
  a.modulus ∣ b.modulus ∧ a.first < a.modulus ∧ b.first < b.modulus ∧ b.first % a.modulus ≠ a.first

private instance (a b : SmallerUnitRoute) : Decidable (separatedRows a b) := by
  unfold separatedRows
  infer_instance

private theorem checked_route_separation : smallerUnitRoutes.Pairwise separatedRows := by
  decide

private theorem row_representative_residue {row : SmallerUnitRoute} {n : Nat} (first : row.first < row.modulus)
    (member : n ∈ rowRepresentatives row) : n % row.modulus = row.first := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt first

private theorem route_representatives_nodup : smallerUnitRouteRepresentatives.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro row member
    have positive : 0 < row.modulus := Nat.zero_lt_of_lt (checked_route_shape member).2.2.2
    apply List.nodup_range.map
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_right_cancel eq)
  · apply checked_route_separation.imp
    intro a b conditions
    obtain ⟨divides, a_first, b_first, different⟩ := conditions
    apply List.disjoint_left.mpr
    intro n in_a in_b
    have a_residue := row_representative_residue a_first in_a
    have b_residue := row_representative_residue b_first in_b
    apply different
    rw [← b_residue, Nat.mod_mod_of_dvd n divides, a_residue]

set_option maxRecDepth 4096 in
theorem smaller_unit_route_count_mod_1024 :
    ((List.range 1024).filter (fun r => (r % 2 == 1) && smallerUnitRouteCovered r)).length = 260 := by
  let filtered := (List.range 1024).filter (fun r => (r % 2 == 1) && smallerUnitRouteCovered r)
  have nodup₁ := route_representatives_nodup
  have nodup₂ : filtered.Nodup := List.nodup_range.filter _
  have permutation : smallerUnitRouteRepresentatives.Perm filtered := by
    apply (List.perm_ext_iff_of_nodup nodup₁ nodup₂).mpr
    intro r
    simp only [filtered, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, mem_route_representatives]
  exact permutation.length_eq.symm.trans (by decide : smallerUnitRouteRepresentatives.length = 260)

/-- A checked comparison word gives a strictly smaller failed unit on
its entire residue class. -/
theorem checked_route_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} {row : SmallerUnitRoute} (row_checked : checkedSmallerUnitRoute row = true)
    (base_residue : q % row.modulus = row.first) (fails : FailedTripling label q) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u < q ∧ FailedTripling label u := by
  cases trace : checkedComparisonWord (row.modulus, row.first) row.word with
  | none => simp [checkedSmallerUnitRoute, trace] at row_checked
  | some result =>
    obtain ⟨finish, charges⟩ := result
    have valid : finish = (3 * row.modulus, 3 * row.first) ∧
        ∀ c ∈ charges, checkedCharge row c = true := by
      simpa only [checkedSmallerUnitRoute, trace, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        using row_checked
    let t := q / row.modulus
    have fit : q = affineValue (row.modulus, row.first) t := by
      have division := Nat.mod_add_div q row.modulus
      rw [base_residue] at division
      simpa only [affineValue, t, Nat.add_comm] using division.symm
    have target : affineValue finish t = 3 * q := by
      rw [valid.1, fit]
      simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
    have good : label (affineValue (row.modulus, row.first) t) = true := by simpa only [← fit] using fails.1
    have bad : label (affineValue finish t) = false := by simpa only [target] using fails.2
    obtain ⟨c, charge, failure⟩ := checked_comparison_word_failure label halve odd_step trace t good bad
    have bounds : c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧ c.1 ≤ row.modulus ∧ c.2 < row.first := by
      simpa only [checkedCharge, decide_eq_true_eq] using valid.2 c charge
    obtain ⟨slope, unit, slope_le, const_lt⟩ := bounds
    let u := affineValue c t
    have unit_residue : u % 6 = c.2 % 6 := by
      dsimp [u, affineValue]
      rw [Nat.add_mod, Nat.mul_mod, slope, Nat.zero_mul, Nat.zero_add, Nat.mod_mod]
    have small : u < q := by
      rw [fit]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t slope_le) const_lt
    exact ⟨u, by omega, by omega, by omega, small, failure⟩

theorem covered_failure_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} (covered : smallerUnitRouteCovered q = true) (fails : FailedTripling label q) :
    ∃ u, 0 < u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u < q ∧ FailedTripling label u := by
  obtain ⟨row, member, residue⟩ := List.any_eq_true.mp covered
  have checked := List.all_eq_true.mp smaller_unit_routes_checked row member
  have valid : routeShape row ∧ checkedSmallerUnitRoute row = true := by
    simpa only [checkedRoute, Bool.and_eq_true, decide_eq_true_eq] using checked
  exact checked_route_has_smaller_unit label halve odd_step valid.2 (beq_iff_eq.mp residue) fails

private def fitsRoute (branch : AffineBranch) (row : SmallerUnitRoute) : Bool :=
  decide (branch.1 % row.modulus = 0 ∧ branch.2 % row.modulus = row.first)

private def liftCharge (branch : AffineBranch) (m : Nat) (charge : AffineBranch) : AffineBranch :=
  (charge.1 * (branch.1 / m), charge.1 * (branch.2 / m) + charge.2)

private theorem lifted_value (branch charge : AffineBranch) (m t : Nat) :
    affineValue (liftCharge branch m charge) t =
      affineValue charge ((branch.1 / m) * t + branch.2 / m) := by
  simp only [liftCharge, affineValue, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private def refinedCharges (branch : AffineBranch) : Option (List AffineBranch) := do
  let row ← smallerUnitRoutes.find? (fitsRoute branch)
  let (_, charges) ← checkedComparisonWord (row.modulus, row.first) row.word
  some (charges.map (liftCharge branch row.modulus))

private theorem refined_charges_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {branch : AffineBranch} {charges : List AffineBranch}
    (refined : refinedCharges branch = some charges) (t : Nat)
    (fails : FailedTripling label (affineValue branch t)) :
    ∃ c ∈ charges, FailedTripling label (affineValue c t) := by
  cases selected : smallerUnitRoutes.find? (fitsRoute branch) with
  | none => simp [refinedCharges, selected] at refined
  | some row =>
    cases replay : checkedComparisonWord (row.modulus, row.first) row.word with
    | none => simp [refinedCharges, selected, replay] at refined
    | some result =>
      obtain ⟨finish, original⟩ := result
      simp [refinedCharges, selected, replay] at refined
      subst charges
      have member := List.mem_of_find?_eq_some selected
      have accepted := List.all_eq_true.mp smaller_unit_routes_checked row member
      have endpoint : finish = (3 * row.modulus, 3 * row.first) := by
        simp only [checkedRoute, checkedSmallerUnitRoute, replay, Bool.and_eq_true,
          decide_eq_true_eq] at accepted
        exact accepted.2.1
      have fit : branch.1 % row.modulus = 0 ∧ branch.2 % row.modulus = row.first := by
        simpa only [fitsRoute, decide_eq_true_eq] using List.find?_some selected
      have source : liftCharge branch row.modulus (row.modulus, row.first) = branch := by
        apply Prod.ext
        · simpa only [liftCharge, fit.1, Nat.zero_add] using Nat.mod_add_div branch.1 row.modulus
        · simpa only [liftCharge, fit.2, Nat.add_comm] using Nat.mod_add_div branch.2 row.modulus
      let s := (branch.1 / row.modulus) * t + branch.2 / row.modulus
      have start_eq : affineValue (row.modulus, row.first) s = affineValue branch t := by
        simpa only [source] using (lifted_value branch (row.modulus, row.first) row.modulus t).symm
      have finish_eq : affineValue finish s = 3 * affineValue branch t := by
        rw [endpoint, ← start_eq]
        simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
      obtain ⟨charge, mem, bad⟩ := checked_comparison_word_failure label halve odd_step replay s
        (start_eq ▸ fails.1) (finish_eq ▸ fails.2)
      exact ⟨liftCharge branch row.modulus charge, List.mem_map_of_mem mem,
        by simpa only [lifted_value] using bad⟩

private def belowRatio (ratio : Nat) (source node : AffineBranch) : Bool :=
  decide (0 < node.2 ∧ 3 * node.1 ≤ ratio * source.1 ∧ 3 * (node.2 + 1) ≤ ratio * (source.2 + 1))

private def allChargesMeet (terminal : AffineBranch → Bool) : Nat → AffineBranch → Bool
  | 0, node => terminal node
  | depth + 1, node => terminal node ||
    match refinedCharges node with
    | none => false
    | some charges => charges.all (allChargesMeet terminal depth)

private theorem all_charges_meet_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (terminal : AffineBranch → Bool) (depth : Nat) (node : AffineBranch) (t : Nat) {result : Prop}
    (done : ∀ c, terminal c = true → FailedTripling label (affineValue c t) → result)
    (certified : allChargesMeet terminal depth node = true)
    (fails : FailedTripling label (affineValue node t)) : result := by
  induction depth generalizing node with
  | zero => exact done node certified fails
  | succ depth ih =>
    cases bounded : terminal node with
    | true => exact done node bounded fails
    | false =>
      cases refined : refinedCharges node with
      | none => simp [allChargesMeet, bounded, refined] at certified
      | some charges =>
        simp only [allChargesMeet, bounded, Bool.false_or, refined] at certified
        obtain ⟨c, member, failed⟩ := refined_charges_failure label halve odd_step refined t fails
        exact ih c (List.all_eq_true.mp certified c member) failed

/-- A residue is covered if bounded recursion through the existing
comparison words lowers every terminal cofactor to the specified ratio. -/
def boundedTriplingCovered (ratio depth period q : Nat) : Bool :=
  let source := (period, q % period)
  allChargesMeet (belowRatio ratio source) depth source

theorem bounded_tripling_covered_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {ratio depth period q : Nat} (covered : boundedTriplingCovered ratio depth period q = true)
    (fails : FailedTripling label q) :
    ∃ u, 0 < u ∧ 3 * (u + 1) ≤ ratio * (q + 1) ∧ FailedTripling label u := by
  let source : AffineBranch := (period, q % period)
  let t := q / period
  have value : affineValue source t = q := by
    simpa only [affineValue, source, t, Nat.add_comm] using Nat.mod_add_div q period
  refine all_charges_meet_sound label halve odd_step (belowRatio ratio source) depth source t
    ?_ covered (value ▸ fails)
  intro candidate bounded failure
  obtain ⟨positive, slope, offset⟩ := of_decide_eq_true bounded
  refine ⟨affineValue candidate t, by simp only [affineValue]; omega, ?_, failure⟩
  rw [← value]
  simpa only [affineValue, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using
    Nat.add_le_add (Nat.mul_le_mul_right t slope) offset

private def smallVertex (ratio : Nat) (source node : AffineBranch) : Bool :=
  decide (0 < node.2 ∧ node.1 ≤ ratio * source.1 ∧ node.2 + 3 ≤ ratio * (source.2 + 1))

private def forwardVertex (node : AffineBranch) : Option AffineBranch :=
  checkedMove node (if node.2 % 2 = 0 then .half else .odd)

private def ordinarySmall (ratio : Nat) (source : AffineBranch) : Nat → AffineBranch → Bool
  | 0, node => smallVertex ratio source node
  | clock + 1, node => smallVertex ratio source node ||
    match forwardVertex node with
    | none => false
    | some next => ordinarySmall ratio source clock next

private theorem ordinary_small_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (ratio clock : Nat) (source node : AffineBranch) (t : Nat)
    (covered : ordinarySmall ratio source clock node = true) (bad : label (affineValue node t) = false) :
    ∃ v, 0 < v ∧ v + 3 ≤ ratio * (affineValue source t + 1) ∧ label v = false := by
  have terminal (c : AffineBranch) (small : smallVertex ratio source c = true)
      (failed : label (affineValue c t) = false) :
      ∃ v, 0 < v ∧ v + 3 ≤ ratio * (affineValue source t + 1) ∧ label v = false := by
    obtain ⟨positive, slope, offset⟩ := of_decide_eq_true small
    refine ⟨affineValue c t, by simp only [affineValue]; omega, ?_, failed⟩
    simpa only [affineValue, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using
      Nat.add_le_add (Nat.mul_le_mul_right t slope) offset
  induction clock generalizing node with
  | zero => exact terminal node covered bad
  | succ clock ih =>
    cases small : smallVertex ratio source node with
    | true => exact terminal node small bad
    | false =>
      cases moved : forwardVertex node with
      | none => simp [ordinarySmall, small, moved] at covered
      | some next =>
        simp only [ordinarySmall, small, Bool.false_or, moved] at covered
        let move : OrbitMove := if node.2 % 2 = 0 then .half else .odd
        have step : checkedMove node move = some next := moved
        have path : checkedPath node [move] = some next := by simp [checkedPath, step]
        have same := checkedPath_sound label halve odd_step path t
        exact ih next covered (same.symm.trans bad)

private def tripleOf (node : AffineBranch) : AffineBranch := (3 * node.1, 3 * node.2)

/-- A terminal failure can be excluded if the ordinary orbit from its
tripled head visits a sufficiently small value. -/
def boundedForwardTriplingCovered (ratio depth clock period q : Nat) : Bool :=
  let source := (period, q % period)
  allChargesMeet (fun node => ordinarySmall ratio source clock (tripleOf node)) depth source

theorem bounded_forward_tripling_covered_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {ratio depth clock period q : Nat} (covered : boundedForwardTriplingCovered ratio depth clock period q = true)
    (fails : FailedTripling label q) :
    ∃ v, 0 < v ∧ v + 3 ≤ ratio * (q + 1) ∧ label v = false := by
  let source : AffineBranch := (period, q % period)
  let t := q / period
  have value : affineValue source t = q := by
    simpa only [affineValue, source, t, Nat.add_comm] using Nat.mod_add_div q period
  refine all_charges_meet_sound label halve odd_step (fun node => ordinarySmall ratio source clock (tripleOf node))
    depth source t ?_ covered (value ▸ fails)
  intro candidate bounded failure
  have bad : label (affineValue (tripleOf candidate) t) = false := by
    simpa only [affineValue, tripleOf, Nat.mul_add, Nat.mul_assoc] using failure.2
  simpa only [value] using ordinary_small_sound label halve odd_step ratio clock source (tripleOf candidate) t bounded bad

private def upperSourceOf (branch : AffineBranch) : AffineBranch :=
  (3 * branch.1 / 2, (3 * branch.2 - 1) / 2)

/-- A uniform ordinary descent from `(3*q-1)/2` on a progression. -/
def boundedForwardUpperSourceCovered (clock period q : Nat) : Bool :=
  let source := (period, q % period)
  decide (period % 2 = 0 ∧ q % 2 = 1) && ordinarySmall 1 source clock (upperSourceOf source)

theorem bounded_forward_upper_source_covered_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {clock period q : Nat} (covered : boundedForwardUpperSourceCovered clock period q = true)
    (bad : label ((3 * q - 1) / 2) = false) :
    ∃ v, 0 < v ∧ v + 3 ≤ q + 1 ∧ label v = false := by
  let source : AffineBranch := (period, q % period)
  let t := q / period
  have value : affineValue source t = q := by
    simpa only [affineValue, source, t, Nat.add_comm] using Nat.mod_add_div q period
  obtain ⟨⟨even, odd⟩, tested⟩ : (period % 2 = 0 ∧ q % 2 = 1) ∧
      ordinarySmall 1 source clock (upperSourceOf source) = true := by
    simpa only [boundedForwardUpperSourceCovered, Bool.and_eq_true, decide_eq_true_eq] using covered
  have residue : (q % period) % 2 = 1 :=
    (Nat.mod_mod_of_dvd q (Nat.dvd_of_mod_eq_zero even)).trans odd
  have slope : 2 * (3 * period / 2) = 3 * period := by omega
  have offset : 2 * ((3 * (q % period) - 1) / 2) + 1 = 3 * (q % period) := by omega
  have expanded : 2 * affineValue (upperSourceOf source) t + 1 = 3 * q := calc
    _ = (2 * (3 * period / 2)) * t + (2 * ((3 * (q % period) - 1) / 2) + 1) := by
      simp only [affineValue, upperSourceOf, source, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    _ = 3 * affineValue source t := by
      rw [slope, offset]
      simp only [affineValue, source, Nat.mul_add, Nat.mul_assoc]
    _ = 3 * q := congrArg (3 * ·) value
  have source_value : affineValue (upperSourceOf source) t = (3 * q - 1) / 2 := by omega
  simpa only [value, one_mul] using
    ordinary_small_sound label halve odd_step 1 clock source (upperSourceOf source) t tested (source_value ▸ bad)

end CollatzResearch

#print axioms CollatzResearch.covered_failure_has_smaller_unit
#print axioms CollatzResearch.smaller_unit_route_count_mod_1024
#print axioms CollatzResearch.bounded_tripling_covered_failure
#print axioms CollatzResearch.bounded_forward_tripling_covered_failure
#print axioms CollatzResearch.bounded_forward_upper_source_covered_failure
