import NativeInverseDescent

namespace CollatzResearch

private def nearbyReverseCandidates : List Nat :=
  (List.range 16).flatMap (fun t => [4096 * t + 3067, 4096 * t + 4091])

def nearbyReverseSurvivingResidues : List Nat :=
  [15355, 16379, 23547, 31739, 48123, 49147, 57339, 65531]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem nearby_reverse_binary_sieve :
    nearbyReverseCandidates.filter (fun n => !nativeInverseDescentCovered 16 n) =
      nearbyReverseSurvivingResidues := by decide

theorem nearby_reverse_remaining_of_native_search {n : Nat}
    (residue : n % 4096 = 3067 ∨ n % 4096 = 4091)
    (uncovered : nativeInverseDescentCovered 16 n = false) :
    n % 65536 ∈ nearbyReverseSurvivingResidues := by
  let r := n % 65536
  have bounded : r < 65536 := Nat.mod_lt _ (by decide)
  have nested : r % 4096 = n % 4096 := Nat.mod_mod_of_dvd _ (by decide)
  have data := Nat.mod_add_div r 4096
  let t := r / 4096
  have small : t < 16 := by dsimp [t]; omega
  have candidate : r ∈ nearbyReverseCandidates := by
    apply List.mem_flatMap.mpr
    refine ⟨t, List.mem_range.mpr small, ?_⟩
    rcases residue with first | second
    · have form : r = 4096 * t + 3067 := by dsimp [t]; omega
      rw [form]
      simp
    · have form : r = 4096 * t + 4091 := by dsimp [t]; omega
      rw [form]
      simp
  have same : n % 2 ^ 16 = r % 2 ^ 16 := by
    change r = r % 65536
    rw [Nat.mod_eq_of_lt bounded]
  have test := native_inverse_descent_eq_of_mod same
  rw [uncovered] at test
  rw [← nearby_reverse_binary_sieve]
  exact List.mem_filter.mpr ⟨candidate, by
    change (!nativeInverseDescentCovered 16 r) = true
    rw [← test]
    rfl⟩

#print axioms nearby_reverse_remaining_of_native_search

private def nearbyReverseLiftedCandidates : List Nat :=
  nearbyReverseSurvivingResidues.flatMap (fun r => (List.range 8).map (fun t => 65536 * t + r))

def nearbyReverseFinalResidues : List Nat :=
  [154619, 416763, 253947, 516091, 196603, 458747, 524283]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem nearby_reverse_lifted_sieve :
    nearbyReverseLiftedCandidates.filter (fun n => !nativeNearbyReverseCovered 19 n) =
      nearbyReverseFinalResidues := by decide

theorem nearby_reverse_final_of_native_search {n : Nat}
    (residue : n % 65536 ∈ nearbyReverseSurvivingResidues)
    (uncovered : nativeNearbyReverseCovered 19 n = false) :
    n % 524288 ∈ nearbyReverseFinalResidues := by
  let r := n % 524288
  have bounded : r < 524288 := Nat.mod_lt _ (by decide)
  have nested : r % 65536 = n % 65536 := Nat.mod_mod_of_dvd _ (by decide)
  let t := r / 65536
  have small : t < 8 := by dsimp [t]; omega
  have candidate : r ∈ nearbyReverseLiftedCandidates := by
    apply List.mem_flatMap.mpr
    refine ⟨r % 65536, nested.symm ▸ residue, List.mem_map.mpr ⟨t, List.mem_range.mpr small, ?_⟩⟩
    exact Nat.add_comm _ _ |>.trans (Nat.mod_add_div r 65536)
  have same : n % 2 ^ 19 = r % 2 ^ 19 := by
    change r = r % 524288
    rw [Nat.mod_eq_of_lt bounded]
  have test := native_nearby_reverse_eq_of_mod same
  rw [uncovered] at test
  rw [← nearby_reverse_lifted_sieve]
  exact List.mem_filter.mpr ⟨candidate, by
    change (!nativeNearbyReverseCovered 19 r) = true
    rw [← test]
    rfl⟩

#print axioms nearby_reverse_final_of_native_search

end CollatzResearch
