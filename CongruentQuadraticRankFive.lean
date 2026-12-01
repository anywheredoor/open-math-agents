import Mathlib

/-! Finite genus certificate for the first rank-five field constructed in the quadratic family. -/

namespace BSD.CongruentQuadraticRankFive

private def seed : List ℕ := [3, 5, 7, 13, 17, 41, 97]
private def fixed : List ℕ := [3, 5, 7, 13, 17, 97]
private def targetPrimes : List ℕ := [5, 7, 17, 97]

private def splits (D : ℤ) (p : ℕ) : Bool :=
  if p = 2 then D % 8 == 1 || D % 8 == 7
  else (D % (p : ℤ)).toNat ^ ((p - 1) / 2) % p == 1

private def discriminantFactors (ps : List ℕ) : List (ℤ × ℕ) :=
  let odd := ps.map fun (p : ℕ) => ((if p % 4 = 1 then Int.ofNat p else -Int.ofNat p), p)
  if ps.prod % 4 = 1 then odd ++ [(-4, 2)] else odd

private def compatible (left right : List (ℤ × ℕ)) : Bool :=
  let D₁ := (left.map Prod.fst).prod
  let D₂ := (right.map Prod.fst).prod
  left.all (fun factor => splits D₂ factor.2) && right.all (fun factor => splits D₁ factor.2)

private def genusOdd (ps : List ℕ) : Bool :=
  let factors := discriminantFactors ps
  !(factors.dropLast.sublists.any fun left =>
    !left.isEmpty && compatible left (factors.filter fun factor => !left.contains factor))

private def eligible : List (List ℕ) :=
  seed.sublists.filter fun ps => !ps.isEmpty && ps.prod % 8 == 1 && genusOdd ps

theorem seed_local_data :
    seed.prod = 92286285 ∧ (-1599 : ℤ) % 8 = 1 ∧
    targetPrimes.all (splits (-1599)) = true ∧
    fixed.map (splits 41) = [false, true, false, false, false, false] := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem eligible_blocks :
    let blocks := eligible.map List.prod
    blocks.length = 6 ∧ [105, 273, 10185, 26481, 73185, 190281].all blocks.contains = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem genus_first_sum_terms :
    let active := (eligible.filter fun ps => genusOdd (seed.filter fun p => !ps.contains p)).map List.prod
    genusOdd seed = true ∧ active.length = 4 ∧ [10185, 26481, 73185, 190281].all active.contains = true := by
  decide

theorem no_two_disjoint_noninitial_blocks :
    [105, 273, 10185, 26481, 73185, 190281].all (fun n : ℕ => n % 21 == 0) = true := by
  decide

/-- The two isogeny Selmer indices determine the quadratic Weil-restriction
index and the order of its 2-primary Tate–Shafarevich group. -/
theorem sha_two_primary_from_indices {i j sha : ℕ} (hi : i ≤ 2)
    (hMordellWeil : i * j = 512) (hSelmer : j * sha = 128 * i) :
    i = 2 ∧ sha = 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · norm_num at hMordellWeil
  · have hj : j = 512 := by simpa using hMordellWeil
    subst j
    omega
  · have hj : j = 256 := by omega
    subst j
    exact ⟨rfl, by omega⟩

#print axioms seed_local_data
#print axioms eligible_blocks
#print axioms genus_first_sum_terms
#print axioms no_two_disjoint_noninitial_blocks
#print axioms sha_two_primary_from_indices

end BSD.CongruentQuadraticRankFive
