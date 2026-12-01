import SharperTripling
import AffineOrbitPaths

namespace CollatzResearch

private structure TripleReduction where
  modulus : Nat
  first : Nat
  word : List OrbitMove

private def checkedReduction (row : TripleReduction) : Bool :=
  match checkedPath (3 * row.modulus, 3 * row.first) row.word with
  | some (a, b) => decide (2 * a ≤ 3 * row.modulus ∧ 0 < b ∧ 2 * b + 1 < 3 * row.first)
  | none => false

private theorem checked_reduction_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {row : TripleReduction} (checked : checkedReduction row = true) (t : Nat) :
    ∃ m, 0 < m ∧ 2 * m + 1 < 3 * (row.modulus * t + row.first) ∧
      label (3 * (row.modulus * t + row.first)) = label m := by
  cases result : checkedPath (3 * row.modulus, 3 * row.first) row.word with
  | none => simp [checkedReduction, result] at checked
  | some target =>
    obtain ⟨a, b⟩ := target
    have bounds : 2 * a ≤ 3 * row.modulus ∧ 0 < b ∧ 2 * b + 1 < 3 * row.first := by
      simpa only [checkedReduction, result, decide_eq_true_eq] using checked
    have scaled : 2 * (a * t) ≤ 3 * (row.modulus * t) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right t bounds.1
    have edge := checkedPath_sound label halve odd_step result t
    simp only [affineValue] at edge
    refine ⟨a * t + b, by omega, ?_, ?_⟩
    · rw [Nat.mul_add, Nat.mul_add]
      omega
    · rw [Nat.mul_add, ← Nat.mul_assoc]
      exact edge

private def binaryReductions : List TripleReduction := [
  ⟨8, 7, [.odd, .half, .half]⟩,
  ⟨16, 17, [.odd, .odd, .half, .half, .inverseOdd]⟩,
  ⟨32, 27, [.odd, .half, .odd, .half, .half]⟩,
  ⟨64, 25, [.odd, .odd, .half, .odd, .half, .half]⟩,
  ⟨64, 29, [.odd, .odd, .odd, .half, .half, .half]⟩,
  ⟨64, 43, [.odd, .half, .odd, .half, .odd, .half]⟩,
  ⟨64, 51, [.odd, .half, .odd, .odd, .half, .half]⟩,
  ⟨128, 45, [.odd, .odd, .odd, .half, .odd, .half, .half, .inverseOdd]⟩,
  ⟨128, 67, [.odd, .half, .odd, .odd, .odd, .half, .half, .inverseOdd]⟩,
  ⟨128, 105, [.odd, .odd, .half, .odd, .odd, .half, .half, .inverseOdd]⟩]

private theorem binary_reductions_checked : ∀ row ∈ binaryReductions, checkedReduction row = true := by
  decide

def binaryResidueCovered (r : Nat) : Bool :=
  binaryReductions.any (fun row => r % row.modulus == row.first % row.modulus)

theorem binary_cover_count_mod_128 :
    ((List.range 128).filter (fun r => (r % 2 == 1) && binaryResidueCovered r)).length = 39 := by
  decide

/-- The checked ordinary paths give a representative strictly below half
of the triple, including its rounding margin. -/
def BinaryCoveredCofactor (q : Nat) : Prop :=
  ∃ row ∈ binaryReductions, row.first ≤ q ∧ q ≡ row.first [MOD row.modulus]

theorem binary_cover_matches_remainder {q : Nat} (large : 128 ≤ q) :
    BinaryCoveredCofactor q ↔ binaryResidueCovered (q % 128) = true := by
  have rows : ∀ row ∈ binaryReductions, row.first ≤ 128 ∧ row.modulus ∣ 128 := by decide
  simp only [BinaryCoveredCofactor, binaryResidueCovered, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, member, _, same⟩
    exact ⟨row, member, (Nat.mod_mod_of_dvd q (rows row member).2).trans same⟩
  · rintro ⟨row, member, same⟩
    exact ⟨row, member, (rows row member).1.trans large,
      (Nat.mod_mod_of_dvd q (rows row member).2).symm.trans same⟩

theorem covered_cofactor_has_smaller_representative (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {q : Nat} (covered : BinaryCoveredCofactor q) :
    ∃ m, 0 < m ∧ 2 * m + 1 < 3 * q ∧ label (3 * q) = label m := by
  obtain ⟨row, member, enough, modEq⟩ := covered
  obtain ⟨t, diff⟩ := (Nat.modEq_iff_dvd' enough).mp modEq.symm
  have form : q = row.modulus * t + row.first := by rw [← diff, Nat.sub_add_cancel enough]
  rw [form]
  exact checked_reduction_sound label halve odd_step (binary_reductions_checked row member) t

theorem cofactor_one_mod_sixteen_covered {q : Nat} (large : 1 < q) (residue : q % 16 = 1) :
    BinaryCoveredCofactor q := by
  refine ⟨⟨16, 17, [.odd, .odd, .half, .half, .inverseOdd]⟩, ?_, by change 17 ≤ q; omega, residue⟩
  simp [binaryReductions]

theorem covered_false_triple_has_smaller_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {q : Nat} (covered : BinaryCoveredCofactor q) (bad : label (3 * q) = false) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p < q ∧ FailedTripling label p := by
  obtain ⟨m, positive, small, same⟩ := covered_cofactor_has_smaller_representative label halve odd_step covered
  obtain ⟨p, pp, odd, bound, fails⟩ := false_has_failed_tripling_below_twice label halve odd_step base
    positive (same.symm.trans bad)
  exact ⟨p, pp, odd, by omega, fails⟩

/-- On the near-one binary class a failure descends to a cofactor at most
`(3*q+1)/4`. The smaller cofactor need not stay in the same residue class. -/
theorem one_mod_sixteen_failure_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {q : Nat} (large : 1 < q) (residue : q % 16 = 1) (bad : label (3 * q) = false) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p < q ∧ 4 * p ≤ 3 * q + 1 ∧ FailedTripling label p := by
  let t := q / 16
  have form : q = 16 * t + 1 := by dsimp [t]; omega
  have input : 3 * q = 48 * t + 3 := by omega
  have same := checkedPath_sound label halve odd_step (start := (48, 3)) (finish := (18, 1))
    (word := [.odd, .odd, .half, .half, .inverseOdd]) (by decide) t
  simp only [affineValue, ← input] at same
  obtain ⟨p, positive, odd, bound, fails⟩ := false_has_failed_tripling_below_twice label halve odd_step base
    (by omega) (same.symm.trans bad)
  exact ⟨p, positive, odd, by omega, by omega, fails⟩

theorem false_triple_33_mod_64_has_failure_below (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (t : Nat) (bad : label (3 * (64 * t + 33)) = false) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p ≤ 6 * t + 3 ∧ FailedTripling label p := by
  have target_bad := (triple_33_mod_64_has_smaller_triple label halve odd_step t).symm.trans bad
  cases color : label (6 * t + 3) with
  | true => exact ⟨6 * t + 3, by omega, by omega, Nat.le_refl _, color, target_bad⟩
  | false =>
    obtain ⟨p, pp, odd, bound, fails⟩ := false_has_failed_tripling_below_twice label halve odd_step base
      (by omega) color
    exact ⟨p, pp, odd, by omega, fails⟩

/-- A near-one cofactor whose high part has an odd number of binary factors
leads to a smaller failure after exhausting the exact factor replacements. -/
theorem failed_tripling_odd_binary_valuation_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (s a : Nat) (odd_a : a % 2 = 1) (fails : FailedTripling label (1 + 32 * 4 ^ s * a)) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p ≤ 3 * 3 ^ s * a ∧ FailedTripling label p := by
  have input : 32 * 4 ^ s * a = 16 * 4 ^ s * (2 * a) := by
    calc
      _ = (16 * 2) * 4 ^ s * a := rfl
      _ = _ := by ac_rfl
  have compressed := (failed_tripling_near_one_high_part_compression label halve odd_step s (2 * a)).mp
    (by simpa only [← input] using fails)
  let b := 3 ^ s * a
  have b_odd : b % 2 = 1 := Nat.odd_iff.mp
    (((show Odd (3 : Nat) from ⟨1, rfl⟩).pow).mul (Nat.odd_iff.mpr odd_a))
  have output : 1 + 16 * 3 ^ s * (2 * a) = 64 * (b / 2) + 33 := by
    have rewrite : 16 * 3 ^ s * (2 * a) = 32 * b := by
      dsimp [b]
      calc
        _ = (16 * 2) * (3 ^ s * a) := by ac_rfl
        _ = _ := rfl
    rw [rewrite]
    omega
  obtain ⟨p, positive, odd, bound, smaller⟩ := false_triple_33_mod_64_has_failure_below
    label halve odd_step base (b / 2) (by simpa only [← output] using compressed.2)
  have b_bound : 6 * (b / 2) + 3 = 3 * b := by omega
  have desired : 3 * b = 3 * 3 ^ s * a := by dsimp [b]; ac_rfl
  rw [b_bound, desired] at bound
  exact ⟨p, positive, odd, bound, smaller⟩

theorem least_false_has_uncovered_failed_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n : Nat} (hn : 1 < n) (bad : label n = false)
    (least : ∀ m, 0 < m → m < n → label m = true) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ (3 * q = n ∨ 3 * q = 2 * n + 1) ∧ FailedTripling label q ∧
      ¬ BinaryCoveredCofactor q ∧ q % 16 ≠ 1 := by
  obtain ⟨q, positive, odd, which, fails⟩ :=
    least_false_has_failed_tripling_below_twice label halve odd_step hn bad least
  have uncovered : ¬ BinaryCoveredCofactor q := by
    intro covered
    obtain ⟨m, pm, small, same⟩ := covered_cofactor_has_smaller_representative label halve odd_step covered
    have at_triple := fails.2
    rw [same, least m pm (by omega)] at at_triple
    contradiction
  refine ⟨q, positive, odd, which, fails, uncovered, ?_⟩
  intro residue
  by_cases one : q = 1
  · have at_three : label 3 = true := by
      calc
        _ = label 5 := odd_step 1
        _ = label 8 := odd_step 2
        _ = label 4 := halve 4
        _ = label 2 := halve 2
        _ = label 1 := halve 1
        _ = true := base
    exact Bool.noConfusion (at_three.symm.trans (by simpa only [one, Nat.mul_one] using fails.2))
  · exact uncovered (cofactor_one_mod_sixteen_covered (by omega) residue)

end CollatzResearch

#print axioms CollatzResearch.covered_cofactor_has_smaller_representative
#print axioms CollatzResearch.binary_cover_count_mod_128
#print axioms CollatzResearch.binary_cover_matches_remainder
#print axioms CollatzResearch.covered_false_triple_has_smaller_failure
#print axioms CollatzResearch.one_mod_sixteen_failure_descends
#print axioms CollatzResearch.failed_tripling_odd_binary_valuation_descends
#print axioms CollatzResearch.least_false_has_uncovered_failed_tripling
