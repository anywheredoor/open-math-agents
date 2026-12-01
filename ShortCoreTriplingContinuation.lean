import UnitTripling

namespace CollatzResearch

private theorem short_core_comparison_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a b : Nat} {word : String} {charges : List AffineBranch}
    (checked : checkedComparisonWord (a, b) word = some ((3 * a, 3 * b), charges))
    (k : Nat) (fails : FailedTripling label (a * k + b)) :
    ∃ p ∈ charges, FailedTripling label (affineValue p k) :=
  checked_comparison_word_failure label halve odd_step checked k fails.1
    (by simpa only [affineValue, Nat.mul_add, Nat.mul_assoc] using fails.2)

/-- Ordinary paths join the end of each tripling comparison to the next
cofactor. Both endpoint labels are specified by the original comparison. -/
theorem short_core_tripling_chain (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat) :
    label (3456 * k + 233) = label (1536 * k + 103) ∧
      label (3 * (1536 * k + 103)) = label (432 * k + 29) ∧
      label (3 * (432 * k + 29)) = label (1944 * k + 131) ∧
      label (3 * (1944 * k + 131)) = label (3 * (3456 * k + 233)) := by
  constructor
  · exact checkedPath_sound label halve odd_step (start := (3456, 233)) (finish := (1536, 103))
      (word := [.inverseOdd, .inverseOdd]) (by decide) k
  constructor
  · rw [show 3 * (1536 * k + 103) = 4608 * k + 309 by omega]
    exact checkedPath_sound label halve odd_step (start := (4608, 309)) (finish := (432, 29))
      (word := [.odd, .half, .half, .half, .half]) (by decide) k
  constructor
  · rw [show 3 * (432 * k + 29) = 1296 * k + 87 by omega]
    exact checkedPath_sound label halve odd_step (start := (1296, 87)) (finish := (1944, 131))
      (word := [.odd]) (by decide) k
  · rw [show 3 * (1944 * k + 131) = 5832 * k + 393 by omega,
      show 3 * (3456 * k + 233) = 10368 * k + 699 by omega]
    exact checkedPath_sound label halve odd_step (start := (5832, 393)) (finish := (10368, 699))
      (word := [.odd, .half, .odd, .double, .double, .inverseOdd, .inverseOdd, .double, .inverseOdd,
        .inverseOdd]) (by decide) k

theorem short_core_tripling_failure_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat) (fails : FailedTripling label (3456 * k + 233)) :
    FailedTripling label (1944 * k + 131) ∨
      FailedTripling label (1536 * k + 103) ∨ FailedTripling label (432 * k + 29) := by
  obtain ⟨start, first, second, finish⟩ := short_core_tripling_chain label halve odd_step k
  cases b : label (1944 * k + 131) with
  | true => exact Or.inl ⟨b, finish.trans fails.2⟩
  | false =>
    cases c : label (432 * k + 29) with
    | true => exact Or.inr (Or.inr ⟨c, second.trans b⟩)
    | false => exact Or.inr (Or.inl ⟨start.symm.trans fails.1, first.trans c⟩)

theorem short_core_terminal_two_mod_eight_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (j : Nat) (fails : FailedTripling label (1944 * (8 * j + 2) + 131)) :
    FailedTripling label (5832 * j + 1507) := by
  rw [show 1944 * (8 * j + 2) + 131 = 15552 * j + 4019 by omega] at fails
  obtain ⟨p, member, bad⟩ := short_core_comparison_failure label halve odd_step
    (word := "OOHHICOHODDIIDI") (charges := [(5832, 1507)]) (by decide) j fails
  simp only [List.mem_singleton] at member
  subst p
  exact bad

private theorem short_core_equal_at_thirteen (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (3456 * (16 * j + 13) + 233) = label (3 * (3456 * (16 * j + 13) + 233)) := by
  rw [show 3456 * (16 * j + 13) + 233 = 55296 * j + 45161 by omega,
      show 3 * (55296 * j + 45161) = 165888 * j + 135483 by omega]
  have left := checkedPath_sound label halve odd_step (start := (55296, 45161)) (finish := (19683, 16076))
    (word := [.odd, .half, .odd, .odd, .odd, .odd, .half, .half, .odd, .half, .half]) (by decide) j
  have right := checkedPath_sound label halve odd_step (start := (165888, 135483)) (finish := (19683, 16076))
    (word := [.odd, .odd, .half, .odd, .odd, .half, .half, .half, .half, .half, .odd]) (by decide) j
  exact left.trans right.symm

private theorem short_core_equal_at_nine (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (j : Nat) :
    label (3456 * (32 * j + 9) + 233) = label (3 * (3456 * (32 * j + 9) + 233)) := by
  rw [show 3456 * (32 * j + 9) + 233 = 110592 * j + 31337 by omega,
      show 3 * (110592 * j + 31337) = 331776 * j + 94011 by omega]
  have left := checkedPath_sound label halve odd_step (start := (110592, 31337)) (finish := (59049, 16733))
    (word := [.odd, .half, .odd, .odd, .odd, .odd, .half, .half, .odd, .odd, .half, .half]) (by decide) j
  have right := checkedPath_sound label halve odd_step (start := (331776, 94011)) (finish := (59049, 16733))
    (word := [.odd, .odd, .half, .odd, .odd, .half, .half, .half, .half, .odd, .half, .odd]) (by decide) j
  exact left.trans right.symm

/-- The two full-orbit joins eliminate these residue classes outright. -/
theorem short_core_tripling_failure_residues (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {k : Nat} (fails : FailedTripling label (3456 * k + 233)) : k % 16 ≠ 13 ∧ k % 32 ≠ 9 := by
  constructor
  · intro bits
    have form : k = 16 * (k / 16) + 13 := by omega
    have same := short_core_equal_at_thirteen label halve odd_step (k / 16)
    rw [← form] at same
    exact Bool.noConfusion (fails.1.symm.trans (same.trans fails.2))
  · intro bits
    have form : k = 32 * (k / 32) + 9 := by omega
    have same := short_core_equal_at_nine label halve odd_step (k / 32)
    rw [← form] at same
    exact Bool.noConfusion (fails.1.symm.trans (same.trans fails.2))

#print axioms short_core_tripling_chain
#print axioms short_core_tripling_failure_descends
#print axioms short_core_terminal_two_mod_eight_descends
#print axioms short_core_tripling_failure_residues

end CollatzResearch
