import SharperTripling
import AffineOrbitPaths

namespace CollatzResearch

/-- A least failing cofactor can be excluded by comparing only its triple.
The ordinary path may end at a smaller triple or below the true-label cutoff. -/
theorem least_false_triple_rules_out_path (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {q m : Nat} (least : LeastFalseTriple label q) (positive : 0 < m)
    (enough : 2 * m + 1 < 3 * q ∨ (m % 6 = 3 ∧ m < 3 * q))
    (same : label (3 * q) = label m) : False := by
  have good : label m = true := by
    rcases enough with small | ⟨residue, lower⟩
    · exact label_true_below_half_least_false_triple label halve odd_step base least positive small
    · have m_eq : m = 3 * (m / 3) := by omega
      exact (congrArg label m_eq).trans (least.2.2.2 (m / 3) (by omega) (by omega) (by omega))
  have bad := least.2.2.1
  rw [same, good] at bad
  contradiction

/-- The ordinary comparison for `3*(486*t+91)` and its extensions remove
all but four of the twenty-seven ternary classes of the high part. -/
theorem least_false_triple_91_mod_486_residual (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (t : Nat) (least : LeastFalseTriple label (486 * t + 91)) :
    (t % 27 = 5 ∨ t % 27 = 14 ∨ t % 27 = 17 ∨ t % 27 = 23) ∧
      t % 4 ≠ 2 ∧ t % 8 ≠ 1 := by
  have first (u : Nat) : label (3 * (486 * u + 91)) = label (1024 * u + 191) := by
    rw [show 3 * (486 * u + 91) = 1458 * u + 273 by omega]
    exact ordinary_smaller_representative_273 label halve odd_step u
  have no_zero : t % 3 ≠ 0 := by
    intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 3 * u := ⟨t / 3, by omega⟩
    have route := checkedPath_sound label halve odd_step (start := (3072, 191))
        (finish := (2048, 127)) (word := [.inverseOdd]) (by decide) u
    simp only [affineValue] at route
    have same := (first (3 * u)).trans ((congrArg label (by omega :
      1024 * (3 * u) + 191 = 3072 * u + 191)).trans route)
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inl (by omega)) same
  have no_one : t % 3 ≠ 1 := by
    intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 3 * u + 1 := ⟨t / 3, by omega⟩
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inr ⟨by omega, by omega⟩) (first (3 * u + 1))
  have no_two : t % 9 ≠ 2 := by
    intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 9 * u + 2 := ⟨t / 9, by omega⟩
    have route := checkedPath_sound label halve odd_step (start := (9216, 2239))
      (finish := (12288, 2985)) (word := [.double, .inverseOdd]) (by decide) u
    simp only [affineValue] at route
    have same := (first (9 * u + 2)).trans ((congrArg label (by omega :
      1024 * (9 * u + 2) + 191 = 9216 * u + 2239)).trans route)
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inr ⟨by omega, by omega⟩) same
  have no_eight : t % 27 ≠ 8 := by
    intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 27 * u + 8 := ⟨t / 27, by omega⟩
    have route := checkedPath_sound label halve odd_step (start := (27648, 8383))
      (finish := (16384, 4967)) (word := [.double, .inverseOdd, .inverseOdd, .inverseOdd]) (by decide) u
    simp only [affineValue] at route
    have same := (first (27 * u + 8)).trans ((congrArg label (by omega :
      1024 * (27 * u + 8) + 191 = 27648 * u + 8383)).trans route)
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inl (by omega)) same
  have no_twenty_six : t % 27 ≠ 26 := by
    intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 27 * u + 26 := ⟨t / 27, by omega⟩
    have route := checkedPath_sound label halve odd_step (start := (27648, 26815))
      (finish := (24576, 23835)) (word := [.double, .inverseOdd, .inverseOdd]) (by decide) u
    simp only [affineValue] at route
    have same := (first (27 * u + 26)).trans ((congrArg label (by omega :
      1024 * (27 * u + 26) + 191 = 27648 * u + 26815)).trans route)
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inr ⟨by omega, by omega⟩) same
  refine ⟨?_, ?_, ?_⟩
  · have mod_three := Nat.mod_mod_of_dvd t (by decide : 3 ∣ 27)
    have mod_nine := Nat.mod_mod_of_dvd t (by decide : 9 ∣ 27)
    have mod_bound := Nat.mod_lt t (by decide : 0 < 27)
    omega
  · intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 4 * u + 2 := ⟨t / 4, by omega⟩
    have same := checkedPath_sound label halve odd_step (start := (5832, 3189))
      (finish := (2187, 1196)) (word := [.odd, .half, .half]) (by decide) u
    simp only [affineValue] at same
    have head : 3 * (486 * (4 * u + 2) + 91) = 5832 * u + 3189 := by omega
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inl (by omega)) ((congrArg label head).trans same)
  · intro residue
    obtain ⟨u, rfl⟩ : ∃ u, t = 8 * u + 1 := ⟨t / 8, by omega⟩
    have same := checkedPath_sound label halve odd_step (start := (11664, 1731))
      (finish := (4374, 649)) (word := [.odd, .odd, .half, .half, .inverseOdd]) (by decide) u
    simp only [affineValue] at same
    have head : 3 * (486 * (8 * u + 1) + 91) = 11664 * u + 1731 := by omega
    exact least_false_triple_rules_out_path label halve odd_step base least
      (by omega) (Or.inl (by omega)) ((congrArg label head).trans same)

end CollatzResearch

#print axioms CollatzResearch.least_false_triple_rules_out_path
#print axioms CollatzResearch.least_false_triple_91_mod_486_residual
