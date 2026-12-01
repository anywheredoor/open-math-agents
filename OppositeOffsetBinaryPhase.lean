import OppositeUnitOffsetDescent
import NegativeShadowDescent

namespace CollatzResearch

private theorem opposite_offset_binary_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {h u : Nat} (positive : 0 < u) :
    let a := (2 : Nat) ^ (h + 2) * u
    let b := 3 * ((2 : Nat) ^ h * u)
    let T := (3 : Nat) ^ (h + 2) * u
    label (3 * a - 1) = label (3 * T - 1) ∧
      label (3 * b - 1) = label (T - 1) ∧ label (3 * a + 1) = label (3 * b + 1) := by
  let z := (2 : Nat) ^ h * u
  let a := (2 : Nat) ^ (h + 2) * u
  let b := 3 * z
  let T := (3 : Nat) ^ (h + 2) * u
  have lower : (shortcut^[h + 2]) (3 * a - 1) = 3 * T - 1 := by
    dsimp only [a, T]
    rw [show 3 * (2 ^ (h + 2) * u) = 2 ^ (h + 2) * (3 * u) by ac_rfl,
      all_odd_stretch (Nat.mul_pos (by decide) positive)]
    congr 1
    ac_rfl
  have partner : (shortcut^[h]) (3 * b - 1) = T - 1 := by
    dsimp only [b, z, T]
    rw [show 3 * (3 * (2 ^ h * u)) = 2 ^ h * (9 * u) by
      change 3 * (3 * (2 ^ h * u)) = 2 ^ h * ((3 * 3) * u)
      ac_rfl,
      all_odd_stretch (Nat.mul_pos (by decide) positive), pow_add]
    exact congrArg (· - 1) (Nat.mul_assoc _ _ _).symm
  have upper : (shortcut^[2]) (3 * a + 1) = 3 * b + 1 := by
    have split : a = 4 * z := by dsimp only [a, z]; rw [pow_add]; change (2 ^ h * 4) * u = 4 * (2 ^ h * u); ac_rfl
    rw [split, show 3 * (4 * z) = 4 * (3 * z) by ac_rfl, shortcut_odd_half_at_plus_one]
  have stable := shortcut_iterate_label label halve odd_step
  exact ⟨(stable _ _).symm.trans (congrArg label lower), (stable _ _).symm.trans (congrArg label partner),
    (stable _ _).symm.trans (congrArg label upper)⟩

private theorem minus_offset_phase_three (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {T : Nat} (phase : T % 4 = 3) : label (3 * T - 1) = label (T - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, T = 4 * j + 3 := ⟨T / 4, by omega⟩
  rw [show 3 * (4 * j + 3) - 1 = 12 * j + 8 by omega, show 4 * j + 3 - 1 = 4 * j + 2 by omega]
  have left := checkedPath_sound label halve odd_step (start := (12, 8)) (finish := (3, 2))
    (word := [.half, .half]) (by decide) j
  have right := checkedPath_sound label halve odd_step (start := (4, 2)) (finish := (3, 2))
    (word := [.half, .odd]) (by decide) j
  exact left.trans right.symm

private theorem minus_offset_phase_one (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {T : Nat} (phase : T % 4 = 1) : label (3 * T - 1) = label (9 * (T / 4) + 2) ∧ label (T - 1) = label (T / 4) := by
  let j := T / 4
  have form : T = 4 * j + 1 := by dsimp only [j]; omega
  change label (3 * T - 1) = label (9 * j + 2) ∧ label (T - 1) = label j
  rw [form, show 3 * (4 * j + 1) - 1 = 12 * j + 2 by omega, show 4 * j + 1 - 1 = 4 * j by omega]
  refine ⟨checkedPath_sound label halve odd_step (start := (12, 2)) (finish := (9, 2))
    (word := [.half, .odd]) (by decide) j, ?_⟩
  simpa only [affineValue, Nat.add_zero, Nat.one_mul] using
    checkedPath_sound label halve odd_step (start := (4, 0)) (finish := (1, 0))
      (word := [.half, .half]) (by decide) j

/-- At arbitrary binary depth, one phase gives a three-quarter descent.
If the other phase prevents descent, it forces an explicit comparison. -/
theorem opposite_offset_binary_phase_descent (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {h u : Nat} (positive : 0 < u) (odd : u % 2 = 1)
    (failure : OppositeUnitOffsetFailure label ((2 : Nat) ^ (h + 2) * u)) :
    let T := (3 : Nat) ^ (h + 2) * u
    OppositeUnitOffsetFailure label (3 * ((2 : Nat) ^ h * u)) ∨
      T % 4 = 1 ∧ label (T / 4) = true ∧ label (9 * (T / 4) + 2) = false := by
  let T := (3 : Nat) ^ (h + 2) * u
  obtain ⟨lower, partner, upper⟩ := opposite_offset_binary_labels label halve odd_step (h := h) positive
  change label (3 * (3 * (2 ^ h * u)) - 1) = label (T - 1) at partner
  have ternary_odd : T % 2 = 1 := by
    have odd_T : Odd T := ((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr odd)
    exact Nat.odd_iff.mp odd_T
  have lower_bad : label (3 * T - 1) = false := lower.symm.trans failure.1
  have upper_good := upper.symm.trans failure.2
  rcases (show T % 4 = 1 ∨ T % 4 = 3 by omega) with one | three
  · obtain ⟨left, right⟩ := minus_offset_phase_one label halve odd_step one
    cases good : label (T / 4) with
    | false => exact Or.inl ⟨partner.trans (right.trans good), upper_good⟩
    | true => exact Or.inr ⟨one, good, left.symm.trans lower_bad⟩
  · exact Or.inl ⟨partner.trans ((minus_offset_phase_three label halve odd_step three).symm.trans lower_bad), upper_good⟩

theorem opposite_offset_ancestor_paths (j t u : Nat) (positive : 0 < u) :
    let b := (3 : Nat) ^ j * (2 ^ t * u)
    (shortcut^[2 * j]) (3 * ((2 : Nat) ^ (2 * j + t) * u) + 1) = 3 * b + 1 ∧
      (shortcut^[j + 1]) ((2 : Nat) ^ (j + t + 1) * u - 1) = 3 * b - 1 := by
  let b := (3 : Nat) ^ j * (2 ^ t * u)
  have source : 3 * ((2 : Nat) ^ (2 * j + t) * u) = (4 : Nat) ^ j * (3 * (2 ^ t * u)) := by
    rw [pow_add (2 : Nat) (2 * j), pow_mul]
    change 3 * ((4 ^ j * 2 ^ t) * u) = _
    ac_rfl
  have finish : (3 : Nat) ^ j * (3 * (2 ^ t * u)) = 3 * b := by dsimp only [b]; ac_rfl
  constructor
  · rw [source, shortcut_odd_half_runs_at_plus_one, finish]
  · rw [show j + t + 1 = j + 1 + t by omega, pow_add (2 : Nat) (j + 1), Nat.mul_assoc,
      all_odd_stretch (Nat.mul_pos (Nat.two_pow_pos _) positive), pow_succ (3 : Nat), Nat.mul_assoc, finish]

#print axioms opposite_offset_binary_phase_descent
#print axioms opposite_offset_ancestor_paths

end CollatzResearch
