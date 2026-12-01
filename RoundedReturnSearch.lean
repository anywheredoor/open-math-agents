import RoundedTernaryOrbit

namespace CollatzResearch

def roundedReturnAt (p t : Nat) : Bool :=
  let r := p % 2 ^ t
  decide (0 < t ∧ (3 : Nat) ^ oddSteps t r + shortcutAffineIntercept r t ≤ 2 ^ t)

def roundedReturnBy (h p : Nat) : Bool :=
  (List.range (h + 1)).any (roundedReturnAt p)

private theorem shortcut_iterates_positive {p : Nat} (positive : 0 < p) (t : Nat) :
    0 < (shortcut^[t]) p := by
  induction t with
  | zero => exact positive
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let y := (shortcut^[t]) p
    change 0 < shortcut y
    change 0 < y at ih
    unfold shortcut
    split <;> omega

/-- A false ceiling minimum avoids every detected return, including
prefixes that would consume all of its ternary exponent. -/
theorem rounded_minimum_avoids_return_by (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d h p : Nat} (anchor : DyadicTernaryRounded a d p)
    (above : (2 : Nat) ^ a < 3 ^ d * p) (odd : p % 2 = 1)
    (clock : h ≤ a) (bad : label p = false)
    (smaller : ∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → label n = true) :
    roundedReturnBy h p = false := by
  cases tested : roundedReturnBy h p
  · rfl
  · unfold roundedReturnBy at tested
    obtain ⟨t, member, detected⟩ := List.any_eq_true.mp tested
    have t_bound : t ≤ h := Nat.le_of_lt_succ (List.mem_range.mp member)
    have detected : 0 < t ∧ (3 : Nat) ^ oddSteps t (p % 2 ^ t) +
        shortcutAffineIntercept (p % 2 ^ t) t ≤ 2 ^ t := of_decide_eq_true detected
    obtain ⟨_, endpoint⟩ := rounded_ceiling_residue_return anchor above (t_bound.trans clock) rfl detected.2
    have used : 0 < oddSteps t p := (shortcut_intercept_after_first_odd odd detected.1).1
    have earlier : d - oddSteps t p < d := by omega
    have good := smaller _ _ _ earlier (shortcut_iterates_positive (by omega) t) endpoint
    rw [(shortcut_iterate_label label halve odd_step t p).trans bad] at good
    contradiction

/-- Every live shortcut clock of a false ceiling minimum has scaled
offset at least one, even beyond exhaustion of the ternary exponent. -/
theorem rounded_minimum_gap_bound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d p t : Nat} (above : (2 : Nat) ^ a < 3 ^ d * p) (odd : p % 2 = 1)
    (tick : 0 < t) (clock : t ≤ a) (bad : label p = false)
    (smaller : ∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → label n = true) :
    (2 : Nat) ^ t * 3 ^ d ≤
      3 ^ oddSteps t p * (3 ^ d * p - 2 ^ a) + 3 ^ d * shortcutAffineIntercept p t := by
  by_contra! returns
  obtain ⟨_, endpoint⟩ := rounded_ceiling_iterate_returns_at_gap above clock returns
  have used : 0 < oddSteps t p := (shortcut_intercept_after_first_odd odd tick).1
  have earlier : d - oddSteps t p < d := by omega
  have good := smaller _ _ _ earlier (shortcut_iterates_positive (by omega) t) endpoint
  rw [(shortcut_iterate_label label halve odd_step t p).trans bad] at good
  contradiction

/-- The decision depends only on the binary residue at the full scan depth. -/
theorem rounded_return_by_binary_residue (h p : Nat) :
    roundedReturnBy h (p % 2 ^ h) = roundedReturnBy h p := by
  unfold roundedReturnBy
  have agrees (t : Nat) (member : t ∈ List.range (h + 1)) :
      roundedReturnAt (p % 2 ^ h) t = roundedReturnAt p t := by
    have divides : (2 : Nat) ^ t ∣ 2 ^ h := Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ (List.mem_range.mp member))
    unfold roundedReturnAt
    rw [Nat.mod_mod_of_dvd _ divides]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨t, member, yes⟩
    exact ⟨t, member, (agrees t member).symm ▸ yes⟩
  · rintro ⟨t, member, yes⟩
    exact ⟨t, member, (agrees t member) ▸ yes⟩

#print axioms rounded_minimum_avoids_return_by
#print axioms rounded_minimum_gap_bound

end CollatzResearch
