import OddNineTriplingPrefixes

namespace CollatzResearch

private theorem half_powers_preserve_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (s n : Nat) : label ((2 : Nat) ^ s * n) = label n := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ' (2 : Nat), Nat.mul_assoc, halve, ih]

private theorem triple_prefix_five_coordinate {x v : Nat} (coordinate : 9 * x + 5 = 4 * v)
    (label : Nat → Bool) (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) : label x = label v := by
  have start : x = 4 * (x / 4) + 3 := by omega
  have finish : v = 9 * (x / 4) + 8 := by omega
  rw [start, finish]
  exact checkedPath_sound label halve odd_step (start := (4, 3)) (finish := (9, 8))
    (word := [.odd, .odd]) (by decide) (x / 4)

private theorem triple_prefix_seven_coordinate {x v : Nat} (coordinate : 9 * x + 7 = 8 * v)
    (label : Nat → Bool) (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) : label x = label v := by
  have start : x = 8 * (x / 8) + 1 := by omega
  have finish : v = 9 * (x / 8) + 2 := by omega
  rw [start, finish]
  exact checkedPath_sound label halve odd_step (start := (8, 1)) (finish := (9, 2))
    (word := [.odd, .half, .odd]) (by decide) (x / 8)

/-- The first five proper prefixes have one label. The sixth has the label of the core. -/
theorem odd_nine_triple_short_prefix_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {p w : Nat}
    (coordinate : 9 * p + 23 = 64 * w) (depth : 4 ∣ w) :
    label (p / 64) = label w ∧
      ∀ j, 1 ≤ j → j ≤ 5 → label (p / (2 : Nat) ^ j) = label (w / 2 + 1) := by
  have p_form : p = 64 * (p / 64) + 33 := by omega
  have w_form : w = 9 * (p / 64) + 5 := by omega
  have w_mod : w % 4 = 0 := Nat.mod_eq_zero_of_dvd depth
  have quarter : 9 * (p / 64) + 5 = 4 * (w / 4) := by omega
  have quarter_label : label w = label (w / 4) :=
    (congrArg label (show w = 2 * (2 * (w / 4)) by omega)).trans
      ((halve (2 * (w / 4))).trans (halve (w / 4)))
  have core : label (p / 64) = label w :=
    (triple_prefix_five_coordinate quarter label halve odd_step).trans quarter_label.symm
  have fifth : label (2 * (p / 64) + 1) = label (w / 2 + 1) := by
    let t := (p / 64) / 4
    have k_form : p / 64 = 4 * t + 3 := by omega
    rw [show 2 * (p / 64) + 1 = 8 * t + 7 by omega, show w / 2 + 1 = 18 * t + 17 by omega]
    exact checkedPath_sound label halve odd_step (start := (8, 7)) (finish := (18, 17))
      (word := [.odd, .odd]) (by decide) t
  refine ⟨core, ?_⟩
  intro j positive bound
  have aligned : p / 2 ^ j = 2 ^ (5 - j) * (2 * (p / 64) + 1) := by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [aligned]
  exact (half_powers_preserve_label label halve _ _).trans fifth

theorem odd_nine_triple_depth_five_triple_label (label : Nat → Bool)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {p w : Nat}
    (coordinate : 9 * p + 23 = 64 * w) : label (3 * (p / 32)) = label w := by
  have p_form : p = 64 * (p / 64) + 33 := by omega
  have w_form : w = 9 * (p / 64) + 5 := by omega
  have link := odd_step (3 * (p / 64) + 1)
  rw [show 2 * (3 * (p / 64) + 1) + 1 = 3 * (p / 32) by omega,
    show 3 * (3 * (p / 64) + 1) + 2 = w by omega] at link
  exact link

/-- Farther proper prefixes at depths zero or one modulo six return to the dyadic core. -/
theorem odd_nine_triple_periodic_prefix_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {p u H j : Nat}
    (scale : 9 * p + 23 = (2 : Nat) ^ (H + 6) * u) (far : 6 ≤ j) (room : j ≤ H + 2)
    (bits : j % 6 = 0 ∨ j % 6 = 1) : label (p / (2 : Nat) ^ j) = label u := by
  let K := H + 2 - j
  have factor : 9 * p + 23 = (2 : Nat) ^ (j + (K + 4)) * u := by
    rwa [show j + (K + 4) = H + 6 by omega]
  have guard : 23 < 9 + (2 : Nat) ^ j := by
    have powers : (2 : Nat) ^ 6 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) far
    omega
  obtain ⟨r, bound, r_mod, coordinate⟩ := scaled_binary_prefix_coordinate factor guard (by decide)
  have d_mod := two_pow_mod_of_period (by decide : (2 : Nat) ^ 6 ≡ 1 [MOD 9]) j
  rcases bits with zero | one
  · rw [zero, pow_zero] at d_mod
    rw [Nat.mul_mod, d_mod, Nat.mod_eq_of_lt bound] at r_mod
    have selected : r = 5 := by omega
    rw [selected, show K + 4 = 2 + (K + 2) by omega, pow_add, Nat.mul_assoc] at coordinate
    exact (triple_prefix_five_coordinate coordinate label halve odd_step).trans
      (half_powers_preserve_label label halve _ _)
  · rw [one, pow_one] at d_mod
    rw [Nat.mul_mod, d_mod, Nat.mod_eq_of_lt bound] at r_mod
    have selected : r = 7 := by omega
    rw [selected, show K + 4 = 3 + (K + 1) by omega, pow_add, Nat.mul_assoc] at coordinate
    exact (triple_prefix_seven_coordinate coordinate label halve odd_step).trans
      (half_powers_preserve_label label halve _ _)

#print axioms odd_nine_triple_short_prefix_labels
#print axioms odd_nine_triple_depth_five_triple_label
#print axioms odd_nine_triple_periodic_prefix_label

end CollatzResearch
