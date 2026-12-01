import TernaryFloorShadow

namespace CollatzResearch

def earlyTernaryFloorForbidden (p : Nat) : Prop :=
  p % 32 = 17 ∨ p % 32 = 23 ∨ p % 64 = 11 ∨ p % 64 = 25 ∨
    p % 128 = 59 ∨ p % 128 = 65 ∨ p % 128 = 73 ∨ p % 256 = 33

theorem two_pow_ternary_remainder_positive {a d : Nat} (denom : 0 < d) :
    0 < (2 : Nat) ^ a % 3 ^ d := by
  by_contra! no
  have zero : (2 : Nat) ^ a % 3 ^ d = 0 := by omega
  have ternary : (3 : Nat) ∣ 3 ^ d := by
    simpa only [pow_one] using Nat.pow_dvd_pow 3 (show 1 ≤ d by omega)
  have mult : 3 ∣ (2 : Nat) ^ a := ternary.trans (Nat.dvd_of_mod_eq_zero zero)
  have coprime := (show Nat.Coprime 3 2 by decide).pow_right a
  have impossible : (3 : Nat) ∣ 1 := coprime.dvd_of_dvd_mul_left (by simpa using mult)
  omega

private theorem ternary_floor_phase_has_two_denominator_places {a d : Nat}
    (denom : 0 < d) (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1)) : 2 ≤ d := by
  by_contra! small
  have one : d = 1 := by omega
  have positive := two_pow_ternary_remainder_positive (a := a) denom
  rw [one] at positive
  simp only [one, pow_one, Nat.sub_self, pow_zero] at phase positive
  omega

/-- Early comparisons exclude 31 residues modulo 256. The class
15 modulo 64 also requires a zero in the second remainder digit. -/
theorem ternary_floor_early_restrictions (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) {a d : Nat}
    (denom : 0 < d) (positive : 0 < dyadicTernaryFloor a d)
    (phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1))
    (bad : label (dyadicTernaryFloor a d) = false)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    ¬earlyTernaryFloorForbidden (dyadicTernaryFloor a d) ∧
      (dyadicTernaryFloor a d % 64 = 15 → (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 2)) := by
  let p := dyadicTernaryFloor a d
  let r := (2 : Nat) ^ a % 3 ^ d
  let digit := r / 3 ^ (d - 2)
  have d_large := ternary_floor_phase_has_two_denominator_places denom phase
  have num_size : (3 : Nat) ^ d ≤ 2 ^ a := by
    change 1 ≤ (2 : Nat) ^ a / 3 ^ d at positive
    simpa only [Nat.one_mul] using
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (3 : Nat)))).mp positive
  have a_large : 4 ≤ a := by
    have den_size : 9 ≤ (3 : Nat) ^ d := Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) d_large
    by_contra! small
    have high : (2 : Nat) ^ a ≤ 8 :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : a ≤ 3)
    omega
  have raw_one : dyadicTernaryFloor a (d - 1) = 3 * p := by
    have eq := dyadic_ternary_floor_split a (d - 1) 1
    rw [show d - 1 + 1 = d by omega, pow_one, Nat.div_eq_of_lt phase, Nat.add_zero] at eq
    exact eq
  have raw_two : dyadicTernaryFloor a (d - 2) = 9 * p + digit := by
    have eq := dyadic_ternary_floor_split a (d - 2) 2
    rwa [show d - 2 + 2 = d by omega] at eq
  have digit_bound : digit ≤ 2 := by
    have range : r < 3 ^ (d - 1) := phase
    rw [show d - 1 = (d - 2) + 1 by omega, Nat.pow_succ'] at range
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr range)
  have from_one (t : Nat) (bound : t ≤ a) :
      dyadicTernaryFloor (a - t) (d - 1) = (3 * p) / 2 ^ t := by
    rw [← dyadic_ternary_floor_prefix bound, raw_one]
  have from_two (t : Nat) (bound : t ≤ a) :
      dyadicTernaryFloor (a - t) (d - 2) = (9 * p + digit) / 2 ^ t := by
    rw [← dyadic_ternary_floor_prefix bound, raw_two]
  have bridge {stride residue coeff constant b e : Nat} {word : List OrbitMove}
      (input : p % stride = residue) (path : checkedPath (stride, residue) word = some (coeff, constant))
      (earlier : e < d)
      (floor_eq : ∀ u, p = stride * u + residue →
        dyadicTernaryFloor b e + 1 = coeff * u + constant)
      (wrong : ∀ u, let m := coeff * u + constant
        m % 8 = 5 ∨ m % 16 = 3) : False := by
    let u := p / stride
    let m := coeff * u + constant
    have start : p = stride * u + residue := by
      dsimp only [u]
      rw [← input, Nat.add_comm, Nat.mod_add_div]
    have color := checkedPath_sound label halve odd_step path u
    change label (stride * u + residue) = label m at color
    rw [← start, bad] at color
    have below := floor_eq u start
    have left_pos : 0 < dyadicTernaryFloor b e := by
      by_contra! zero
      have one : m = 1 := by omega
      rw [one, base] at color
      contradiction
    have residue_m : m % 8 = 5 ∨ m % 16 = 3 := wrong u
    have m_odd : m % 2 = 1 := by rcases residue_m with h | h <;> omega
    have same := halve (m / 2)
    rw [show 2 * (m / 2) = dyadicTernaryFloor b e by omega, smaller e earlier b left_pos] at same
    have allowed := odd_false_with_true_half_suffix label halve odd_step m_odd color.symm same.symm
    rcases residue_m with h | h <;> rcases allowed with j | j | j <;> omega
  have lower_ninth : p % 64 = 15 → r < 3 ^ (d - 2) := by
    intro residue
    by_contra! high
    have digit_lower : 1 ≤ digit := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (3 : Nat)))).mpr
      simpa only [Nat.one_mul] using high
    generalize digit_eq : digit = digit_value at digit_bound digit_lower from_two
    apply bridge (b := a - 2) (e := d - 2) (word := [.odd, .odd]) residue
      (show checkedPath (64, 15) [.odd, .odd] = some (144, 35) by decide) (by omega)
    · intro u form
      rw [from_two 2 (by omega), form]
      omega
    · intro u
      exact Or.inr (by omega)
  refine ⟨?_, lower_ninth⟩
  generalize digit_eq : digit = digit_value at digit_bound from_two
  intro excluded
  unfold earlyTernaryFloorForbidden at excluded
  rcases excluded with c | c | c | c | c | c | c | c
  · apply bridge (b := a - 2) (e := d - 1) (word := [.odd, .half]) c
      (show checkedPath (32, 17) [.odd, .half] = some (24, 13) by decide) (by omega)
    · intro u form
      rw [from_one 2 (by omega), form]
      omega
    · intro u
      exact Or.inl (by omega)
  · apply bridge (b := a - 1) (e := d - 1) (word := [.odd]) c
      (show checkedPath (32, 23) [.odd] = some (48, 35) by decide) (by omega)
    · intro u form
      rw [from_one 1 (by omega), form]
      omega
    · intro u
      exact Or.inr (by omega)
  · apply bridge (b := a - 3) (e := d - 2) (word := [.odd, .odd, .half]) c
      (show checkedPath (64, 11) [.odd, .odd, .half] = some (72, 13) by decide) (by omega)
    · intro u form
      rw [from_two 3 (by omega), form]
      omega
    · intro u
      exact Or.inl (by omega)
  · apply bridge (b := a - 2) (e := d - 1) (word := [.odd, .half]) c
      (show checkedPath (64, 25) [.odd, .half] = some (48, 19) by decide) (by omega)
    · intro u form
      rw [from_one 2 (by omega), form]
      omega
    · intro u
      exact Or.inr (by omega)
  · apply bridge (b := a - 3) (e := d - 2) (word := [.odd, .odd, .half]) c
      (show checkedPath (128, 59) [.odd, .odd, .half] = some (144, 67) by decide) (by omega)
    · intro u form
      rw [from_two 3 (by omega), form]
      omega
    · intro u
      exact Or.inr (by omega)
  · apply bridge (b := a - 4) (e := d - 2) (word := [.odd, .half, .odd, .half]) c
      (show checkedPath (128, 65) [.odd, .half, .odd, .half] = some (72, 37) by decide) (by omega)
    · intro u form
      rw [from_two 4 (by omega), form]
      omega
    · intro u
      exact Or.inl (by omega)
  · apply bridge (b := a - 3) (e := d - 2) (word := [.odd, .half, .odd]) c
      (show checkedPath (128, 73) [.odd, .half, .odd] = some (144, 83) by decide) (by omega)
    · intro u form
      rw [from_two 3 (by omega), form]
      omega
    · intro u
      exact Or.inr (by omega)
  · apply bridge (b := a - 4) (e := d - 2) (word := [.odd, .half, .odd, .half]) c
      (show checkedPath (256, 33) [.odd, .half, .odd, .half] = some (144, 19) by decide) (by omega)
    · intro u form
      rw [from_two 4 (by omega), form]
      omega
    · intro u
      exact Or.inr (by omega)

#print axioms ternary_floor_early_restrictions

end CollatzResearch
