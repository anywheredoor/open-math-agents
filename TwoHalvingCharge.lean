import AffineDescentObstruction

namespace CollatzResearch

private theorem odd_shift_ternary_dvd {n x y : Nat} (shift : 2 ^ n * y = 3 ^ n * x) : 3 ^ n ∣ y :=
  coprime_ternary_power_transfer (by rw [shift]; exact Nat.dvd_mul_right _ _)

private theorem odd_shift_factorization {n x y : Nat} (shift : 2 ^ n * y = 3 ^ n * x) :
    ∃ u, x = 2 ^ n * u ∧ y = 3 ^ n * u := by
  have right : (2 : Nat) ^ n ∣ 3 ^ n * x := by rw [← shift]; exact Nat.dvd_mul_right _ _
  obtain ⟨u, factorization⟩ := (((show Nat.Coprime 2 3 by decide).pow_left n).pow_right n).dvd_of_dvd_mul_left right
  rw [factorization, Nat.mul_left_comm (3 ^ n) (2 ^ n)] at shift
  exact ⟨u, factorization, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) shift⟩

private theorem second_compression_from_27 {x : Nat} (positive : 0 < x) (multiple : 27 ∣ 2 * x - 1) :
    HasKnownUnitCompression x := by
  exact ⟨4 * (2 * x - 1) / 9 - 1, by omega, Or.inr (by omega)⟩

/-- The exact smaller charge when the two halvings are separated by one
odd shortcut and neither of the earlier compressions applies. -/
def SeparatedTwoHalvingCharge (k x s p : Nat) : Prop :=
  ∃ a u, 0 < u ∧ s = k + a + 4 ∧ p = 2 ^ (a + 3) * u - 1 ∧ (3 ^ (a + 2) * u) % 8 = 1 ∧
    3 ^ (a + 4) ∣ 8 * x - 7 ∧ 2 ^ (a + 3) * (8 * x - 7) = 3 ^ (a + 4) * (p + 1)

def JoiningTwoHalvingCharge (s p : Nat) : Prop :=
  ∃ a u, 0 < u ∧ a + 3 ≤ s ∧ p = 2 ^ (a + 3) * u - 1 ∧ (3 ^ (a + 2) * u) % 4 = 3

/-- Outside the known compressions, exactly two halves either give an
ordinary orbit join or force the new separated-halving residue. -/
theorem two_halving_trace_outside_known_compressions {k v s p : Nat} (vp : 0 < v)
    (odd : p % 2 = 1) (surplus : k + 4 ≤ s)
    (trace : AffineShiftSteps (p + 1) (3 ^ k * v) s 2)
    (unknown : ¬ HasKnownUnitCompression (2 ^ k * v)) :
    JoiningTwoHalvingCharge s p ∨ SeparatedTwoHalvingCharge k (2 ^ k * v) s p := by
  obtain ⟨a, m, b, j, f, g, y, ap, count, initial, half1, middle, half2, final⟩ := trace.two_halves (by omega)
  let x := 2 ^ k * v
  have xp : 0 < x := Nat.mul_pos (Nat.two_pow_pos _) vp
  have b_le : b ≤ k + 1 := by
    by_contra too_large
    have power : (3 : Nat) ^ (k + 2) ∣ 3 ^ b := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
    have multiple := power.trans (odd_shift_ternary_dvd final)
    rw [pow_add (3 : Nat) k 2, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3))] at multiple
    have nine : 9 ∣ x := Nat.dvd_mul_left_of_dvd multiple _
    exact unknown (known_compression_of_shift_residue xp (by omega))
  obtain ⟨u, u_form, j_form⟩ := odd_shift_factorization initial
  have up : 0 < u := by
    by_contra no
    have zero : u = 0 := by omega
    simp [zero] at u_form
  have factor (n : Nat) (a_eq : n + 3 = a) : j = 3 * (3 ^ (n + 2) * u) := by
    rw [j_form, ← a_eq, pow_succ' (3 : Nat) (n + 2), Nat.mul_assoc]
  by_cases consecutive : m = 0
  · have aj : 3 ≤ a := by omega
    let n := a - 3
    have na : n + 3 = a := by omega
    have joined : g = f := by simpa [consecutive] using middle
    have jm : j % 4 = 1 := by omega
    have residue : (3 ^ (n + 2) * u) % 4 = 3 := by
      rw [factor n na] at jm
      omega
    exact Or.inl ⟨n, u, up, by omega, by rw [na]; omega, residue⟩
  · have g3 : 3 ∣ g :=
      ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mpr (by omega : 1 ≤ m)).trans
        (odd_shift_ternary_dvd middle)
    have ymod : y % 3 = 2 := by omega
    have b_ge : k ≤ b := by
      by_contra early
      have power : (3 : Nat) ^ (b + 1) ∣ 3 ^ k :=
        (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
      have multiple : (3 : Nat) ^ (b + 1) ∣ 2 ^ b * (3 ^ k * v) :=
        Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd power v) _
      rw [final, pow_succ (3 : Nat), Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3))] at multiple
      omega
    have b_eq : b = k := by
      by_contra later
      have next : b = k + 1 := by omega
      have relation := all_odd_centered_cancel (k := k) (j := 1) (v := v) (c := y) (by rw [← next]; exact final)
      change 2 * x = 3 * y at relation
      exact unknown ⟨y - 1, by omega, Or.inl (by omega)⟩
    have y_eq : y = x := by
      have eq := all_odd_centered_cancel (k := k) (j := 0) (v := v) (c := y) (by rw [b_eq] at final; exact final)
      simpa only [x, pow_zero, Nat.one_mul] using eq.symm
    have m_eq : m = 1 := by
      by_contra many
      by_cases two : m = 2
      · have j3 : 3 ∣ j :=
          ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mpr (by omega : 1 ≤ a)).trans
            (odd_shift_ternary_dvd initial)
        rw [two] at middle
        change 4 * g = 9 * f at middle
        exact unknown ⟨f - 1, by omega, Or.inr (by omega)⟩
      · have power : (3 : Nat) ^ 3 ∣ 3 ^ m := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
        have g27 : 27 ∣ g := power.trans (odd_shift_ternary_dvd middle)
        exact unknown (second_compression_from_27 xp (by omega))
    have aj : 3 ≤ a := by omega
    let n := a - 3
    have na : n + 3 = a := by omega
    rw [m_eq] at middle
    change 2 * g = 3 * f at middle
    have link : 8 * x - 7 = 3 * j := by omega
    have linked : 2 ^ a * (8 * x - 7) = 3 ^ (a + 1) * (p + 1) := by
      rw [link, ← Nat.mul_left_comm 3 (2 ^ a), initial, pow_succ (3 : Nat), Nat.mul_left_comm 3 (3 ^ a), Nat.mul_assoc]
    have power : 3 ^ (a + 1) ∣ 8 * x - 7 := coprime_ternary_power_transfer (by
      rw [linked]
      exact Nat.dvd_mul_right _ _)
    have residue : (3 ^ (n + 2) * u) % 8 = 1 := by
      rw [factor n na] at link
      omega
    refine Or.inr ⟨n, u, up, by omega, by rw [na]; omega, residue, ?_, ?_⟩
    · simpa only [show n + 4 = a + 1 by omega] using power
    · simpa only [na, show n + 4 = a + 1 by omega] using linked

private theorem affine_odd_prefix_two_halves_join (n r u : Nat) (rp : 0 < r) (up : 0 < u)
    (residue : (3 ^ (n + 2) * u) % 4 = 3) :
    ∃ word, checkedPath (2 ^ (n + 3) * (4 * r), 2 ^ (n + 3) * u - 1) word =
      some (3 * (2 ^ (n + 3) * (4 * r)), 3 * (2 ^ (n + 3) * u - 1)) := by
  let d := 3 ^ (n + 2) * r
  let z := 3 ^ (n + 2) * u
  let w := z / 4
  have zp : z = 4 * w + 3 := by change z % 4 = 3 at residue; dsimp [w]; omega
  have third_phase (x : Nat) : 3 ^ n * (9 * x) = 3 ^ (n + 2) * x := by
    rw [pow_add (3 : Nat) n 2, Nat.mul_assoc]
    rfl
  have first_phase (x : Nat) : 3 ^ (n + 3) * x = 3 * (3 ^ (n + 2) * x) := by
    rw [show (3 : Nat) ^ (n + 3) = 3 * 3 ^ (n + 2) from pow_succ' 3 (n + 2), Nat.mul_assoc]
  have first_mid : (3 ^ (n + 3) * (4 * r), 3 ^ (n + 3) * u - 1) = affineSubstitute (12, 8) d w := by
    apply Prod.ext
    · change 3 ^ (n + 3) * (4 * r) = 12 * d
      rw [first_phase]
      dsimp only [d]
      change 3 * (3 ^ (n + 2) * (4 * r)) = (3 * 4) * (3 ^ (n + 2) * r)
      ac_rfl
    · change 3 ^ (n + 3) * u - 1 = 12 * w + 8
      rw [first_phase]
      change 3 * z - 1 = 12 * w + 8
      omega
  have third_mid : (3 ^ n * (9 * (4 * r)), 3 ^ n * (9 * u) - 1) = affineSubstitute (4, 2) d w := by
    apply Prod.ext
    · change 3 ^ n * (9 * (4 * r)) = 4 * d
      rw [third_phase]
      dsimp only [d]
      ac_rfl
    · change 3 ^ n * (9 * u) - 1 = 4 * w + 2
      rw [third_phase]
      change z - 1 = 4 * w + 2
      omega
  have first_checked : checkedPath (12, 8) [.half, .half] = some (3, 2) := by decide
  have third_checked : checkedPath (4, 2) [.half, .odd] = some (3, 2) := by decide
  have dp : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) rp
  obtain ⟨e, en⟩ := affine_normal_form_exists (branch := affineSubstitute (3, 2) d w)
    (show 0 < 3 * d by omega)
  have first_norm := (affine_normalizes_along_path (checked_path_substitute first_checked d w)).mpr en
  have third_norm := (affine_normalizes_along_path (checked_path_substitute third_checked d w)).mpr en
  have pos : 0 < (2 : Nat) ^ (n + 3) * (4 * r) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  apply (affine_path_iff_same_normal_form pos).mpr
  exact ⟨e, (affine_normalizes_after_all_odd_prefix _ _ _ up).mpr (first_mid.symm ▸ first_norm),
    (affine_normalizes_after_odd_triple_prefix _ _ _ up).mpr (third_mid.symm ▸ third_norm)⟩

theorem joining_two_halving_charge_has_ordinary_path {branch : AffineBranch} {i s d : Nat} (counts : s + 2 = i)
    (slope : branch.1 = 2 ^ i * 3 ^ d) (joining : JoiningTwoHalvingCharge s branch.2) :
    ∃ word, checkedPath branch word = some (3 * branch.1, 3 * branch.2) := by
  obtain ⟨a, u, up, small, base, residue⟩ := joining
  let r := 2 ^ (i - (a + 5)) * 3 ^ d
  have rp : 0 < r := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0 < 3))
  have split : (a + 3) + 2 + (i - (a + 5)) = i := by omega
  have form : branch = (2 ^ (a + 3) * (4 * r), 2 ^ (a + 3) * u - 1) := by
    apply Prod.ext
    · change branch.1 = 2 ^ (a + 3) * (4 * r)
      rw [slope]
      conv_lhs => rw [← split, pow_add, pow_add]
      dsimp only [r]
      change (2 ^ (a + 3) * 4) * 2 ^ (i - (a + 5)) * 3 ^ d = 2 ^ (a + 3) * (4 * (2 ^ (i - (a + 5)) * 3 ^ d))
      simp only [Nat.mul_assoc]
    · exact base
  rw [form]
  exact affine_odd_prefix_two_halves_join a r u rp up residue

private theorem at_most_two_halves_for_six_digits {i s d k l : Nat} (least : k ≤ s) (extra : 0 < d)
    (total : s + d = k + l) (precision : l ≤ 6) (budget : (2 : Nat) ^ (i - k) ≤ 3 ^ (s - k)) :
    i ≤ s + 2 := by
  by_contra many
  have exponent : s - k + 3 ≤ i - k := by omega
  have too_small := (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) exponent).trans budget
  have numeric : ∀ n : Fin 6, (3 : Nat) ^ n.val < 2 ^ (n.val + 3) := by decide
  exact (Nat.not_le_of_gt (numeric ⟨s - k, by omega⟩)) too_small

/-- By the sixth ternary digit, any successful word outside the known
compressions must reach the separated-halving case after ordinary joins
have been bypassed. -/
theorem six_digit_word_has_separated_tail (k v l : Nat) (vp : 0 < v) (precision : l ≤ 6)
    (word : HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)) :
    let q : AffineBranch := (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)
    HasKnownUnitCompression (2 ^ (k + 3) * v) ∨
      ∃ c s d, 0 < d ∧ s + d = k + 3 + l ∧ c.1 = 2 ^ (s + 2) * 3 ^ d ∧ c.2 % 3 ≠ 0 ∧
        (∃ ordinary, checkedPath (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1) ordinary = some c) ∧
        SeparatedTwoHalvingCharge (k + 3) (2 ^ (k + 3) * v) s c.2 ∧
        0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧ c.1 ≤ q.1 ∧ c.2 < q.2 ∧
        HasRankedUnitComparison q (3 * c.1, 3 * c.2) (3 * q.1, 3 * q.2) := by
  dsimp only
  by_cases known : HasKnownUnitCompression (2 ^ (k + 3) * v)
  · exact Or.inl known
  obtain ⟨proof, charges, guards, accepted⟩ := word
  let skip (c : AffineBranch) := ∃ ordinary, checkedPath c ordinary = some (3 * c.1, 3 * c.2)
  have split_word := checked_comparison_word_split_skipping skip (fun _ proof => proof) accepted
  have odd_three (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have source := normalizes_all_odd_pair (k + 3) (3 ^ l) v (odd_three l) vp
  rcases split_word with ⟨ordinary, checked⟩ | ⟨c, member, essential, ⟨ordinary, checked⟩, tail, remaining, tail_ok, subset⟩
  · have end_normal := (affine_normalizes_along_path checked).mp source
    have third := triple_all_odd_normal_form k (3 ^ l) v (odd_three l) vp
    have same := congrArg Prod.fst (affine_normal_form_unique end_normal third)
    change (3 : Nat) ^ (k + 3) * 3 ^ l = 3 ^ k * (9 * 3 ^ l) at same
    rw [pow_add (3 : Nat) k 3, Nat.mul_assoc] at same
    have cancelled := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) same
    change 27 * (3 : Nat) ^ l = 9 * 3 ^ l at cancelled
    have positive : 0 < (3 : Nat) ^ l := Nat.pow_pos (by decide)
    omega
  · have c_normal := (affine_normalizes_along_path checked).mp source
    obtain ⟨positive, sixth, unit, bound, smaller⟩ := guards c member
    have normal : AffineNormalizes c (3 ^ (k + 3 + l), 3 ^ (k + 3) * v - 1) := by
      rw [pow_add (3 : Nat) (k + 3) l]
      exact c_normal
    have split := unit_charge_compression_or_multiple_halves vp positive (by omega) (by omega) (by omega)
      bound smaller normal
    obtain ⟨i, s, d, least, halves, extra, total, slope, budget⟩ := split.resolve_left known
    have i_eq : s + 2 = i := by
      have upper := at_most_two_halves_for_six_digits least extra total precision budget
      omega
    have shifted := affine_normalization_counted_trace normal slope (by rw [total])
    have offset_pos : 0 < (3 : Nat) ^ (k + 3) * v := Nat.mul_pos (Nat.pow_pos (by decide)) vp
    change AffineShiftSteps (c.2 + 1) (3 ^ (k + 3) * v - 1 + 1) s (i - s) at shifted
    rw [show i - s = 2 by omega, show 3 ^ (k + 3) * v - 1 + 1 = 3 ^ (k + 3) * v by omega] at shifted
    rcases two_halving_trace_outside_known_compressions vp (by omega)
        (multiple_halves_need_extra_odd_steps least halves budget) shifted known with join | separated
    · exact (essential (joining_two_halving_charge_has_ordinary_path i_eq slope join)).elim
    · exact Or.inr ⟨c, s, d, extra, total, by rw [i_eq]; exact slope, by omega, ⟨ordinary, checked⟩, separated,
        positive, sixth, unit, bound, smaller, tail, remaining, fun c hc => guards c (subset hc), tail_ok⟩

theorem six_digit_word_requires_separated_halves (k v l : Nat) (vp : 0 < v) (precision : l ≤ 6)
    (word : HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)) :
    HasKnownUnitCompression (2 ^ (k + 3) * v) ∨
      ∃ c s d, 0 < d ∧ s + d = k + 3 + l ∧ c.1 = 2 ^ (s + 2) * 3 ^ d ∧ c.2 % 3 ≠ 0 ∧
        (∃ ordinary, checkedPath (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1) ordinary = some c) ∧
        SeparatedTwoHalvingCharge (k + 3) (2 ^ (k + 3) * v) s c.2 := by
  rcases six_digit_word_has_separated_tail k v l vp precision word with known | more
  · exact Or.inl known
  · obtain ⟨c, s, d, extra, total, slope, unit, ordinary, separated, _⟩ := more
    exact Or.inr ⟨c, s, d, extra, total, slope, unit, ordinary, separated⟩

theorem six_digit_word_requires_compression_or_negative_eighth (k v l : Nat) (vp : 0 < v) (precision : l ≤ 6)
    (word : HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)) :
    HasKnownUnitCompression (2 ^ (k + 3) * v) ∨ 81 ∣ 8 * (2 ^ (k + 3) * v) - 7 := by
  rcases six_digit_word_requires_separated_halves k v l vp precision word with known | separated
  · exact Or.inl known
  · obtain ⟨_, _, _, _, _, _, _, _, a, _, _, _, _, _, power, _⟩ := separated
    have low : (3 : Nat) ^ 4 ∣ 3 ^ (a + 4) := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
    exact Or.inr (low.trans power)

end CollatzResearch

#print axioms CollatzResearch.two_halving_trace_outside_known_compressions
#print axioms CollatzResearch.joining_two_halving_charge_has_ordinary_path
#print axioms CollatzResearch.six_digit_word_requires_compression_or_negative_eighth
