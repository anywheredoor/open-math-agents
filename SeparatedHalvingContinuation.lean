import SixDigitResidues

namespace CollatzResearch

private theorem interleaved_prefix_normal_forms {e : AffineBranch} (a r u w : Nat) (up : 0 < u)
    (base : 3 ^ (a + 2) * u = 8 * w + 1) :
    let p : AffineBranch := (2 ^ (a + 3) * (8 * r), 2 ^ (a + 3) * u - 1)
    let d := 3 ^ (a + 2) * r
    (AffineNormalizes p e ↔ AffineNormalizes (9 * d, 9 * w + 1) e) ∧
      (AffineNormalizes (3 * p.1, 3 * p.2) e ↔ AffineNormalizes (d, w) e) := by
  let d := 3 ^ (a + 2) * r
  have left_power (y : Nat) : 3 ^ (a + 3) * y = 3 * (3 ^ (a + 2) * y) := by
    rw [show (3 : Nat) ^ (a + 3) = 3 * 3 ^ (a + 2) from pow_succ' 3 (a + 2), Nat.mul_assoc]
  have right_power (y : Nat) : 3 ^ a * (9 * y) = 3 ^ (a + 2) * y := by
    rw [pow_add (3 : Nat) a 2, Nat.mul_assoc]
    rfl
  have left_mid : (3 ^ (a + 3) * (8 * r), 3 ^ (a + 3) * u - 1) = affineSubstitute (24, 2) d w := by
    apply Prod.ext
    · change 3 ^ (a + 3) * (8 * r) = 24 * d
      rw [left_power]
      dsimp only [d]
      change 3 * (3 ^ (a + 2) * (8 * r)) = (3 * 8) * (3 ^ (a + 2) * r)
      ac_rfl
    · change 3 ^ (a + 3) * u - 1 = 24 * w + 2
      rw [left_power, base]
      omega
  have right_mid : (3 ^ a * (9 * (8 * r)), 3 ^ a * (9 * u) - 1) = affineSubstitute (8, 0) d w := by
    apply Prod.ext
    · change 3 ^ a * (9 * (8 * r)) = 8 * d
      rw [right_power]
      dsimp only [d]
      ac_rfl
    · change 3 ^ a * (9 * u) - 1 = 8 * w + 0
      rw [right_power, base]
      omega
  have left_check : checkedPath (24, 2) [.half, .odd, .half] = some (9, 1) := by decide
  have right_check : checkedPath (8, 0) [.half, .half, .half] = some (1, 0) := by decide
  constructor
  · have tail := affine_normalizes_along_path (checked_path_substitute left_check d w) (endpt := e)
    rw [← left_mid] at tail
    exact (affine_normalizes_after_all_odd_prefix (a + 3) (8 * r) u up).trans tail
  · have tail := affine_normalizes_along_path (checked_path_substitute right_check d w) (endpt := e)
    rw [← right_mid] at tail
    have tail' : AffineNormalizes (3 ^ a * (9 * (8 * r)), 3 ^ a * (9 * u) - 1) e ↔ AffineNormalizes (d, w) e := by
      simpa only [affineSubstitute, Prod.fst, Prod.snd, Nat.one_mul, Nat.add_zero] using tail
    exact (affine_normalizes_after_odd_triple_prefix a (8 * r) u up).trans tail'

/-- The cofactor arm of a separated charge returns to the original source.
The triple arm reaches the affine branch whose value is `(q-1)/9`. -/
theorem separated_charge_ordinary_paths {k l v s d : Nat} {c : AffineBranch}
    (fit : s + d = k + l) (slope : c.1 = 2 ^ (s + 2) * 3 ^ d)
    (shape : SeparatedTwoHalvingCharge k (2 ^ k * v) s c.2) :
    ∃ w : AffineBranch,
      0 < w.1 ∧ 2 ^ k * 3 ^ l = 9 * w.1 ∧ 2 ^ k * v - 1 = 9 * w.2 + 1 ∧
      (∃ word, checkedPath (2 ^ k * 3 ^ l, 2 ^ k * v - 1) word = some c) ∧
      (∃ word, checkedPath (3 * c.1, 3 * c.2) word = some w) ∧
      (∃ word, checkedPath w word = some (3 * c.1, 3 * c.2)) := by
  obtain ⟨a, u, up, clock, c_base, residue, _, relation⟩ := shape
  let r := 2 ^ k * 3 ^ d
  let z := 3 ^ (a + 2) * u
  let w := z / 8
  let m := 3 ^ (a + 2) * r
  have r_pos : 0 < r := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0 < 3))
  have m_pos : 0 < m := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) r_pos
  have z_fit : z = 8 * w + 1 := by change z % 8 = 1 at residue; dsimp only [w]; omega
  have c_slope : c.1 = 2 ^ (a + 3) * (8 * r) := by
    rw [slope, show s + 2 = (a + 3) + (3 + k) by omega, pow_add (2 : Nat) (a + 3), pow_add (2 : Nat) 3 k]
    change (2 ^ (a + 3) * (8 * 2 ^ k)) * 3 ^ d = 2 ^ (a + 3) * (8 * (2 ^ k * 3 ^ d))
    simp only [Nat.mul_assoc]
  have source_slope : (2 : Nat) ^ k * 3 ^ l = 9 * m := by
    have total : (2 + (a + 2)) + d = l := by omega
    rw [← total, pow_add (3 : Nat) (2 + (a + 2)) d, pow_add (3 : Nat) 2 (a + 2)]
    dsimp only [m, r]
    change 2 ^ k * ((9 * 3 ^ (a + 2)) * 3 ^ d) = 9 * (3 ^ (a + 2) * (2 ^ k * 3 ^ d))
    ac_rfl
  have c_plus : c.2 + 1 = 2 ^ (a + 3) * u := by
    have positive := Nat.mul_pos (Nat.two_pow_pos (a + 3)) up
    omega
  rw [c_plus, Nat.mul_left_comm (3 ^ (a + 4)) (2 ^ (a + 3))] at relation
  have reduced := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) relation
  have z_scale : (3 : Nat) ^ (a + 4) * u = 9 * z := by
    rw [show a + 4 = 2 + (a + 2) by omega, pow_add (3 : Nat) 2 (a + 2), Nat.mul_assoc]
    rfl
  rw [z_scale] at reduced
  have source_base : 2 ^ k * v - 1 = 9 * w + 1 := by omega
  refine ⟨(m, w), m_pos, source_slope, source_base, ?_, ?_, ?_⟩
  · have positive : 0 < (2 : Nat) ^ k * 3 ^ l := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
    obtain ⟨e, normal⟩ := affine_normal_form_exists (branch := (2 ^ k * 3 ^ l, 2 ^ k * v - 1)) positive
    have left := (interleaved_prefix_normal_forms (e := e) a r u w up z_fit).1
    have middle : AffineNormalizes (9 * m, 9 * w + 1) e := by rw [← source_slope, ← source_base]; exact normal
    have charged := left.mpr middle
    have branch_fit : c = (2 ^ (a + 3) * (8 * r), 2 ^ (a + 3) * u - 1) := Prod.ext c_slope c_base
    exact (affine_path_iff_same_normal_form positive).mpr ⟨e, normal, branch_fit.symm ▸ charged⟩
  · obtain ⟨e, normal⟩ := affine_normal_form_exists (branch := (m, w)) m_pos
    have right := (interleaved_prefix_normal_forms (e := e) a r u w up z_fit).2
    have charged := right.mpr normal
    have third_fit : (3 * c.1, 3 * c.2) =
        (3 * (2 ^ (a + 3) * (8 * r)), 3 * (2 ^ (a + 3) * u - 1)) := by rw [c_slope, c_base]
    have positive : 0 < 3 * c.1 := by
      rw [slope]
      exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
    exact (affine_path_iff_same_normal_form positive).mpr ⟨e, third_fit.symm ▸ charged, normal⟩
  · obtain ⟨e, normal⟩ := affine_normal_form_exists (branch := (m, w)) m_pos
    have right := (interleaved_prefix_normal_forms (e := e) a r u w up z_fit).2
    have charged := right.mpr normal
    have third_fit : (3 * c.1, 3 * c.2) =
        (3 * (2 ^ (a + 3) * (8 * r)), 3 * (2 ^ (a + 3) * u - 1)) := by rw [c_slope, c_base]
    exact (affine_path_iff_same_normal_form m_pos).mpr ⟨e, normal, third_fit.symm ▸ charged⟩

private theorem separated_charge_ordinary_paths_to_quotient {k l v s d : Nat} {c : AffineBranch}
    (fit : s + d = k + l) (slope : c.1 = 2 ^ (s + 2) * 3 ^ d)
    (shape : SeparatedTwoHalvingCharge k (2 ^ k * v) s c.2) :
    let w : AffineBranch := (2 ^ k * 3 ^ l / 9, (2 ^ k * v - 1) / 9)
    (∃ word, checkedPath (2 ^ k * 3 ^ l, 2 ^ k * v - 1) word = some c) ∧
      (∃ word, checkedPath (3 * c.1, 3 * c.2) word = some w) ∧
      (∃ word, checkedPath w word = some (3 * c.1, 3 * c.2)) := by
  obtain ⟨w, _, scale, base, first, third, reverse⟩ := separated_charge_ordinary_paths fit slope shape
  have same : w = (2 ^ k * 3 ^ l / 9, (2 ^ k * v - 1) / 9) := by
    apply Prod.ext
    · change w.1 = 2 ^ k * 3 ^ l / 9
      omega
    · change w.2 = (2 ^ k * v - 1) / 9
      omega
  exact ⟨first, same ▸ third, same ▸ reverse⟩

/-- The separated charge is followed by an affine comparison from `(q-1)/9`
to the original triple. Every later charge is ranked against the original source. -/
def HasSeparatedRankedContinuation (k v l : Nat) : Prop :=
  let q : AffineBranch := (2 ^ k * 3 ^ l, 2 ^ k * v - 1)
  ∃ c : AffineBranch, ∃ s d,
    s + d = k + l ∧ c.1 = 2 ^ (s + 2) * 3 ^ d ∧ SeparatedTwoHalvingCharge k (2 ^ k * v) s c.2 ∧
      0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧ c.1 ≤ q.1 ∧ c.2 < q.2 ∧
      HasRankedUnitComparison q (q.1 / 9, q.2 / 9) (3 * q.1, 3 * q.2)

/-- Through six ternary digits, the ranked continuation and the known
compression cases give an exact test for the existence of a uniform word. -/
theorem six_digit_word_iff_ranked_continuation (k v l : Nat) (vp : 0 < v) (lower : 3 ≤ l) (upper : l ≤ 6) :
    HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1) ↔
      HasKnownUnitCompression (2 ^ (k + 3) * v) ∨ HasSeparatedRankedContinuation (k + 3) v l := by
  constructor
  · intro word
    rcases six_digit_word_has_separated_tail k v l vp upper word with known | remainder
    · exact Or.inl known
    · obtain ⟨c, s, d, _, fit, slope, _, _, shape, positive, sixth, unit, bound, smaller, tail⟩ := remainder
      obtain ⟨_, _, reverse, first⟩ := separated_charge_ordinary_paths_to_quotient fit slope shape
      obtain ⟨word, charges, guards, checked⟩ := tail
      obtain ⟨changed, accepted⟩ := checked_comparison_word_rebase first checked (after := []) rfl
      exact Or.inr ⟨c, s, d, fit, slope, shape, positive, sixth, unit, bound, smaller, changed, charges, guards, accepted⟩
  · rintro (known | continuation)
    · have total : 3 + (l - 3) = l := Nat.add_sub_of_le lower
      have ternary : (3 : Nat) ^ l = 3 ^ 3 * 3 ^ (l - 3) := by rw [← pow_add, total]
      have slope : (2 : Nat) ^ (k + 3) * 3 ^ l = 216 * (2 ^ k * 3 ^ (l - 3)) := by
        rw [pow_add (2 : Nat) k 3, ternary]
        change (2 ^ k * 8) * (27 * 3 ^ (l - 3)) = (8 * 27) * (2 ^ k * 3 ^ (l - 3))
        ac_rfl
      have eight : 8 ∣ (2 : Nat) ^ (k + 3) * v := by
        rw [show (2 : Nat) ^ (k + 3) = 8 * 2 ^ k by
          rw [pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm], Nat.mul_assoc]
        exact Nat.dvd_mul_right _ _
      rw [slope]
      exact known_unit_compression_has_smaller_unit_word
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
        (Nat.mul_pos (Nat.two_pow_pos _) vp) eight known
    · obtain ⟨c, s, d, fit, slope, shape, positive, sixth, unit, bound, smaller, tail⟩ := continuation
      obtain ⟨⟨before, first⟩, ⟨after, last⟩, _⟩ := separated_charge_ordinary_paths_to_quotient fit slope shape
      obtain ⟨initial, checked_first⟩ := checked_comparison_word_of_two_paths first last
      obtain ⟨word, charges, guards, checked_tail⟩ := tail
      have joined := checked_comparison_word_append checked_first checked_tail
      refine ⟨initial ++ word, c :: charges, ?_, joined⟩
      intro b member
      rcases List.mem_cons.mp member with rfl | hc
      · exact ⟨positive, sixth, unit, bound, smaller⟩
      · exact guards b hc

theorem HasRankedUnitComparison.rebase {bound source left right target : AffineBranch}
    (comparison : HasRankedUnitComparison bound left right)
    (before : ∃ word, checkedPath source word = some left)
    (after : ∃ word, checkedPath right word = some target) : HasRankedUnitComparison bound source target := by
  obtain ⟨word, charges, guards, middle⟩ := comparison
  obtain ⟨_, first⟩ := before
  obtain ⟨_, last⟩ := after
  obtain ⟨changed, accepted⟩ := checked_comparison_word_rebase first middle last
  exact ⟨changed, charges, guards, accepted⟩

/-- With three trailing odd shortcuts the continuation normalizes to a
comparison from `z` to `9*z-10`, with all charges still below `8*z-9`. -/
theorem interleaved_continuation_iff_ninefold (r t : Nat) :
    let q : AffineBranch := (72 * r, 72 * t + 55)
    HasRankedUnitComparison q (8 * r, 8 * t + 6) (216 * r, 216 * t + 165) ↔
      HasRankedUnitComparison q (9 * r, 9 * t + 8) (81 * r, 81 * t + 62) := by
  have left : checkedPath (8, 6) [.half, .odd, .odd] = some (9, 8) := by decide
  have left_back : checkedPath (9, 8) [.inverseOdd, .inverseOdd, .double] = some (8, 6) := by decide
  have right : checkedPath (216, 165) [.odd, .half, .half] = some (81, 62) := by decide
  have right_back : checkedPath (81, 62) [.double, .double, .inverseOdd] = some (216, 165) := by decide
  exact ⟨fun comparison => comparison.rebase ⟨_, checked_path_substitute left_back r t⟩
      ⟨_, checked_path_substitute right r t⟩,
    fun comparison => comparison.rebase ⟨_, checked_path_substitute left r t⟩
      ⟨_, checked_path_substitute right_back r t⟩⟩

private theorem interleaved_residue {t : Nat} (needed : 81 ∣ 576 * t + 441) : (9 * t + 8) % 81 = 53 := by
  obtain ⟨u, form⟩ := needed
  have reduced : 64 * t + 49 = 9 * u := by omega
  have fit : t % 9 = 5 := by omega
  have linear : 9 * t + 8 = 53 + 81 * (t / 9) := by omega
  rw [linear, Nat.add_mul_mod_self_left]

theorem binary_depth_three_continuation_normalized (v l : Nat)
    (comparison : HasSeparatedRankedContinuation 3 v l) :
    ∃ r t, (8 * 3 ^ l, 8 * v - 1) = (72 * r, 72 * t + 55) ∧ (9 * t + 8) % 81 = 53 ∧
      HasRankedUnitComparison (72 * r, 72 * t + 55) (9 * r, 9 * t + 8) (81 * r, 81 * t + 62) := by
  let q : AffineBranch := (8 * 3 ^ l, 8 * v - 1)
  obtain ⟨c, s, d, fit, slope, shape, _, _, _, _, _, compared⟩ := comparison
  obtain ⟨w, _, source_slope, source_base, _, _, _⟩ := separated_charge_ordinary_paths fit slope shape
  change 8 * 3 ^ l = 9 * w.1 at source_slope
  change 8 * v - 1 = 9 * w.2 + 1 at source_base
  let r := w.1 / 8
  let t := w.2 / 8
  have slope_fit : w.1 = 8 * r := by dsimp only [r]; omega
  have base_fit : w.2 = 8 * t + 6 := by dsimp only [t]; omega
  have q_fit : q = (72 * r, 72 * t + 55) := by
    apply Prod.ext
    · change 8 * 3 ^ l = 72 * r
      omega
    · change 8 * v - 1 = 72 * t + 55
      omega
  have checked_residue : (9 * t + 8) % 81 = 53 := by
    obtain ⟨a, _, _, _, _, _, power, _⟩ := shape
    have divisor : (3 : Nat) ^ 4 ∣ 3 ^ (a + 4) := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
    have necessary : 81 ∣ 8 * (8 * v) - 7 := divisor.trans power
    have arithmetic : 8 * (8 * v) - 7 = 576 * t + 441 := by omega
    rw [arithmetic] at necessary
    exact interleaved_residue necessary
  refine ⟨r, t, q_fit, checked_residue, (interleaved_continuation_iff_ninefold r t).mp ?_⟩
  change HasRankedUnitComparison q (q.1 / 9, q.2 / 9) (3 * q.1, 3 * q.2) at compared
  rw [q_fit] at compared
  have origin : (72 * r / 9, (72 * t + 55) / 9) = (8 * r, 8 * t + 6) :=
    Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have destination : (3 * (72 * r), 3 * (72 * t + 55)) = (216 * r, 216 * t + 165) :=
    Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  change HasRankedUnitComparison (72 * r, 72 * t + 55) (72 * r / 9, (72 * t + 55) / 9)
    (3 * (72 * r), 3 * (72 * t + 55)) at compared
  rw [origin, destination] at compared
  exact compared

end CollatzResearch

#print axioms CollatzResearch.separated_charge_ordinary_paths
#print axioms CollatzResearch.six_digit_word_iff_ranked_continuation
#print axioms CollatzResearch.interleaved_continuation_iff_ninefold
#print axioms CollatzResearch.binary_depth_three_continuation_normalized
