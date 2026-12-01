import AffineNormalization
import AffineParameter
import UnitTripling

namespace CollatzResearch

private theorem power_three_slope_decomposition {branch endpoint : AffineBranch} {k : Nat}
    (positive : 0 < branch.1)
    (normal : AffineNormalizes branch endpoint) (end_slope : endpoint.1 = 3 ^ k) :
    ∃ i s d, s ≤ i ∧ s + d = k ∧ branch.1 = 2 ^ i * 3 ^ d ∧ (3 ∣ branch.1 → 0 < d) ∧
      (s = i → 2 ^ i * (endpoint.2 + 1) = 3 ^ i * (branch.2 + 1)) ∧
      (s + 1 = i → AffineOneHalfConstant i s branch.2 (endpoint.2 + 1)) := by
  rcases branch with ⟨a, b⟩
  obtain ⟨i, u, form, odd⟩ := power_two_odd_part a positive
  obtain ⟨other, s, reduction, clock, slope, constant, one_half, _⟩ := affine_normalization_slope i u b odd
  have same := affine_normal_form_unique normal (form.symm ▸ reduction)
  have relation : 3 ^ k = 3 ^ s * u := by rw [← end_slope, same, slope]
  have power_dvd : 3 ^ s ∣ (3 : Nat) ^ k := ⟨u, relation⟩
  have earlier : s ≤ k := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp power_dvd
  let d := k - s
  have split : s + d = k := Nat.add_sub_of_le earlier
  have u_eq : u = 3 ^ d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3) (n := s))
    rw [← relation, ← pow_add, split]
  have additional (multiple : 3 ∣ a) : 0 < d := by
    have u_multiple : 3 ∣ u :=
      ((show Nat.Coprime 3 2 by decide).pow_right i).dvd_of_dvd_mul_left (form ▸ multiple)
    have extra_power : (3 : Nat) ^ 1 ∣ 3 ^ d := by rw [← u_eq]; simpa using u_multiple
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp extra_power
  exact ⟨i, s, d, clock, split, form.trans (by rw [u_eq]), additional,
    by simpa [same] using constant, by simpa [same] using one_half⟩

theorem unit_slope_decomposition {branch endpoint : AffineBranch} {k : Nat}
    (positive : 0 < branch.1) (multiple : 3 ∣ branch.1)
    (normal : AffineNormalizes branch endpoint) (end_slope : endpoint.1 = 3 ^ k) :
    ∃ i s d, s ≤ i ∧ 0 < d ∧ s + d = k ∧ branch.1 = 2 ^ i * 3 ^ d ∧
      (s = i → 2 ^ i * (endpoint.2 + 1) = 3 ^ i * (branch.2 + 1)) ∧
      (s + 1 = i → AffineOneHalfConstant i s branch.2 (endpoint.2 + 1)) := by
  obtain ⟨i, s, d, clock, total, form, additional, constant, one_half⟩ :=
    power_three_slope_decomposition positive normal end_slope
  exact ⟨i, s, d, clock, additional multiple, total, form, constant, one_half⟩

private theorem odd_steps_at_least {i s d k l : Nat} (clock : s ≤ i) (total : s + d = k + l)
    (bound : (2 : Nat) ^ i * 3 ^ d ≤ 2 ^ k * 3 ^ l) : k ≤ s := by
  by_contra late
  have early : s < k := by omega
  let h := k - s
  have split : s + h = k := Nat.add_sub_of_le (Nat.le_of_lt early)
  have extra : d = l + h := by omega
  have powers : (2 : Nat) ^ h < 3 ^ h := Nat.pow_lt_pow_left (by decide) (by dsimp [h]; omega)
  apply Nat.not_lt_of_ge bound
  calc
    2 ^ k * 3 ^ l = (2 ^ s * 3 ^ l) * 2 ^ h := by
      rw [show (2 : Nat) ^ k = 2 ^ s * 2 ^ h by rw [← pow_add, split]]
      exact Nat.mul_right_comm _ _ _
    _ < (2 ^ s * 3 ^ l) * 3 ^ h := Nat.mul_lt_mul_of_pos_left powers
      (Nat.mul_pos (Nat.two_pow_pos s) (Nat.pow_pos (by decide)))
    _ = 2 ^ s * 3 ^ d := by rw [extra, pow_add, Nat.mul_assoc]
    _ ≤ 2 ^ i * 3 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) clock)

private theorem relative_binary_budget {i s d k l : Nat} (clock : s ≤ i) (total : s + d = k + l)
    (bound : (2 : Nat) ^ i * 3 ^ d ≤ 2 ^ k * 3 ^ l) : k ≤ s ∧ 2 ^ (i - k) ≤ 3 ^ (s - k) := by
  have least := odd_steps_at_least clock total bound
  let m := i - k
  let n := s - k
  have m_form : k + m = i := Nat.add_sub_of_le (least.trans clock)
  have n_form : d + n = l := by dsimp [n]; omega
  have low : (2 : Nat) ^ i * 3 ^ d = (2 ^ k * 3 ^ d) * 2 ^ m := by
    rw [← m_form, pow_add]
    exact Nat.mul_right_comm _ _ _
  have high : (2 : Nat) ^ k * 3 ^ l = (2 ^ k * 3 ^ d) * 3 ^ n := by
    rw [← n_form, pow_add, Nat.mul_assoc]
  rw [low, high] at bound
  exact ⟨least, Nat.le_of_mul_le_mul_left bound (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))⟩

private theorem slope_exceeds_binary_bound {branch endpoint : AffineBranch} {k : Nat}
    (positive : 0 < branch.1) (multiple : 3 ∣ branch.1)
    (normal : AffineNormalizes branch endpoint) (end_slope : endpoint.1 = 3 ^ k) :
    2 ^ k < branch.1 := by
  obtain ⟨i, s, d, clock, extra, total, slope, _⟩ := unit_slope_decomposition positive multiple normal end_slope
  by_contra large
  have bound : 2 ^ i * 3 ^ d ≤ 2 ^ k * 3 ^ 0 := by simpa [← slope] using Nat.le_of_not_gt large
  have least := odd_steps_at_least clock (l := 0) (by omega) bound
  omega

/-- A comparison uniform on the entire class `-1 mod 2^(k+3)` cannot use
only unit charges with positive slopes bounded by the starting slope. -/
theorem no_smaller_unit_word_for_minus_one (k : Nat) {word : String} {charges : List AffineBranch}
    (allowed : ∀ branch ∈ charges, 0 < branch.1 ∧ 3 ∣ branch.1 ∧ branch.1 ≤ 2 ^ (k + 3)) :
    checkedComparisonWord (2 ^ (k + 3), 2 ^ (k + 3) - 1) word ≠
      some ((3 * 2 ^ (k + 3), 3 * (2 ^ (k + 3) - 1)), charges) := by
  intro accepted
  obtain ⟨target, target_role, ordinary, checked⟩ := checked_comparison_word_ordinary_prefix accepted
  have start_normal : AffineNormalizes (2 ^ (k + 3), 2 ^ (k + 3) - 1)
      (3 ^ (k + 3), 3 ^ (k + 3) - 1) := by
    simpa only [Nat.mul_one] using normalizes_all_odd_pair (k + 3) 1 1 (by decide) (by decide)
  have target_normal := (affine_normalizes_along_path checked).mp start_normal
  rcases target_role with finish | charged
  · subst target
    have same := congrArg Prod.fst (affine_normal_form_unique target_normal (triple_minus_one_normal_form k))
    change (3 : Nat) ^ (k + 3) = 3 ^ k * 9 at same
    rw [pow_add] at same
    change 3 ^ k * 27 = 3 ^ k * 9 at same
    have positive : 0 < (3 : Nat) ^ k := Nat.pow_pos (by decide)
    omega
  · obtain ⟨positive, multiple, bound⟩ := allowed target charged
    exact (Nat.not_lt_of_ge bound) (slope_exceeds_binary_bound positive multiple target_normal rfl)

private theorem binary_rank_below_all_odd_normal_form {branch : AffineBranch} {k v : Nat} (vp : 0 < v)
    (positive : 0 < branch.1) (bound : branch.1 ≤ 2 ^ k)
    (normal : AffineNormalizes branch (3 ^ k, 3 ^ k * v - 1)) : branch.2 = 2 ^ k * v - 1 := by
  obtain ⟨i, s, d, clock, total, form, _, constant, _⟩ := power_three_slope_decomposition positive normal rfl
  have limit : 2 ^ i * 3 ^ d ≤ 2 ^ k * 3 ^ 0 := by simpa [← form] using bound
  have least := odd_steps_at_least clock (l := 0) (by omega) limit
  have sq : s = k := by omega
  have dq : d = 0 := by omega
  subst s
  subst d
  have pow_le : (2 : Nat) ^ i ≤ 2 ^ k := by simpa using limit
  have i_le := (Nat.pow_le_pow_iff_right (by decide)).mp pow_le
  have iq : i = k := by omega
  subst i
  have centered := constant rfl
  have pp : 0 < 3 ^ k * v := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) vp
  change 2 ^ k * (3 ^ k * v - 1 + 1) = 3 ^ k * (branch.2 + 1) at centered
  rw [show 3 ^ k * v - 1 + 1 = 3 ^ k * v by omega,
    show (2 : Nat) ^ k * (3 ^ k * v) = 3 ^ k * (2 ^ k * v) by ac_rfl] at centered
  have base := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) centered
  omega

/-- The all-ones binary obstruction persists even when charges at even
cofactors or multiples of three are allowed. -/
theorem no_smaller_affine_word_for_all_odd_prefix (k v : Nat) (vp : 0 < v)
    {word : String} {charges : List AffineBranch}
    (allowed : ∀ c ∈ charges, 0 < c.1 ∧ c.1 ≤ 2 ^ (k + 3) ∧ c.2 < 2 ^ (k + 3) * v - 1) :
    checkedComparisonWord (2 ^ (k + 3), 2 ^ (k + 3) * v - 1) word ≠
      some ((3 * 2 ^ (k + 3), 3 * (2 ^ (k + 3) * v - 1)), charges) := by
  intro accepted
  obtain ⟨target, role, ordinary, checked⟩ := checked_comparison_word_ordinary_prefix accepted
  have start_normal : AffineNormalizes (2 ^ (k + 3), 2 ^ (k + 3) * v - 1)
      (3 ^ (k + 3), 3 ^ (k + 3) * v - 1) := by
    simpa only [Nat.mul_one] using normalizes_all_odd_pair (k + 3) 1 v (by decide) vp
  have target_normal := (affine_normalizes_along_path checked).mp start_normal
  rcases role with finish | charged
  · subst target
    have t := triple_all_odd_normal_form k 1 v (by decide) vp
    simp only [Nat.mul_one] at t
    have same := congrArg Prod.fst (affine_normal_form_unique target_normal t)
    change (3 : Nat) ^ (k + 3) = 3 ^ k * 9 at same
    rw [pow_add (3 : Nat) k 3] at same
    change (3 : Nat) ^ k * 27 = 3 ^ k * 9 at same
    have p : 0 < (3 : Nat) ^ k := Nat.pow_pos (by decide)
    omega
  · obtain ⟨positive, bound, smaller⟩ := allowed target charged
    have same := binary_rank_below_all_odd_normal_form vp positive bound target_normal
    omega

/-- At two ternary digits the only strictly smaller possible first charge
from an all-odd prefix rescales `q+1` by `2/3`. -/
theorem two_ternary_digit_unit_charge {k v : Nat} {branch : AffineBranch} (vp : 0 < v)
    (positive : 0 < branch.1) (multiple : 3 ∣ branch.1)
    (bound : branch.1 ≤ 2 ^ k * 9)
    (normal : AffineNormalizes branch (3 ^ (k + 2), 3 ^ k * v - 1)) :
    branch = (2 ^ k * 9, 2 ^ k * v - 1) ∨
      (branch.1 = 2 ^ (k + 1) * 3 ∧ 3 * (branch.2 + 1) = 2 * (2 ^ k * v)) := by
  obtain ⟨i, s, d, clock, extra, total, slope, constant, _⟩ :=
    unit_slope_decomposition positive multiple normal rfl
  have limit : (2 : Nat) ^ i * 3 ^ d ≤ 2 ^ k * 3 ^ 2 := by
    rw [← slope, show (3 : Nat) ^ 2 = 9 by decide]
    exact bound
  have least := odd_steps_at_least clock total limit
  have three_pos : 0 < (3 : Nat) ^ k := Nat.pow_pos (by decide)
  have endpoint_plus : 3 ^ k * v - 1 + 1 = 3 ^ k * v := by
    have p := Nat.mul_pos three_pos vp
    omega
  rcases (show s = k ∨ s = k + 1 by omega) with same | later
  · subst s
    have deq : d = 2 := by omega
    subst d
    have ieq : i = k := by
      have pow_le := Nat.le_of_mul_le_mul_right limit (by decide)
      have i_le := (Nat.pow_le_pow_iff_right (by decide)).mp pow_le
      omega
    subst i
    have centered := constant rfl
    change 2 ^ k * (3 ^ k * v - 1 + 1) = 3 ^ k * (branch.2 + 1) at centered
    rw [endpoint_plus, show (2 : Nat) ^ k * (3 ^ k * v) = 3 ^ k * (2 ^ k * v) by ac_rfl] at centered
    have base := Nat.eq_of_mul_eq_mul_left three_pos centered
    exact Or.inl (Prod.ext slope (by omega))
  · subst s
    have deq : d = 1 := by omega
    subst d
    have ieq : i = k + 1 := by
      by_contra ne
      have next : 2 ^ (k + 2) ≤ (2 : Nat) ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add (2 : Nat) k 2] at next
      change 2 ^ k * 4 ≤ 2 ^ i at next
      change 2 ^ i * 3 ≤ 2 ^ k * 9 at limit
      have p := Nat.two_pow_pos k
      omega
    subst i
    have centered := constant rfl
    change 2 ^ (k + 1) * (3 ^ k * v - 1 + 1) = 3 ^ (k + 1) * (branch.2 + 1) at centered
    rw [endpoint_plus, pow_succ (2 : Nat), pow_succ (3 : Nat)] at centered
    have left : 2 ^ k * 2 * (3 ^ k * v) = 3 ^ k * (2 * (2 ^ k * v)) := by ac_rfl
    rw [left, Nat.mul_assoc (3 ^ k) 3 (branch.2 + 1)] at centered
    exact Or.inr ⟨slope, (Nat.eq_of_mul_eq_mul_left three_pos centered).symm⟩

/-- On the all-odd binary prefix with two ternary refinements, a route
must begin by using the sole possible contracted charge. Its intercept
exists only if the source's translated intercept has a factor of three. -/
theorem two_ternary_digit_word_requires_compression (k v : Nat) (vp : 0 < v)
    {word : String} {charges : List AffineBranch}
    (allowed : ∀ c ∈ charges, 0 < c.1 ∧ 3 ∣ c.1 ∧ c.1 ≤ 2 ^ (k + 3) * 9 ∧
      c.2 % 3 ≠ 0 ∧ c.2 < 2 ^ (k + 3) * v - 1)
    (accepted : checkedComparisonWord (2 ^ (k + 3) * 9, 2 ^ (k + 3) * v - 1) word =
      some ((3 * (2 ^ (k + 3) * 9), 3 * (2 ^ (k + 3) * v - 1)), charges)) :
    3 ∣ v ∧ ∃ c ∈ charges, c.1 = 2 ^ (k + 4) * 3 ∧
      c.2 % 3 ≠ 0 ∧ 3 * (c.2 + 1) = 2 * (2 ^ (k + 3) * v) := by
  obtain ⟨target, role, ordinary, checked⟩ := checked_comparison_word_ordinary_prefix accepted
  have start_normal := normalizes_all_odd_pair (k + 3) 9 v (by decide) vp
  have target_normal := (affine_normalizes_along_path checked).mp start_normal
  rcases role with finish | member
  · subst target
    have same := congrArg Prod.fst (affine_normal_form_unique target_normal
      (triple_all_odd_normal_form k 9 v (by decide) vp))
    change (3 : Nat) ^ (k + 3) * 9 = 3 ^ k * (9 * 9) at same
    rw [pow_add (3 : Nat) k 3] at same
    change (3 : Nat) ^ k * 27 * 9 = 3 ^ k * 81 at same
    have three_pos : 0 < (3 : Nat) ^ k := Nat.pow_pos (by decide)
    omega
  · obtain ⟨positive, multiple, bound, unit, smaller⟩ := allowed target member
    have normal : AffineNormalizes target (3 ^ (k + 3 + 2), 3 ^ (k + 3) * v - 1) := by
      rw [pow_add (3 : Nat) (k + 3) 2, show (3 : Nat) ^ 2 = 9 by decide]
      exact target_normal
    rcases two_ternary_digit_unit_charge vp positive multiple bound normal with same | ⟨slope, offset⟩
    · subst target
      exact (Nat.lt_irrefl _ smaller).elim
    · have div : 3 ∣ 2 * (2 ^ (k + 3) * v) := ⟨target.2 + 1, offset.symm⟩
      have coprime : Nat.Coprime 3 2 := by decide
      have v_multiple := (coprime.pow_right (k + 3)).dvd_of_dvd_mul_left (coprime.dvd_of_dvd_mul_left div)
      exact ⟨v_multiple, target, member, slope, unit, offset⟩

/-- The sole contracted charge at this precision has ordinary comparisons
on both arms whenever its intercept is integral. -/
theorem two_ternary_digit_compression_has_paths (k m : Nat) (mp : 0 < m) :
    (∃ w, checkedPath (2 ^ (k + 3) * 9, 2 ^ (k + 3) * (3 * m) - 1) w =
      some (2 ^ (k + 4) * 3, 2 ^ (k + 4) * m - 1)) ∧
    (∃ w, checkedPath (3 * (2 ^ (k + 4) * 3), 3 * (2 ^ (k + 4) * m - 1)) w =
      some (3 * (2 ^ (k + 3) * 9), 3 * (2 ^ (k + 3) * (3 * m) - 1))) := by
  constructor
  · have positive : 0 < (2 : Nat) ^ (k + 3) * 9 := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
    apply (affine_path_iff_same_normal_form positive).mpr
    refine ⟨_, normalizes_all_odd_pair (k + 3) 9 (3 * m) (by decide) (by omega), ?_⟩
    have norm := normalizes_all_odd_pair (k + 4) 3 m (by decide) mp
    rw [show (3 : Nat) ^ (k + 4) = 3 ^ (k + 3) * 3 from pow_succ 3 (k + 3), Nat.mul_assoc, Nat.mul_assoc] at norm
    exact norm
  · have positive : 0 < 3 * ((2 : Nat) ^ (k + 4) * 3) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
    apply (affine_path_iff_same_normal_form positive).mpr
    refine ⟨_, ?_, triple_all_odd_normal_form k 9 (3 * m) (by decide) (by omega)⟩
    have norm := triple_all_odd_normal_form (k + 1) 3 m (by decide) mp
    rw [pow_succ (3 : Nat) k, Nat.mul_assoc, Nat.mul_assoc,
      show 3 * (9 * m) = 9 * (3 * m) by omega] at norm
    exact norm

/-- Positive-slope smaller-unit words exist precisely on the translated
`2/3` compression classes with two ternary digits of refinement. -/
theorem two_ternary_digit_word_iff_compression (k v : Nat) (vp : 0 < v) :
    (∃ word charges,
      (∀ c ∈ charges, 0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧
        c.1 ≤ 2 ^ (k + 3) * 9 ∧ c.2 < 2 ^ (k + 3) * v - 1) ∧
      checkedComparisonWord (2 ^ (k + 3) * 9, 2 ^ (k + 3) * v - 1) word =
        some ((3 * (2 ^ (k + 3) * 9), 3 * (2 ^ (k + 3) * v - 1)), charges)) ↔
      ∃ m, v = 3 * m ∧ (2 ^ (k + 4) * m - 1) % 3 ≠ 0 := by
  have two_next : (2 : Nat) ^ (k + 4) = 2 * 2 ^ (k + 3) := pow_succ' 2 (k + 3)
  have rewrite_source (m : Nat) : 2 ^ (k + 3) * (3 * m) = 3 * (2 ^ (k + 3) * m) := by ac_rfl
  have rewrite_target (m : Nat) : 2 ^ (k + 4) * m = 2 * (2 ^ (k + 3) * m) := by
    rw [two_next, Nat.mul_assoc]
  constructor
  · rintro ⟨word, charges, guards, accepted⟩
    have allowed (c : AffineBranch) (member : c ∈ charges) :
        0 < c.1 ∧ 3 ∣ c.1 ∧ c.1 ≤ 2 ^ (k + 3) * 9 ∧ c.2 % 3 ≠ 0 ∧ c.2 < 2 ^ (k + 3) * v - 1 := by
      obtain ⟨pos, sixth, unit, slope, constant⟩ := guards c member
      exact ⟨pos, by omega, slope, by omega, constant⟩
    obtain ⟨⟨m, form⟩, c, _, _, unit, offset⟩ := two_ternary_digit_word_requires_compression k v vp allowed accepted
    rw [form, rewrite_source] at offset
    have base : c.2 = 2 ^ (k + 4) * m - 1 := by rw [rewrite_target]; omega
    exact ⟨m, form, base ▸ unit⟩
  · rintro ⟨m, rfl, unit⟩
    have mp : 0 < m := by omega
    obtain ⟨⟨before, first⟩, ⟨after, last⟩⟩ := two_ternary_digit_compression_has_paths k m mp
    obtain ⟨word, accepted⟩ := checked_comparison_word_of_two_paths first last
    refine ⟨word, [_], ?_, accepted⟩
    intro c member
    have same : c = (2 ^ (k + 4) * 3, 2 ^ (k + 4) * m - 1) := by simpa only [List.mem_singleton] using member
    subst c
    simp only [rewrite_source, two_next, Nat.mul_assoc] at unit ⊢
    have slope_pos := Nat.two_pow_pos (k + 3)
    have constant_pos := Nat.mul_pos slope_pos mp
    omega

theorem all_odd_centered_cancel {k j v c : Nat}
    (scaled : (2 : Nat) ^ (k + j) * (3 ^ k * v) = 3 ^ (k + j) * c) :
    2 ^ j * (2 ^ k * v) = 3 ^ j * c := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3) (n := k))
  calc
    3 ^ k * (2 ^ j * (2 ^ k * v)) = 2 ^ (k + j) * (3 ^ k * v) := by rw [pow_add]; ac_rfl
    _ = 3 ^ (k + j) * c := scaled
    _ = 3 ^ k * (3 ^ j * c) := by rw [pow_add, Nat.mul_assoc]

private theorem first_compression_of_shift_residue {x : Nat} (positive : 0 < x)
    (residue : x % 9 = 0 ∨ x % 9 = 3) : ∃ p, p % 3 ≠ 0 ∧ 3 * (p + 1) = 2 * x := by
  refine ⟨2 * x / 3 - 1, ?_, ?_⟩ <;> omega

/-- The shifted source admits one of the two mixed-residue contractions
to a cofactor prime to three. -/
def HasKnownUnitCompression (x : Nat) : Prop :=
  ∃ p, p % 3 ≠ 0 ∧ (3 * (p + 1) = 2 * x ∨ 9 * (p + 1) + 4 = 8 * x)

theorem known_compression_of_shift_residue {x : Nat} (positive : 0 < x)
    (residue : x % 9 = 0 ∨ x % 9 = 3) : HasKnownUnitCompression x := by
  obtain ⟨p, unit, relation⟩ := first_compression_of_shift_residue positive residue
  exact ⟨p, unit, Or.inl relation⟩

theorem coprime_ternary_power_transfer {a j n : Nat} (multiple : (3 : Nat) ^ j ∣ 2 ^ a * n) :
    3 ^ j ∣ n :=
  (((show Nat.Coprime 3 2 by decide).pow_left j).pow_right a).dvd_of_dvd_mul_left multiple

private theorem all_odd_unit_charge_compression {n x c : Nat} (positive : 0 < x)
    (smaller : c < x - 1) (unit : c % 3 ≠ 0) (relation : 2 ^ n * x = 3 ^ n * (c + 1)) :
    HasKnownUnitCompression x := by
  rcases n with _ | n
  · simp only [pow_zero, Nat.one_mul] at relation
    omega
  rcases n with _ | n
  · change 2 * x = 3 * (c + 1) at relation
    exact ⟨c, unit, Or.inl relation.symm⟩
  · have power : (3 : Nat) ^ 2 ∣ 3 ^ (n + 1 + 1) := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
    have scaled : (3 : Nat) ^ 2 ∣ 2 ^ (n + 1 + 1) * x := by
      rw [relation]
      exact Nat.dvd_mul_right_of_dvd power _
    have nine : 9 ∣ x := coprime_ternary_power_transfer scaled
    exact known_compression_of_shift_residue positive (by omega)

private theorem one_half_centered_general {k a r v c : Nat}
    (scaled : (2 : Nat) ^ (k + (a + (r + 1))) * (3 ^ k * v) =
      3 ^ (k + (a + r)) * c + 2 ^ a * 3 ^ (k + r)) :
    2 ^ a * (2 ^ (r + 1) * (2 ^ k * v)) = 3 ^ (a + r) * c + 2 ^ a * 3 ^ r := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3) (n := k))
  calc
    3 ^ k * (2 ^ a * (2 ^ (r + 1) * (2 ^ k * v))) = 2 ^ (k + (a + (r + 1))) * (3 ^ k * v) := by
      rw [pow_add (2 : Nat) k (a + (r + 1)), pow_add (2 : Nat) a (r + 1)]
      ac_rfl
    _ = 3 ^ (k + (a + r)) * c + 2 ^ a * 3 ^ (k + r) := scaled
    _ = 3 ^ k * (3 ^ (a + r) * c + 2 ^ a * 3 ^ r) := by
      rw [pow_add (3 : Nat) k (a + r), pow_add (3 : Nat) k r, Nat.mul_add,
        Nat.mul_assoc (3 ^ k) (3 ^ (a + r)), Nat.mul_left_comm (2 ^ a) (3 ^ k)]

private theorem one_half_unit_charge_compression {k a r v c : Nat} (positive : 0 < 2 ^ k * v)
    (steps : 2 ≤ a + r) (unit : c % 3 ≠ 0)
    (shifted : 2 ^ a * (2 ^ (r + 1) * (2 ^ k * v)) = 3 ^ (a + r) * (c + 1) + 2 ^ a * 3 ^ r)
    (finalDivides : 3 ^ (k + r) ∣ 3 ^ k * v) : HasKnownUnitCompression (2 ^ k * v) := by
  let x := 2 ^ k * v
  rcases r with _ | r
  · change 2 ^ a * (2 * x) = 3 ^ a * (c + 1) + 2 ^ a * 1 at shifted
    have relation : 2 ^ a * (2 * x - 1) = 3 ^ a * (c + 1) := by
      rw [Nat.mul_sub, shifted, Nat.mul_one, Nat.add_sub_cancel]
    have multiple : 3 ^ a ∣ 2 * x - 1 := coprime_ternary_power_transfer (by
      rw [relation]
      exact Nat.dvd_mul_right _ _)
    by_cases two : a = 2
    · subst a
      change 4 * (2 * x) = 9 * (c + 1) + 4 at shifted
      exact ⟨c, unit, Or.inr (by omega)⟩
    · have enough : 3 ≤ a := by omega
      have power : (3 : Nat) ^ 3 ∣ 3 ^ a := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr enough
      have large : 27 ∣ 2 * x - 1 := power.trans multiple
      exact ⟨4 * (2 * x - 1) / 9 - 1, by omega, Or.inr (by omega)⟩
  rcases r with _ | r
  · change 2 ^ a * (4 * x) = 3 ^ (a + 1) * (c + 1) + 2 ^ a * 3 at shifted
    have relation : 2 ^ a * (4 * x - 3) = 3 ^ (a + 1) * (c + 1) := by
      rw [Nat.mul_sub, shifted, Nat.add_sub_cancel]
    have power : (3 : Nat) ^ 2 ∣ 3 ^ (a + 1) := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr steps
    have multiple : 9 ∣ 4 * x - 3 := coprime_ternary_power_transfer (j := 2) (by
      rw [relation]
      exact Nat.dvd_mul_right_of_dvd power _)
    exact known_compression_of_shift_residue positive (by omega)
  · have power : (3 : Nat) ^ (k + 2) ∣ 3 ^ (k + (r + 1 + 1)) :=
      (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
    have multiple := power.trans finalDivides
    rw [pow_add (3 : Nat) k 2, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3))] at multiple
    have nine : 9 ∣ x := Nat.dvd_mul_left_of_dvd multiple _
    exact known_compression_of_shift_residue positive (by omega)

private theorem compression_of_limited_halving {i s k v c : Nat} (vp : 0 < v)
    (odd : c % 2 = 1) (unit : c % 3 ≠ 0) (smaller : c < 2 ^ k * v - 1)
    (least : k ≤ s) (clock : s ≤ i) (few : i ≤ s + 1) (rate : (2 : Nat) ^ (i - k) ≤ 3 ^ (s - k))
    (allOdd : s = i → 2 ^ i * (3 ^ k * v) = 3 ^ i * (c + 1))
    (oneHalf : s + 1 = i → AffineOneHalfConstant i s c (3 ^ k * v)) :
    HasKnownUnitCompression (2 ^ k * v) := by
  have positive := Nat.mul_pos (Nat.two_pow_pos k) vp
  rcases (show i = s ∨ i = s + 1 by omega) with same | next
  · subst i
    have split : k + (s - k) = s := Nat.add_sub_of_le least
    exact all_odd_unit_charge_compression positive smaller unit (all_odd_centered_cancel (by rw [split]; exact allOdd rfl))
  · subst i
    have rate' : (2 : Nat) ^ (s - k + 1) ≤ 3 ^ (s - k) := by
      simpa only [show s + 1 - k = s - k + 1 by omega] using rate
    have more : 2 ≤ s - k := by
      by_contra too_few
      rcases (show s - k = 0 ∨ s - k = 1 by omega) with zero | one
      · rw [zero] at rate'
        exact (by decide : ¬ (2 : Nat) ^ (0 + 1) ≤ 3 ^ 0) rate'
      · rw [one] at rate'
        exact (by decide : ¬ (2 : Nat) ^ (1 + 1) ≤ 3 ^ 1) rate'
    obtain ⟨a, b, total, head, shifted, divides, exactPower⟩ := oneHalf rfl
    have before := head odd
    have b_ge : k ≤ b := by
      by_contra early
      have extra : (3 : Nat) ^ (b + 1) ∣ 3 ^ k :=
        (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
      exact exactPower (Or.inl before) (Nat.dvd_mul_right_of_dvd extra v)
    let r := b - k
    have b_form : k + r = b := Nat.add_sub_of_le b_ge
    have s_form : k + (a + r) = s := by omega
    have i_form : k + (a + (r + 1)) = s + 1 := by omega
    have relation := one_half_centered_general (k := k) (a := a) (r := r) (v := v) (c := c + 1)
      (by rw [i_form, s_form, b_form]; exact shifted)
    exact one_half_unit_charge_compression positive (by omega) unit relation (b_form.symm ▸ divides)

/-- At any ternary precision, a smaller first charge outside the two known
compression families needs at least two halvings during normalization. -/
theorem unit_charge_compression_or_multiple_halves {k v l : Nat} {branch : AffineBranch} (vp : 0 < v)
    (positive : 0 < branch.1) (multiple : 3 ∣ branch.1) (odd : branch.2 % 2 = 1)
    (unit : branch.2 % 3 ≠ 0) (bound : branch.1 ≤ 2 ^ k * 3 ^ l)
    (smaller : branch.2 < 2 ^ k * v - 1)
    (normal : AffineNormalizes branch (3 ^ (k + l), 3 ^ k * v - 1)) :
    HasKnownUnitCompression (2 ^ k * v) ∨
      ∃ i s d, k ≤ s ∧ s + 2 ≤ i ∧ 0 < d ∧ s + d = k + l ∧
        branch.1 = 2 ^ i * 3 ^ d ∧ 2 ^ (i - k) ≤ 3 ^ (s - k) := by
  obtain ⟨i, s, d, clock, extra, total, slope, constant, oneHalf⟩ :=
    unit_slope_decomposition positive multiple normal rfl
  have budget := relative_binary_budget clock total (by rw [← slope]; exact bound)
  by_cases few : i ≤ s + 1
  · have vp3 : 0 < 3 ^ k * v := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) vp
    have endpoint_plus : 3 ^ k * v - 1 + 1 = 3 ^ k * v := by omega
    rw [show (3 ^ (k + l), 3 ^ k * v - 1).2 + 1 = 3 ^ k * v from endpoint_plus] at constant oneHalf
    exact Or.inl (compression_of_limited_halving vp odd unit smaller budget.1 clock few budget.2 constant oneHalf)
  · exact Or.inr ⟨i, s, d, budget.1, by omega, extra, total, slope, budget.2⟩

theorem multiple_halves_need_extra_odd_steps {i s k : Nat} (least : k ≤ s)
    (halves : s + 2 ≤ i) (budget : (2 : Nat) ^ (i - k) ≤ 3 ^ (s - k)) : k + 4 ≤ s := by
  have power : (2 : Nat) ^ (s - k + 2) ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by decide) (by omega)
  have comparison := power.trans budget
  by_contra low
  rcases (show s - k = 0 ∨ s - k = 1 ∨ s - k = 2 ∨ s - k = 3 by omega) with h | h | h | h
  · rw [h] at comparison
    exact (by decide : ¬ (2 : Nat) ^ (0 + 2) ≤ 3 ^ 0) comparison
  · rw [h] at comparison
    exact (by decide : ¬ (2 : Nat) ^ (1 + 2) ≤ 3 ^ 1) comparison
  · rw [h] at comparison
    exact (by decide : ¬ (2 : Nat) ^ (2 + 2) ≤ 3 ^ 2) comparison
  · rw [h] at comparison
    exact (by decide : ¬ (2 : Nat) ^ (3 + 2) ≤ 3 ^ 3) comparison

/-- With at most four ternary digits, every viable first charge on an
all-odd prefix implies one of the two known contractions. -/
theorem small_precision_unit_charge {k v l : Nat} {branch : AffineBranch} (vp : 0 < v) (precision : l ≤ 4)
    (positive : 0 < branch.1) (multiple : 3 ∣ branch.1) (odd : branch.2 % 2 = 1)
    (unit : branch.2 % 3 ≠ 0) (bound : branch.1 ≤ 2 ^ k * 3 ^ l)
    (smaller : branch.2 < 2 ^ k * v - 1)
    (normal : AffineNormalizes branch (3 ^ (k + l), 3 ^ k * v - 1)) :
    HasKnownUnitCompression (2 ^ k * v) := by
  rcases unit_charge_compression_or_multiple_halves vp positive multiple odd unit bound smaller normal with
    known | ⟨i, s, d, least, halves, extra, total, slope, budget⟩
  · exact known
  · have large := multiple_halves_need_extra_odd_steps least halves budget
    omega

theorem three_ternary_digit_unit_charge {k v : Nat} {branch : AffineBranch} (vp : 0 < v)
    (positive : 0 < branch.1) (multiple : 3 ∣ branch.1) (odd : branch.2 % 2 = 1)
    (unit : branch.2 % 3 ≠ 0) (bound : branch.1 ≤ 2 ^ k * 27)
    (smaller : branch.2 < 2 ^ k * v - 1)
    (normal : AffineNormalizes branch (3 ^ (k + 3), 3 ^ k * v - 1)) :
    ∃ p, p % 3 ≠ 0 ∧ (3 * (p + 1) = 2 * (2 ^ k * v) ∨ 9 * (p + 1) + 4 = 8 * (2 ^ k * v)) :=
  small_precision_unit_charge (l := 3) vp (by decide) positive multiple odd unit bound smaller normal

/-- A comparison whose charges are positive-slope affine odd units below
the given bound for every value of the parameter. -/
def HasRankedUnitComparison (bound source target : AffineBranch) : Prop :=
  ∃ word charges,
    (∀ c ∈ charges, 0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧
      c.1 ≤ bound.1 ∧ c.2 < bound.2) ∧
    checkedComparisonWord source word = some (target, charges)

/-- A uniformly guarded comparison from a branch to its triple, with all
charges at positive-slope, strictly smaller affine odd units. -/
def HasSmallerUnitWord (source : AffineBranch) : Prop :=
  HasRankedUnitComparison source source (3 * source.1, 3 * source.2)

/-- Every successful uniform word on an all-odd prefix either starts on
a known compression family or first charges a branch with multiple halves. -/
theorem all_odd_word_compression_or_multiple_halves (k v l : Nat) (vp : 0 < v)
    {word : String} {charges : List AffineBranch}
    (allowed : ∀ c ∈ charges, 0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧
      c.1 ≤ 2 ^ (k + 3) * 3 ^ l ∧ c.2 < 2 ^ (k + 3) * v - 1)
    (accepted : checkedComparisonWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1) word =
      some ((3 * (2 ^ (k + 3) * 3 ^ l), 3 * (2 ^ (k + 3) * v - 1)), charges)) :
    HasKnownUnitCompression (2 ^ (k + 3) * v) ∨
      ∃ c ∈ charges, ∃ ordinary i s d,
        checkedPath (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1) ordinary = some c ∧
        k + 3 ≤ s ∧ s + 2 ≤ i ∧ 0 < d ∧ s + d = k + 3 + l ∧
        c.1 = 2 ^ i * 3 ^ d ∧ 2 ^ (i - (k + 3)) ≤ 3 ^ (s - (k + 3)) := by
  obtain ⟨target, role, ordinary, checked⟩ := checked_comparison_word_ordinary_prefix accepted
  have pow_odd (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have start_normal := normalizes_all_odd_pair (k + 3) (3 ^ l) v (pow_odd l) vp
  have target_normal := (affine_normalizes_along_path checked).mp start_normal
  rcases role with same | member
  · subst target
    have third := triple_all_odd_normal_form k (3 ^ l) v (pow_odd l) vp
    have equal := congrArg Prod.fst (affine_normal_form_unique target_normal third)
    change (3 : Nat) ^ (k + 3) * 3 ^ l = 3 ^ k * (9 * 3 ^ l) at equal
    rw [pow_add (3 : Nat) k 3, Nat.mul_assoc] at equal
    have cancelled := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) equal
    change 27 * (3 : Nat) ^ l = 9 * 3 ^ l at cancelled
    have positive : 0 < (3 : Nat) ^ l := Nat.pow_pos (by decide)
    omega
  · obtain ⟨positive, sixth, unit, bound, smaller⟩ := allowed target member
    have normalized : AffineNormalizes target (3 ^ (k + 3 + l), 3 ^ (k + 3) * v - 1) := by
      rw [pow_add (3 : Nat) (k + 3) l]
      exact target_normal
    rcases unit_charge_compression_or_multiple_halves vp positive (by omega) (by omega) (by omega)
      bound smaller normalized with comp | ⟨i, s, d, least, halves, extra, total, slope, budget⟩
    · exact Or.inl comp
    · exact Or.inr ⟨target, member, ordinary, i, s, d, checked, least, halves, extra, total, slope, budget⟩

theorem small_precision_word_requires_compression (k v l : Nat) (vp : 0 < v) (precision : l ≤ 4)
    (word : HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)) :
    HasKnownUnitCompression (2 ^ (k + 3) * v) := by
  obtain ⟨text, charges, allowed, checked⟩ := word
  rcases all_odd_word_compression_or_multiple_halves k v l vp allowed checked with
    comp | ⟨c, member, ordinary, i, s, d, trace, least, halves, extra, total, slope, budget⟩
  · exact comp
  · have large := multiple_halves_need_extra_odd_steps least halves budget
    omega

theorem three_ternary_digit_word_requires_compression (k v : Nat) (vp : 0 < v)
    {word : String} {charges : List AffineBranch}
    (allowed : ∀ c ∈ charges, 0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧
      c.1 ≤ 2 ^ (k + 3) * 27 ∧ c.2 < 2 ^ (k + 3) * v - 1)
    (accepted : checkedComparisonWord (2 ^ (k + 3) * 27, 2 ^ (k + 3) * v - 1) word =
      some ((3 * (2 ^ (k + 3) * 27), 3 * (2 ^ (k + 3) * v - 1)), charges)) :
    ∃ p, p % 3 ≠ 0 ∧ (3 * (p + 1) = 2 * (2 ^ (k + 3) * v) ∨ 9 * (p + 1) + 4 = 8 * (2 ^ (k + 3) * v)) :=
  small_precision_word_requires_compression k v 3 vp (by decide) ⟨word, charges, allowed, accepted⟩

private theorem smaller_word_after_substituting {source charge : AffineBranch} {before after : List OrbitMove}
    (first : checkedPath source before = some charge)
    (last : checkedPath (3 * charge.1, 3 * charge.2) after = some (3 * source.1, 3 * source.2))
    (scale shift : Nat)
    (guard : let c := affineSubstitute charge scale shift; let q := affineSubstitute source scale shift
      0 < c.1 ∧ c.1 % 6 = 0 ∧ (c.2 % 6 = 1 ∨ c.2 % 6 = 5) ∧ c.1 ≤ q.1 ∧ c.2 < q.2) :
    HasSmallerUnitWord (affineSubstitute source scale shift) := by
  have first' := checked_path_substitute first scale shift
  have last' := checked_path_substitute last scale shift
  rw [affine_substitute_triple charge, affine_substitute_triple source] at last'
  obtain ⟨word, accepted⟩ := checked_comparison_word_of_two_paths first' last'
  refine ⟨word, [_], ?_, accepted⟩
  intro c member
  simp only [List.mem_singleton] at member
  subst c
  exact guard

/-- Each known contraction can be realized by a single tripling charge
when the source modulus is a positive multiple of `216`. -/
theorem known_unit_compression_has_smaller_unit_word {r x : Nat} (rp : 0 < r) (xp : 0 < x)
    (eight : 8 ∣ x) (comp : HasKnownUnitCompression x) : HasSmallerUnitWord (216 * r, x - 1) := by
  obtain ⟨z, eight⟩ := eight
  rcases comp with ⟨p, unit, first | second⟩
  · let shift := (x - 1) / 24
    have source : x - 1 = 24 * shift + 23 := by dsimp only [shift]; omega
    have charge : p = 16 * shift + 15 := by omega
    have fit : affineSubstitute (24, 23) (9 * r) shift = (216 * r, x - 1) := by
      apply Prod.ext
      · change 24 * (9 * r) = 216 * r
        omega
      · exact source.symm
    rw [← fit]
    apply smaller_word_after_substituting (charge := (16, 15)) (before := [.inverseOdd])
      (after := [.odd, .half, .half, .odd, .double, .double, .inverseOdd]) (by decide) (by decide)
    change 0 < 16 * (9 * r) ∧ 16 * (9 * r) % 6 = 0 ∧
      ((16 * shift + 15) % 6 = 1 ∨ (16 * shift + 15) % 6 = 5) ∧
      16 * (9 * r) ≤ 24 * (9 * r) ∧ 16 * shift + 15 < 24 * shift + 23
    omega
  · let shift := (x - 1) / 72
    have source : x - 1 = 72 * shift + 31 := by dsimp only [shift]; omega
    have charge : p = 64 * shift + 27 := by omega
    have fit : affineSubstitute (72, 31) (3 * r) shift = (216 * r, x - 1) := by
      apply Prod.ext
      · change 72 * (3 * r) = 216 * r
        omega
      · exact source.symm
    rw [← fit]
    apply smaller_word_after_substituting (charge := (64, 27)) (before := [.double, .inverseOdd, .inverseOdd])
      (after := [.odd, .half, .odd, .half, .half, .odd, .double, .double, .inverseOdd]) (by decide) (by decide)
    change 0 < 64 * (3 * r) ∧ 64 * (3 * r) % 6 = 0 ∧
      ((64 * shift + 27) % 6 = 1 ∨ (64 * shift + 27) % 6 = 5) ∧
      64 * (3 * r) ≤ 72 * (3 * r) ∧ 64 * shift + 27 < 72 * shift + 31
    omega

/-- Three or four ternary digits on an all-odd binary prefix give exactly
these two compression families. -/
theorem small_precision_word_iff_compression (k v l : Nat) (vp : 0 < v) (lower : 3 ≤ l) (upper : l ≤ 4) :
    HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1) ↔
      HasKnownUnitCompression (2 ^ (k + 3) * v) := by
  refine ⟨small_precision_word_requires_compression k v l vp upper, ?_⟩
  intro comp
  have binary : (2 : Nat) ^ (k + 3) = 8 * 2 ^ k := by
    rw [pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
  have ternary : (3 : Nat) ^ l = 27 * 3 ^ (l - 3) := by
    change (3 : Nat) ^ l = 3 ^ 3 * 3 ^ (l - 3)
    rw [← pow_add, Nat.add_sub_of_le lower]
  have slope : (2 : Nat) ^ (k + 3) * 3 ^ l = 216 * (2 ^ k * 3 ^ (l - 3)) := by
    rw [binary, ternary]
    change (8 * 2 ^ k) * (27 * 3 ^ (l - 3)) = (8 * 27) * (2 ^ k * 3 ^ (l - 3))
    ac_rfl
  have eight : 8 ∣ (2 : Nat) ^ (k + 3) * v := by
    rw [binary, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  rw [slope]
  exact known_unit_compression_has_smaller_unit_word
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
    (Nat.mul_pos (Nat.two_pow_pos _) vp) eight comp

theorem three_ternary_digit_word_iff_compression (k v : Nat) (vp : 0 < v) :
    HasSmallerUnitWord (2 ^ (k + 3) * 27, 2 ^ (k + 3) * v - 1) ↔
      ∃ p, p % 3 ≠ 0 ∧ (3 * (p + 1) = 2 * (2 ^ (k + 3) * v) ∨ 9 * (p + 1) + 4 = 8 * (2 ^ (k + 3) * v)) :=
  small_precision_word_iff_compression k v 3 vp (by decide) (by decide)

theorem four_ternary_digit_word_iff_compression (k v : Nat) (vp : 0 < v) :
    HasSmallerUnitWord (2 ^ (k + 3) * 81, 2 ^ (k + 3) * v - 1) ↔ HasKnownUnitCompression (2 ^ (k + 3) * v) :=
  small_precision_word_iff_compression k v 4 vp (by decide) (by decide)

end CollatzResearch

#print axioms CollatzResearch.no_smaller_unit_word_for_minus_one
#print axioms CollatzResearch.no_smaller_affine_word_for_all_odd_prefix
#print axioms CollatzResearch.two_ternary_digit_unit_charge
#print axioms CollatzResearch.two_ternary_digit_word_requires_compression
#print axioms CollatzResearch.two_ternary_digit_compression_has_paths
#print axioms CollatzResearch.two_ternary_digit_word_iff_compression
#print axioms CollatzResearch.unit_charge_compression_or_multiple_halves
#print axioms CollatzResearch.all_odd_word_compression_or_multiple_halves
#print axioms CollatzResearch.three_ternary_digit_unit_charge
#print axioms CollatzResearch.three_ternary_digit_word_requires_compression
#print axioms CollatzResearch.three_ternary_digit_word_iff_compression
#print axioms CollatzResearch.four_ternary_digit_word_iff_compression
