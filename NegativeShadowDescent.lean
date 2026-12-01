import UnitTripling
import LateForwardDescent
import FirstBandTripling

namespace CollatzResearch

theorem ordinary_comparison_word_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {source target : AffineBranch} {word : String}
    (checked : checkedComparisonWord source word = some (target, [])) (t : Nat) :
    label (affineValue source t) = label (affineValue target t) := by
  obtain ⟨endBranch, whereEnd, path, walked⟩ :=
    checked_comparison_word_ordinary_prefix checked
  have end_eq : endBranch = target := by simpa using whereEnd
  subst endBranch
  exact checkedPath_sound label halve odd (word := path) walked t

theorem shortcut_iterate_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (length x : Nat) : label ((shortcut^[length]) x) = label x := by
  have stable (a : Nat) : label (shortcut a) = label a := by
    unfold shortcut
    split
    next even =>
      have eq : a = 2 * (a / 2) := by omega
      exact (halve (a / 2)).symm.trans (congrArg label eq.symm)
    next not_even =>
      have left : a = 2 * (a / 2) + 1 := by omega
      have right : (3 * a + 1) / 2 = 3 * (a / 2) + 2 := by omega
      rw [right, ← odd, ← left]
  induction length with
  | zero => rfl
  | succ length ih => rw [Function.iterate_succ_apply', stable, ih]

/-- This ordinary path returns to an affine branch with intercept minus
one when expressed in the original source variable. -/
theorem negative_one_shadow_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (32768 * t + 18559) = label (27 * (32768 * t + 18559) - 1) := by
  have checked : checkedComparisonWord (32768, 18559)
      "OOOOOOOHOHHOOHHIDIIDIDDDIIDIDD" = some ((884736, 501092), []) := by decide
  have same := ordinary_comparison_word_labels label halve odd checked t
  unfold affineValue at same
  have offset : 27 * (32768 * t + 18559) - 1 = 884736 * t + 501092 := by omega
  rw [offset]
  exact same

theorem smaller_start_from_scaled_shadow (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (n_pos : 0 < n) (at_shadow : label n = label (27 * n - 1))
    (extra : Nat) (ternary : 3 ^ (6 + extra) ∣ n) :
    ∃ m, 0 < m ∧ m < n ∧
      3 ^ (6 + extra) * (m + 1) = 2 ^ (9 + extra) * n ∧ label m = label n := by
  obtain ⟨u, form⟩ := ternary
  have positive : 0 < u := by
    by_contra! zero
    have u_zero : u = 0 := by omega
    simp [u_zero] at form
    omega
  let m := 2 ^ (9 + extra) * u - 1
  have m_pos : 0 < m := by
    have two : 2 ≤ (2 : Nat) ^ (9 + extra) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ 9 + extra by omega)
    have grow : 2 ≤ 2 ^ (9 + extra) * u :=
      two.trans (Nat.le_mul_of_pos_right _ positive)
    omega
  have gain : (2 : Nat) ^ (9 + extra) < 3 ^ (6 + extra) := by
    rw [pow_add, pow_add]
    calc
      _ < (3 : Nat) ^ 6 * 2 ^ extra :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have m_lt : m < n := by
    have scaled := Nat.mul_lt_mul_of_pos_right gain positive
    omega
  have m_succ : m + 1 = 2 ^ (9 + extra) * u := by omega
  have exact_scale : 3 ^ (6 + extra) * (m + 1) = 2 ^ (9 + extra) * n := by
    rw [m_succ, form]
    ac_rfl
  have hit : (shortcut^[9 + extra]) m = 27 * n - 1 := by
    unfold m
    rw [all_odd_stretch positive]
    have scale : 3 ^ (9 + extra) * u = 27 * n := by
      rw [form, show 9 + extra = 3 + (6 + extra) by omega, pow_add,
        show (3 : Nat) ^ 3 = 27 by decide, Nat.mul_assoc]
    rw [scale]
  have labeled := shortcut_iterate_label label halve odd (9 + extra) m
  rw [hit] at labeled
  exact ⟨m, m_pos, m_lt, exact_scale, labeled.symm.trans at_shadow.symm⟩

/-- The signed fixed-point comparison permits an arbitrarily small
source ratio if sufficiently many zero ternary digits are specified. -/
theorem negative_one_shadow_smaller_start (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (binary : n % 32768 = 18559) (extra : Nat)
    (ternary : 3 ^ (6 + extra) ∣ n) :
    ∃ m, 0 < m ∧ m < n ∧
      3 ^ (6 + extra) * (m + 1) = 2 ^ (9 + extra) * n ∧ label m = label n := by
  have source : n = 32768 * (n / 32768) + 18559 := by omega
  have at_shadow : label n = label (27 * n - 1) := by
    simpa only [← source] using negative_one_shadow_label label halve odd (n / 32768)
  exact smaller_start_from_scaled_shadow label halve odd (by omega) at_shadow extra ternary

private theorem middle_drop_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {z : Nat} (z_odd : z % 2 = 1) (drop : oddCrestDigit (3 * z + 2) = 3) :
    label (3 * z + 2) = label z := by
  let y := 3 * z + 2
  have y_odd : y % 2 = 1 := by dsimp [y]; omega
  obtain ⟨k, u, part, u_odd⟩ := power_two_odd_part ((y + 1) / 2) (by omega)
  have form : y + 1 = 2 ^ (k + 1) * u := by
    rw [pow_succ', Nat.mul_assoc, ← part]
    omega
  change oddCrestDigit y = 3 at drop
  rw [odd_crest_digit_of_form form u_odd] at drop
  have down := odd_run_drop_by_crest label halve odd form drop
  have first : z = 2 * (z / 2) + 1 := by omega
  have next : (y - 1) / 2 = 3 * (z / 2) + 2 := by dsimp [y]; omega
  rw [next, ← odd (z / 2), ← first] at down
  exact down

private theorem middle_drop_shadow_from_paths (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {source smaller target : AffineBranch} {forward backward : String} (t : Nat)
    (arrive : checkedComparisonWord source forward = some ((3 * smaller.1, 3 * smaller.2 + 2), []))
    (leave : checkedComparisonWord smaller backward = some (target, []))
    (z_odd : affineValue smaller t % 2 = 1)
    (drop : oddCrestDigit (3 * affineValue smaller t + 2) = 3) :
    label (affineValue source t) = label (affineValue target t) := by
  have first := ordinary_comparison_word_labels label halve odd arrive t
  have rescale : affineValue (3 * smaller.1, 3 * smaller.2 + 2) t = 3 * affineValue smaller t + 2 := by
    unfold affineValue
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [rescale] at first
  exact first.trans ((middle_drop_comparison label halve odd z_odd drop).trans
    (ordinary_comparison_word_labels label halve odd leave t))

set_option maxRecDepth 1024 in
/-- Three later-site comparisons reach the same scaled shadow. They
depend on a dropping odd run at the middle site, with no bound on its length. -/
theorem dropping_middle_scaled_shadows (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {t : Nat} (parameter_odd : t % 2 = 1) :
    (oddCrestDigit (6561 * t + 410) = 3 →
      label (2048 * t + 127) = label (27 * (2048 * t + 127) - 1)) ∧
    (oddCrestDigit (59049 * t + 8996) = 3 →
      label (16384 * t + 2495) = label (27 * (16384 * t + 2495) - 1)) ∧
    (oddCrestDigit (59049 * t + 2768) = 3 →
      label (16384 * t + 767) = label (27 * (16384 * t + 767) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro drop
    have middle : 3 * affineValue (2187, 136) t + 2 = 6561 * t + 410 := by
      change 3 * (2187 * t + 136) + 2 = _
      omega
    have same := middle_drop_shadow_from_paths label halve odd
      (source := (2048, 127)) (smaller := (2187, 136)) (target := (55296, 3428))
      (forward := "OOOOOOOHOHH") (backward := "DIDDDIIDIDD") t
      (by decide) (by decide) (by change (2187 * t + 136) % 2 = 1; omega)
      (by simpa only [middle] using drop)
    rw [show 27 * (2048 * t + 127) - 1 = 55296 * t + 3428 by omega]
    exact same
  · intro drop
    have middle : 3 * affineValue (19683, 2998) t + 2 = 59049 * t + 8996 := by
      change 3 * (19683 * t + 2998) + 2 = _
      omega
    have same := middle_drop_shadow_from_paths label halve odd
      (source := (16384, 2495)) (smaller := (19683, 2998)) (target := (442368, 67364))
      (forward := "OOOOOOHOOOHOHH") (backward := "DIDIDDDIIIDIDD") t
      (by decide) (by decide) (by change (19683 * t + 2998) % 2 = 1; omega)
      (by simpa only [middle] using drop)
    rw [show 27 * (16384 * t + 2495) - 1 = 442368 * t + 67364 by omega]
    exact same
  · intro drop
    have middle : 3 * affineValue (19683, 922) t + 2 = 59049 * t + 2768 := by
      change 3 * (19683 * t + 922) + 2 = _
      omega
    have same := middle_drop_shadow_from_paths label halve odd
      (source := (16384, 767)) (smaller := (19683, 922)) (target := (442368, 20708))
      (forward := "OOOOOOOOHOHOHH") (backward := "DIDDIDIDIIDIDD") t
      (by decide) (by decide) (by change (19683 * t + 922) % 2 = 1; omega)
      (by simpa only [middle] using drop)
    rw [show 27 * (16384 * t + 767) - 1 = 442368 * t + 20708 by omega]
    exact same

/-- Six inverse steps from the fourteenth site give a smaller source on
this entire binary class without a ternary restriction. -/
theorem later_inverse_251_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (16384 * t + 251) = label (15552 * t + 239) := by
  have checked : checkedComparisonWord (16384, 251)
      "OOHOOHOOOOOOHHIDIIII" = some ((15552, 239), []) := by decide
  exact ordinary_comparison_word_labels label halve odd checked t

/-- The forty-four checked ordinary edges reach the affine lift of
the signed eleven-cycle through minus seventeen. -/
theorem negative_seventeen_shadow_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (4194304 * t + 157823) = label (81 * (4194304 * t + 157823) - 17) := by
  have step1 : checkedComparisonWord (4194304, 157823)
    "OOOOOOOHOHH" = some ((13436928, 505607), []) := by decide
  have step2 : checkedComparisonWord (13436928, 505607)
    "OOOHOHHOOHH" = some ((4782969, 179975), []) := by decide
  have step3 : checkedComparisonWord (4782969, 179975)
    "IDIIDIDDDID" = some ((40310784, 1516810), []) := by decide
  have step4 : checkedComparisonWord (40310784, 1516810)
    "DIDDDDIIIID" = some ((339738624, 12783646), []) := by decide
  have same := (ordinary_comparison_word_labels label halve odd step1 t).trans
    ((ordinary_comparison_word_labels label halve odd step2 t).trans
    ((ordinary_comparison_word_labels label halve odd step3 t).trans
      (ordinary_comparison_word_labels label halve odd step4 t)))
  rw [show 81 * (4194304 * t + 157823) - 17 = 339738624 * t + 12783646 by omega]
  exact same

/-- An odd inverse at the native site gives a smaller positive branch
without imposing a ternary congruence. -/
theorem rising_157823_single_inverse_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (4194304 * t + 157823) = label (3188646 * t + 119983) := by
  have first : checkedComparisonWord (4194304, 157823)
    "OOOOOOOHOHH" = some ((13436928, 505607), []) := by decide
  have second : checkedComparisonWord (13436928, 505607)
    "OOOHOHHOOHHI" = some ((3188646, 119983), []) := by decide
  exact (ordinary_comparison_word_labels label halve odd first t).trans
    (ordinary_comparison_word_labels label halve odd second t)

/-- These sources belong to the first of the middle-site families, with
a rising middle odd run throughout the complete binary class. -/
theorem negative_seventeen_branch_middle_crest (t : Nat) :
    oddCrestDigit (6561 * (2048 * t + 77) + 410) = 1 := by
  have form : 505607 + 1 = 2 ^ (2 + 1) * 63201 := by decide
  have base : oddCrestDigit 505607 = 1 := by
    rw [odd_crest_digit_of_form form (by decide)]
    decide
  have lifted := odd_crest_digit_lift form (by decide) (419904 * t)
  rw [base] at lifted
  change oddCrestDigit (505607 + 32 * (419904 * t)) = 1 at lifted
  rw [show 6561 * (2048 * t + 77) + 410 = 505607 + 32 * (419904 * t) by omega]
  exact lifted

private theorem negative_seventeen_cycle_lift (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {w : Nat} (positive : 0 < w) :
    label (2048 * w - 17) = label (2187 * w - 17) := by
  have checked : checkedComparisonWord (2048, 2031)
    "OOOOHOOOHHH" = some ((2187, 2170), []) := by decide
  have same := ordinary_comparison_word_labels label halve odd checked (w - 1)
  change label (2048 * (w - 1) + 2031) = label (2187 * (w - 1) + 2170) at same
  rw [show 2048 * w - 17 = 2048 * (w - 1) + 2031 by omega,
    show 2187 * w - 17 = 2187 * (w - 1) + 2170 by omega]
  exact same

theorem centered_cycle_label_powers (label : Nat → Bool) {a b center : Nat}
    (a_pos : 0 < a) (b_pos : 0 < b)
    (step : ∀ {w}, 0 < w → label (a * w - center) = label (b * w - center))
    (periods : Nat) {w : Nat} (positive : 0 < w) :
    label (a ^ periods * w - center) = label (b ^ periods * w - center) := by
  induction periods generalizing w with
  | zero => simp
  | succ periods ih =>
    calc
      _ = label (a * (a ^ periods * w) - center) := by rw [pow_succ', Nat.mul_assoc]
      _ = label (b * (a ^ periods * w) - center) := step (Nat.mul_pos (Nat.pow_pos a_pos) positive)
      _ = label (a ^ periods * (b * w) - center) := by
        rw [show b * (a ^ periods * w) = a ^ periods * (b * w) by ac_rfl]
      _ = _ := by
        rw [pow_succ, Nat.mul_assoc]
        exact ih (Nat.mul_pos b_pos positive)

theorem negative_seventeen_cycle_powers (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (periods : Nat) {w : Nat} (positive : 0 < w) :
    label (2048 ^ periods * w - 17) = label (2187 ^ periods * w - 17) :=
  centered_cycle_label_powers label (by decide) (by decide)
    (fun positive => negative_seventeen_cycle_lift label halve odd positive) periods positive

/-- A sufficiently deep zero ternary refinement of the rising branch
admits a smaller positive start by reversing the lifted eleven-cycle. -/
theorem negative_seventeen_shadow_smaller_start (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n : Nat}
    (binary : n % 4194304 = 157823) (extra : Nat)
    (ternary : 3 ^ (465 + 7 * extra) ∣ n) :
    ∃ m, 0 < m ∧ m < n ∧
      2187 ^ (67 + extra) * (m + 17) = 81 * 2048 ^ (67 + extra) * n ∧ label m = label n := by
  obtain ⟨w, form⟩ := ternary
  let periods := 67 + extra
  have n_pos : 0 < n := by omega
  have w_pos : 0 < w := by
    by_contra! h
    have w_zero : w = 0 := by omega
    simp [w_zero] at form
    omega
  have first : (2187 : Nat) ^ periods = 81 * 3 ^ (465 + 7 * extra) := by
    have exponent : 7 * periods = 4 + (465 + 7 * extra) := by dsimp [periods]; omega
    rw [show (2187 : Nat) = 3 ^ 7 by decide, ← pow_mul, exponent, pow_add]
    rfl
  have gain : (81 : Nat) * 2048 ^ periods < 2187 ^ periods := by
    dsimp [periods]
    rw [pow_add, pow_add, ← Nat.mul_assoc]
    calc
      _ < (2187 : Nat) ^ 67 * 2048 ^ extra :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have coefficient : (2048 : Nat) ^ periods < 3 ^ (465 + 7 * extra) := by
    rw [first] at gain
    exact Nat.lt_of_mul_lt_mul_left gain
  have base : 2048 ≤ (2048 : Nat) ^ periods := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2048 : Nat))
      (show 1 ≤ periods by dsimp [periods]; omega)
  let m := 2048 ^ periods * w - 17
  have lifted : 2048 ≤ (2048 : Nat) ^ periods * w :=
    base.trans (Nat.le_mul_of_pos_right _ w_pos)
  have m_pos : 0 < m := by omega
  have m_lt : m < n := by
    have comparison := Nat.mul_lt_mul_of_pos_right coefficient w_pos
    omega
  have m_add : m + 17 = 2048 ^ periods * w := by omega
  have size : 2187 ^ periods * (m + 17) = 81 * 2048 ^ periods * n := by
    rw [first, m_add, form]
    ac_rfl
  have shadow := negative_seventeen_cycle_powers label halve odd periods w_pos
  have offset : (2187 : Nat) ^ periods * w = 81 * n := by
    rw [first, form, Nat.mul_assoc]
  rw [offset] at shadow
  have source : n = 4194304 * (n / 4194304) + 157823 := by omega
  have same : label n = label (81 * n - 17) := by
    simpa only [← source] using negative_seventeen_shadow_label label halve odd (n / 4194304)
  exact ⟨m, m_pos, m_lt, size, shadow.trans same.symm⟩

/-- Eight ordinary inverse edges from the signed eleven-cycle lift
give a different affine branch with a long all-odd incoming arm. -/
theorem rising_branch_short_ternary_smaller_start (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n : Nat}
    (binary : n % 4194304 = 157823) (extra : Nat)
    (ternary : 3 ^ (14 + extra) ∣ 256 * n - 54) :
    ∃ m, 0 < m ∧ m < n ∧
      3 ^ (14 + extra) * (m + 1) = 2 ^ (14 + extra) * (256 * n - 54) ∧ label m = label n := by
  have n_pos : 0 < n := by omega
  have source : n = 4194304 * (n / 4194304) + 157823 := by omega
  have initial : label n = label (81 * n - 17) := by
    simpa only [← source] using negative_seventeen_shadow_label label halve odd (n / 4194304)
  have checked : checkedComparisonWord (81, 64)
      "DDDIIIDI" = some ((256, 201), []) := by decide
  have at_site := ordinary_comparison_word_labels label halve odd checked (n - 1)
  change label (81 * (n - 1) + 64) = label (256 * (n - 1) + 201) at at_site
  rw [show 81 * (n - 1) + 64 = 81 * n - 17 by omega,
    show 256 * (n - 1) + 201 = 256 * n - 55 by omega] at at_site
  obtain ⟨u, form⟩ := ternary
  have u_pos : 0 < u := by
    by_contra! h
    have u_zero : u = 0 := by omega
    simp [u_zero] at form
    omega
  let k := 14 + extra
  change 256 * n - 54 = 3 ^ k * u at form
  let m := 2 ^ k * u - 1
  have two : 2 ≤ (2 : Nat) ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 1 ≤ k by dsimp [k]; omega)
  have m_greater := two.trans (Nat.le_mul_of_pos_right (2 ^ k) u_pos)
  have m_pos : 0 < m := by omega
  have m_succ : m + 1 = 2 ^ k * u := by omega
  have enough : (256 : Nat) * 2 ^ k < 3 ^ k := by
    dsimp [k]
    rw [pow_add, pow_add, ← Nat.mul_assoc]
    calc
      _ < (3 : Nat) ^ 14 * 2 ^ extra :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have size : 3 ^ k * (m + 1) = 2 ^ k * (256 * n - 54) := by
    rw [m_succ, form]
    ac_rfl
  have m_lt : m < n := by
    have before : 3 ^ k * (m + 1) ≤ 2 ^ k * (256 * n) := by
      rw [size]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have after : 2 ^ k * (256 * n) < 3 ^ k * n := by
      rw [show 2 ^ k * (256 * n) = (256 * 2 ^ k) * n by ac_rfl]
      exact Nat.mul_lt_mul_of_pos_right enough n_pos
    have strict := Nat.lt_of_mul_lt_mul_left (before.trans_lt after)
    omega
  have hit : (shortcut^[k]) m = 256 * n - 55 := by
    unfold m
    rw [all_odd_stretch u_pos]
    rw [← show 256 * n - 54 = 3 ^ k * u from form]
    omega
  have same := shortcut_iterate_label label halve odd k m
  rw [hit] at same
  exact ⟨m, m_pos, m_lt, size, same.symm.trans (initial.trans at_site).symm⟩

private def integerShadowInverseLayer (states : List (Int × Nat)) : List (Int × Nat) :=
  states.flatMap fun (x, odds) =>
    if x % 3 = 2 then [(2 * x, odds), ((2 * x - 1) / 3, odds + 1)]
    else [(2 * x, odds)]

/-- The first four odd inverses at this signed reference cannot fit
within seven steps. -/
theorem negative_seventeen_seven_step_odd_counts :
    ((integerShadowInverseLayer^[7]) [(-17, 0)]).all
      (fun state => decide (state.2 < 4)) = true := by
  decide

/-- Once at least four doublings are required, a gain above 81 cannot
occur with fewer than eighteen odd inverses. -/
theorem negative_seventeen_contraction_needs_eighteen {clock odds : Nat}
    (prefix_cost : odds + 4 ≤ clock) (gain : 81 * 2 ^ clock < 3 ^ odds) :
    18 ≤ odds := by
  by_contra! small
  let d := 17 - odds
  have sum : odds + d = 17 := by dsimp [d]; omega
  have p : (3 : Nat) ^ odds * 2 ^ d < (1296 * 2 ^ odds) * 2 ^ d := by
    calc
      _ ≤ 3 ^ odds * 3 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ 17 := by rw [← pow_add, sum]
      _ < 1296 * 2 ^ 17 := by decide
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, sum]
  have under : (3 : Nat) ^ odds < 1296 * 2 ^ odds := Nat.lt_of_mul_lt_mul_right p
  have fit : 1296 * 2 ^ odds ≤ 81 * 2 ^ clock := by
    calc
      _ = 81 * 2 ^ (odds + 4) := by
        rw [pow_add, show (2 : Nat) ^ 4 = 16 by decide, Nat.mul_comm (2 ^ odds), ← Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) prefix_cost)
  exact (not_lt_of_ge (under.le.trans fit)) gain

#print axioms negative_one_shadow_smaller_start
#print axioms dropping_middle_scaled_shadows
#print axioms later_inverse_251_label
#print axioms negative_seventeen_shadow_smaller_start
#print axioms negative_seventeen_branch_middle_crest
#print axioms rising_157823_single_inverse_label
#print axioms rising_branch_short_ternary_smaller_start
#print axioms negative_seventeen_contraction_needs_eighteen

end CollatzResearch
