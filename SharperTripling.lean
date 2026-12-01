import DirectedTripling
import LateForwardDescent

namespace CollatzResearch

private theorem shortcut_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (n : Nat) :
    label (shortcut n) = label n := by
  by_cases even : n % 2 = 0
  · rw [shortcut, if_pos even]
    have eq : 2 * (n / 2) = n := by omega
    simpa only [eq] using (halve (n / 2)).symm
  · rw [shortcut, if_neg even]
    have source : 2 * (n / 2) + 1 = n := by omega
    have target : 3 * (n / 2) + 2 = (3 * n + 1) / 2 := by omega
    simpa only [source, target] using (odd_step (n / 2)).symm

private theorem iterate_label {label : Nat → Bool} (step : ∀ n, label (shortcut n) = label n)
    (j n : Nat) : label ((shortcut^[j]) n) = label n := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', step, ih]

theorem power_two_odd_part (a : Nat) (positive : 0 < a) :
    ∃ h u, a = 2 ^ h * u ∧ u % 2 = 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases odd : a % 2 = 1
    · exact ⟨0, a, by simp, odd⟩
    · obtain ⟨h, u, sub, u_odd⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨h + 1, u, ?_, u_odd⟩
      calc
        _ = 2 * (a / 2) := by omega
        _ = _ := by rw [sub, pow_succ', Nat.mul_assoc]

private theorem run_two_smaller (t : Nat) :
    (shortcut^[2]) (3 * (4 * t + 3) - 1) = (shortcut^[2]) (4 * t + 3 - 1) := by
  have left_one : shortcut (12 * t + 8) = 6 * t + 4 := by
    simp only [shortcut, if_pos (show (12 * t + 8) % 2 = 0 by omega)]; omega
  have left_two : shortcut (6 * t + 4) = 3 * t + 2 := by
    simp only [shortcut, if_pos (show (6 * t + 4) % 2 = 0 by omega)]; omega
  have right_one : shortcut (4 * t + 2) = 2 * t + 1 := by
    simp only [shortcut, if_pos (show (4 * t + 2) % 2 = 0 by omega)]; omega
  have right_two : shortcut (2 * t + 1) = 3 * t + 2 := by
    simp only [shortcut, if_neg (show (2 * t + 1) % 2 ≠ 0 by omega)]; omega
  rw [show 3 * (4 * t + 3) - 1 = 12 * t + 8 by omega, show 4 * t + 3 - 1 = 4 * t + 2 by omega]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    left_one, left_two, right_one, right_two]

private theorem three_shortcuts_on_triple_of_minus_one (u : Nat) (positive : 0 < u) :
    (shortcut^[3]) (3 * (8 * u - 1)) = 9 * u - 1 := by
  have first : shortcut (24 * u - 3) = 36 * u - 4 := by
    simp only [shortcut, if_neg (show (24 * u - 3) % 2 ≠ 0 by omega)]
    omega
  have second : shortcut (36 * u - 4) = 18 * u - 2 := by
    simp only [shortcut, if_pos (show (36 * u - 4) % 2 = 0 by omega)]
    omega
  have third : shortcut (18 * u - 2) = 9 * u - 1 := by
    simp only [shortcut, if_pos (show (18 * u - 2) % 2 = 0 by omega)]
    omega
  rw [show 3 * (8 * u - 1) = 24 * u - 3 by omega]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first, second, third]

private theorem all_odd_prefix_on_triple (k u : Nat) (positive : 0 < u) :
    (shortcut^[k + 3]) (3 * (2 ^ (k + 3) * u - 1)) = 3 ^ k * (9 * u) - 1 := by
  have scale : (2 : Nat) ^ (k + 3) * u = 8 * (2 ^ k * u) := by
    rw [pow_add, show (2 : Nat) ^ 3 = 8 by decide]
    ac_rfl
  rw [scale, Function.iterate_add_apply, three_shortcuts_on_triple_of_minus_one _
    (Nat.mul_pos (Nat.two_pow_pos _) positive)]
  rw [show 9 * (2 ^ k * u) = 2 ^ k * (9 * u) by ac_rfl]
  exact all_odd_stretch (by omega)

private theorem initial_odd_prefix_pair (k u : Nat) (positive : 0 < u) :
    (shortcut^[k + 3]) (2 ^ (k + 3) * u - 1) = 3 * (3 ^ (k + 2) * u) - 1 ∧
    (shortcut^[k + 3]) (3 * (2 ^ (k + 3) * u - 1)) = 3 ^ (k + 2) * u - 1 := by
  constructor
  · rw [all_odd_stretch positive, show (3 : Nat) ^ (k + 3) = 3 * 3 ^ (k + 2) from pow_succ' 3 (k + 2),
      Nat.mul_assoc]
  · rw [all_odd_prefix_on_triple k u positive, pow_add (3 : Nat) k 2, Nat.mul_assoc]
    rfl

/-- After at least three initial odd shortcuts followed by two halvings,
the orbits of the cofactor and its triple have already met. -/
theorem initial_odd_run_then_two_halves_joins_triple (k u : Nat) (positive : 0 < u)
    (residue : (3 ^ (k + 2) * u) % 4 = 3) :
    (shortcut^[2 + (k + 3)]) (2 ^ (k + 3) * u - 1) =
      (shortcut^[2 + (k + 3)]) (3 * (2 ^ (k + 3) * u - 1)) := by
  let z := 3 ^ (k + 2) * u
  obtain ⟨lhs, rhs⟩ := initial_odd_prefix_pair k u positive
  simp only [Function.iterate_add_apply shortcut 2 (k + 3)]
  rw [lhs, rhs]
  have form : z = 4 * (z / 4) + 3 := by change z % 4 = 3 at residue; omega
  change (shortcut^[2]) (3 * z - 1) = (shortcut^[2]) (z - 1)
  rw [form]
  exact run_two_smaller _

def InitialOddRunThenTwoHalves (q : Nat) : Prop :=
  ∃ k u, 0 < u ∧ q = 2 ^ (k + 3) * u - 1 ∧ (3 ^ (k + 2) * u) % 4 = 3

theorem initial_odd_run_then_two_halves_rules_out_failure (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat}
    (shape : InitialOddRunThenTwoHalves q) : ¬ FailedTripling label q := by
  obtain ⟨k, u, positive, rfl, residue⟩ := shape
  have same := initial_odd_run_then_two_halves_joins_triple k u positive residue
  have stable := iterate_label (shortcut_label label halve odd_step) (2 + (k + 3))
  have endpoints := (stable _).symm.trans ((congrArg label same).trans (stable _))
  intro failed
  exact Bool.noConfusion (failed.1.symm.trans (endpoints.trans failed.2))

private theorem three_shortcuts_of_interleaved_halves (w : Nat) :
    (shortcut^[3]) (3 * (8 * w + 1) - 1) = 9 * w + 1 ∧
    (shortcut^[3]) (8 * w + 1 - 1) = w := by
  have first : shortcut (24 * w + 2) = 12 * w + 1 := by
    simp only [shortcut, if_pos (show (24 * w + 2) % 2 = 0 by omega)]
    omega
  have second : shortcut (12 * w + 1) = 18 * w + 2 := by
    simp only [shortcut, if_neg (show (12 * w + 1) % 2 ≠ 0 by omega)]
    omega
  have third : shortcut (18 * w + 2) = 9 * w + 1 := by
    simp only [shortcut, if_pos (show (18 * w + 2) % 2 = 0 by omega)]
    omega
  have half (m : Nat) : shortcut (2 * m) = m := by
    rw [shortcut, if_pos (show (2 * m) % 2 = 0 by omega)]
    omega
  rw [show 3 * (8 * w + 1) - 1 = 24 * w + 2 by omega,
    show 8 * w + 1 - 1 = 2 * (2 * (2 * w)) by omega]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  exact ⟨by rw [first, second, third], by rw [half, half, half]⟩

/-- Three steps of the form half, odd, half on the cofactor, after a long
initial odd run, give the exact comparison between `9*w+1` and `w`. -/
theorem initial_odd_run_then_interleaved_halves (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k u : Nat) (positive : 0 < u) (residue : (3 ^ (k + 2) * u) % 8 = 1) :
    let w := (3 ^ (k + 2) * u) / 8
    FailedTripling label (2 ^ (k + 3) * u - 1) ↔ label (9 * w + 1) = true ∧ label w = false := by
  dsimp only
  let z := 3 ^ (k + 2) * u
  let q := 2 ^ (k + 3) * u - 1
  let w := z / 8
  have form : z = 8 * w + 1 := by change z % 8 = 1 at residue; dsimp [w]; omega
  obtain ⟨left, right⟩ := initial_odd_prefix_pair k u positive
  have arms : (shortcut^[3 + (k + 3)]) q = 9 * w + 1 ∧ (shortcut^[3 + (k + 3)]) (3 * q) = w := by
    simp only [Function.iterate_add_apply shortcut 3 (k + 3), q, left, right]
    change (shortcut^[3]) (3 * z - 1) = 9 * w + 1 ∧ (shortcut^[3]) (z - 1) = w
    rw [form]
    exact three_shortcuts_of_interleaved_halves w
  have stable := iterate_label (shortcut_label label halve odd_step) (3 + (k + 3))
  have first := (stable q).symm.trans (congrArg label arms.1)
  have third := (stable (3 * q)).symm.trans (congrArg label arms.2)
  change FailedTripling label q ↔ label (9 * w + 1) = true ∧ label w = false
  simp only [FailedTripling, first, third]

private theorem run_two_tripled (t : Nat) :
    (shortcut^[2]) (3 * (4 * t + 1) - 1) = (shortcut^[3]) (2 * (3 * (4 * t + 1) - 1) + 1) := by
  have left_one : shortcut (12 * t + 2) = 6 * t + 1 := by
    simp only [shortcut, if_pos (show (12 * t + 2) % 2 = 0 by omega)]; omega
  have left_two : shortcut (6 * t + 1) = 9 * t + 2 := by
    simp only [shortcut, if_neg (show (6 * t + 1) % 2 ≠ 0 by omega)]; omega
  have right_one : shortcut (24 * t + 5) = 36 * t + 8 := by
    simp only [shortcut, if_neg (show (24 * t + 5) % 2 ≠ 0 by omega)]; omega
  have right_two : shortcut (36 * t + 8) = 18 * t + 4 := by
    simp only [shortcut, if_pos (show (36 * t + 8) % 2 = 0 by omega)]; omega
  have right_three : shortcut (18 * t + 4) = 9 * t + 2 := by
    simp only [shortcut, if_pos (show (18 * t + 4) % 2 = 0 by omega)]; omega
  rw [show 3 * (4 * t + 1) - 1 = 12 * t + 2 by omega,
    show 2 * (12 * t + 2) + 1 = 24 * t + 5 by omega]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    left_one, left_two, right_one, right_two, right_three]

/-- The lower crest condition gives an ordinary comparison with the
smaller neighbour for every initial odd-run length. -/
theorem odd_run_drop_by_crest (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n k u : Nat} (form : n + 1 = 2 ^ (k + 1) * u)
    (low : (3 ^ k * u) % 4 = 3) : label n = label ((n - 1) / 2) := by
  let z := 3 ^ k * u
  have u_pos : 0 < u := by
    have positive : 0 < 2 ^ (k + 1) * u := by omega
    exact Nat.pos_of_ne_zero (fun zero => by simp [zero] at positive)
  have input : n = 2 ^ (k + 1) * u - 1 := by omega
  have lower : (n - 1) / 2 = 2 ^ k * u - 1 := by
    rw [pow_succ', Nat.mul_assoc] at form
    omega
  let step := shortcut_label label halve odd_step
  have at_n : label (3 * z - 1) = label n := by
    have trace := iterate_label step (k + 1) n
    rw [input, all_odd_stretch u_pos, pow_succ', Nat.mul_assoc] at trace
    exact trace.trans (congrArg label input).symm
  have at_lower : label (z - 1) = label ((n - 1) / 2) := by
    have trace := iterate_label step k ((n - 1) / 2)
    rwa [lower, all_odd_stretch u_pos, ← lower] at trace
  have z_eq : z = 4 * (z / 4) + 3 := by change z % 4 = 3 at low; omega
  have common : (shortcut^[2]) (3 * z - 1) = (shortcut^[2]) (z - 1) := by
    rw [z_eq]
    exact run_two_smaller (z / 4)
  have same := (iterate_label step 2 (3 * z - 1)).symm.trans
    ((congrArg label common).trans (iterate_label step 2 (z - 1)))
  exact at_n.symm.trans (same.trans at_lower)

/-- An odd start shares its future label with one of two explicit neighbours
by comparing the endpoints of their initial odd runs. -/
theorem odd_run_label_split (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (odd : n % 2 = 1) :
    label n = label ((n - 1) / 2) ∨ label n = label (2 * n + 1) := by
  obtain ⟨h, u, form, u_odd⟩ := power_two_odd_part (n + 1) (by omega)
  cases h with
  | zero => simp only [pow_zero, one_mul] at form; omega
  | succ k =>
    let z := 3 ^ k * u
    let step := shortcut_label label halve odd_step
    have u_pos : 0 < u := by omega
    have z_odd : z % 2 = 1 := by
      have odd_u : Odd u := ⟨u / 2, by omega⟩
      exact Nat.odd_iff.mp (((show Odd (3 : Nat) by decide).pow).mul odd_u)
    have input : n = 2 ^ (k + 1) * u - 1 := by omega
    have at_n : label (3 * z - 1) = label n := by
      have e := iterate_label step (k + 1) n
      rw [input, all_odd_stretch u_pos, pow_succ', Nat.mul_assoc] at e
      exact e.trans (congrArg label input).symm
    by_cases high : z % 4 = 3
    · exact Or.inl (odd_run_drop_by_crest label halve odd_step form high)
    ·
      have other_input : 2 * n + 1 = 2 ^ (k + 1) * (2 * u) - 1 := by
        have positive : 0 < 2 ^ (k + 1) * u := Nat.mul_pos (Nat.two_pow_pos _) u_pos
        rw [input, show 2 ^ (k + 1) * (2 * u) = 2 * (2 ^ (k + 1) * u) by ac_rfl]
        omega
      have other_end : 3 ^ (k + 1) * (2 * u) - 1 = 2 * (3 * z - 1) + 1 := by
        have positive : 0 < 3 * z := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) u_pos)
        rw [pow_succ', show 3 * 3 ^ k * (2 * u) = 2 * (3 * z) by dsimp [z]; ac_rfl]
        omega
      have at_q : label (2 * (3 * z - 1) + 1) = label (2 * n + 1) := by
        have e := iterate_label step (k + 1) (2 * n + 1)
        rw [other_input, all_odd_stretch (by omega : 0 < 2 * u), other_end] at e
        exact e.trans (congrArg label other_input).symm
      have z_eq : z = 4 * (z / 4) + 1 := by omega
      have common : (shortcut^[2]) (3 * z - 1) = (shortcut^[3]) (2 * (3 * z - 1) + 1) := by
        rw [z_eq]
        exact run_two_tripled (z / 4)
      have same := (iterate_label step 3 (2 * (3 * z - 1) + 1)).symm.trans
        ((congrArg label common.symm).trans (iterate_label step 2 (3 * z - 1)))
      exact Or.inr (at_n.symm.trans (same.symm.trans at_q))

/-- The odd-run comparison in Paper 228, §2, gives a smaller false start
or a failed tripling whose triple is `n` or `2*n+1`. -/
theorem smaller_false_or_failed_tripling_below_twice (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (hn : 1 < n) (bad : label n = false) :
    (∃ m, 0 < m ∧ m < n ∧ label m = false) ∨
      (∃ q, 0 < q ∧ q % 2 = 1 ∧ (3 * q = n ∨ 3 * q = 2 * n + 1) ∧ FailedTripling label q) := by
  have charged {q : Nat} (pos : 0 < q) (odd : q % 2 = 1) (small : q < n)
      (which : 3 * q = n ∨ 3 * q = 2 * n + 1) (same : label (3 * q) = label n) :
      (∃ m, 0 < m ∧ m < n ∧ label m = false) ∨
        (∃ a, 0 < a ∧ a % 2 = 1 ∧ (3 * a = n ∨ 3 * a = 2 * n + 1) ∧ FailedTripling label a) := by
    cases color : label q with
    | false => exact Or.inl ⟨q, pos, small, color⟩
    | true => exact Or.inr ⟨q, pos, odd, which, color, same.trans bad⟩
  by_cases even : n % 2 = 0
  · have eq : 2 * (n / 2) = n := by omega
    have bad_even : label (2 * (n / 2)) = false := (congrArg label eq).trans bad
    exact Or.inl ⟨n / 2, by omega, by omega, (halve _).symm.trans bad_even⟩
  by_cases triple : n % 3 = 0
  · apply charged (q := n / 3) (by omega) (by omega) (by omega) (Or.inl (by omega))
    exact congrArg label (by omega)
  by_cases inverse : n % 3 = 2
  · have n_eq : 3 * (n / 3) + 2 = n := by omega
    have inverse_bad := (congrArg label n_eq).trans bad
    exact Or.inl ⟨2 * (n / 3) + 1, by omega, by omega, (odd_step _).trans inverse_bad⟩
  rcases odd_run_label_split label halve odd_step (by omega : n % 2 = 1) with same | same
  · have positive : 0 < (n - 1) / 2 := by omega
    exact Or.inl ⟨(n - 1) / 2, positive, by omega, same.symm.trans bad⟩
  · let q := (2 * n + 1) / 3
    have q_triple : 3 * q = 2 * n + 1 := by dsimp [q]; omega
    apply charged (q := q) (by omega) (by omega) (by omega) (Or.inr q_triple)
    rw [q_triple]
    exact same.symm

/-- Tripling comparisons whose triple is at most `2*N+1` suffice to
decide every invariant label up to `N` from the label at one. -/
theorem all_true_through_without_small_failed_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) (N : Nat)
    (no_fail : ∀ q, 0 < q → q % 2 = 1 → 3 * q ≤ 2 * N + 1 → ¬ FailedTripling label q) :
    ∀ n, 0 < n → n ≤ N → label n = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro positive cap
    by_cases one : n = 1
    · simpa only [one] using base
    cases color : label n with
    | true => rfl
    | false =>
      rcases smaller_false_or_failed_tripling_below_twice label halve odd_step (by omega) color with
        ⟨m, pm, small, bad⟩ | ⟨q, pq, odd, bound, fails⟩
      · rw [ih m small pm (by omega)] at bad
        contradiction
      · exact (no_fail q pq odd (by omega) fails).elim

theorem false_has_failed_tripling_below_twice (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n : Nat} (positive : 0 < n) (bad : label n = false) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 3 * q ≤ 2 * n + 1 ∧ FailedTripling label q := by
  by_contra none
  have good := all_true_through_without_small_failed_tripling label halve odd_step base n
    (fun q pos odd bound fails => none ⟨q, pos, odd, bound, fails⟩) n positive (Nat.le_refl _)
  rw [good] at bad
  contradiction

theorem least_false_has_failed_tripling_below_twice (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (hn : 1 < n) (bad : label n = false)
    (least : ∀ m, 0 < m → m < n → label m = true) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ (3 * q = n ∨ 3 * q = 2 * n + 1) ∧ FailedTripling label q := by
  rcases smaller_false_or_failed_tripling_below_twice label halve odd_step hn bad with
    ⟨m, pm, small, badSmall⟩ | ⟨q, pq, odd, bound, fails⟩
  · rw [least m pm small] at badSmall
    contradiction
  · exact ⟨q, pq, odd, bound, fails⟩

/-! The following minimum is over odd multiples of three. Its value is `3*q`. -/
def LeastFalseTriple (label : Nat → Bool) (q : Nat) : Prop :=
  0 < q ∧ q % 2 = 1 ∧ label (3 * q) = false ∧
    ∀ p, 0 < p → p % 2 = 1 → p < q → label (3 * p) = true

theorem label_true_below_half_least_false_triple (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {q m : Nat} (least : LeastFalseTriple label q) (positive : 0 < m) (small : 2 * m + 1 < 3 * q) :
    label m = true := by
  apply all_true_through_without_small_failed_tripling label halve odd_step base m _ m positive (Nat.le_refl _)
  intro p pp odd bound fails
  have bad := fails.2
  rw [least.2.2.2 p pp odd (by omega)] at bad
  contradiction

theorem least_false_triple_iff_least_failed_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true) (q : Nat) :
    LeastFalseTriple label q ↔
      0 < q ∧ q % 2 = 1 ∧ FailedTripling label q ∧
        ∀ p, 0 < p → p % 2 = 1 → p < q → ¬ FailedTripling label p := by
  constructor
  · intro least
    obtain ⟨pos, odd, bad, earliest⟩ := least
    have good : label q = true := by
      by_cases one : q = 1
      · simpa only [one] using base
      · exact label_true_below_half_least_false_triple label halve odd_step base
          ⟨pos, odd, bad, earliest⟩ pos (by omega)
    refine ⟨pos, odd, ⟨good, bad⟩, fun p pp po earlier fails => ?_⟩
    have at_triple := fails.2
    rw [earliest p pp po earlier] at at_triple
    contradiction
  · rintro ⟨pos, odd, fails, earliest⟩
    refine ⟨pos, odd, fails.2, fun p pp po small => ?_⟩
    have good : label p = true := by
      apply all_true_through_without_small_failed_tripling label halve odd_step base p _ p pp (Nat.le_refl _)
      intro r pr ro bound
      exact earliest r pr ro (by omega)
    cases triple : label (3 * p) with
    | true => rfl
    | false => exact (earliest p pp po small ⟨good, triple⟩).elim

end CollatzResearch

#print axioms CollatzResearch.odd_run_label_split
#print axioms CollatzResearch.odd_run_drop_by_crest
#print axioms CollatzResearch.initial_odd_run_then_two_halves_rules_out_failure
#print axioms CollatzResearch.initial_odd_run_then_interleaved_halves
#print axioms CollatzResearch.smaller_false_or_failed_tripling_below_twice
#print axioms CollatzResearch.least_false_has_failed_tripling_below_twice
#print axioms CollatzResearch.label_true_below_half_least_false_triple
#print axioms CollatzResearch.least_false_triple_iff_least_failed_tripling
