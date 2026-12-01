import AlternatingRiseRealization

namespace CollatzResearch

theorem alternating_period_window_append (periods : Nat → Nat) (start left right : Nat) :
    alternatingPeriodWindow periods start (left + right) =
      alternatingPeriodWindow periods start left ++ alternatingPeriodWindow periods (start + left) right := by
  induction left generalizing start with
  | zero => simp only [Nat.zero_add, Nat.add_zero, alternatingPeriodWindow, List.nil_append]
  | succ left ih =>
    simp only [show left + 1 + right = left + right + 1 by omega, alternatingPeriodWindow,
      List.cons_append, ih, show start + (left + 1) = start + 1 + left by omega]

private theorem alternating_rise_initial_window_prefix {periods : Nat → Nat} {x y i j : Nat}
    (path : AlternatingRisePath x (alternatingPeriodWindow periods 0 j) y) (earlier : i ≤ j) :
    ∃ z, AlternatingRisePath x (alternatingPeriodWindow periods 0 i) z := by
  rw [show j = i + (j - i) by omega, alternating_period_window_append] at path
  obtain ⟨z, first_part, _⟩ := alternating_rise_path_split path
  exact ⟨z, first_part⟩

theorem alternating_rise_path_unique_target {x y z : Nat} {schedule : List Nat}
    (left : AlternatingRisePath x schedule y) (right : AlternatingRisePath x schedule z) : y = z := by
  obtain ⟨_, affine⟩ := alternating_rise_schedule_affine schedule
  have equal := Nat.add_right_cancel ((affine left).trans (affine right).symm)
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) equal)

private theorem alternating_rise_singleton_path_step {x y p : Nat}
    (path : AlternatingRisePath x [p] y) : AlternatingRiseStep x p y := by
  cases path with
  | cons step tail => cases tail; exact step

theorem alternating_rise_trace_of_all_prefixes {periods : Nat → Nat} {x : Nat}
    (all : ∀ n, ∃ y, AlternatingRisePath x (alternatingPeriodWindow periods 0 n) y) :
    ∃ f : Nat → Nat, f 0 = x ∧ ∀ n, AlternatingRiseStep (f n) (periods n) (f (n + 1)) := by
  classical
  choose f path using all
  refine ⟨f, alternating_rise_path_unique_target (path 0) (.nil x), ?_⟩
  intro n
  have extended := path (n + 1)
  rw [alternating_period_window_append periods 0 n 1] at extended
  simp only [Nat.zero_add, alternatingPeriodWindow] at extended
  obtain ⟨mid, first_part, single⟩ := alternating_rise_path_split extended
  have same := alternating_rise_path_unique_target first_part (path n)
  exact same ▸ alternating_rise_singleton_path_step single

private theorem bounded_prefixes_share_start (valid : Nat → Nat → Prop)
    (shorter : ∀ {i j x}, i ≤ j → valid j x → valid i x) (bound : Nat)
    (all : ∀ width, ∃ x, x ≤ bound ∧ valid width x) :
    ∃ x, x ≤ bound ∧ ∀ width, valid width x := by
  classical
  induction bound with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro width
    obtain ⟨x, size, works⟩ := all width
    have zero : x = 0 := by omega
    simpa only [zero] using works
  | succ bound ih =>
    by_cases works : ∀ width, valid width (bound + 1)
    · exact ⟨bound + 1, le_rfl, works⟩
    · obtain ⟨fails, missing⟩ := Classical.not_forall.mp works
      have smaller (width : Nat) : ∃ x, x ≤ bound ∧ valid width x := by
        obtain ⟨x, size, present⟩ := all (max width fails)
        have x_ne : x ≠ bound + 1 := by
          intro equal
          subst x
          exact missing (shorter (Nat.le_max_right width fails) present)
        exact ⟨x, by omega, shorter (Nat.le_max_left width fails) present⟩
      obtain ⟨x, size, all_widths⟩ := ih smaller
      exact ⟨x, (Nat.le_succ_of_le size), all_widths⟩

/-- Allowing a different start in a fixed finite range for each prefix
does not weaken the existence of an infinite alternating trace. -/
theorem alternating_rise_bounded_prefixes_iff_trace {periods : Nat → Nat} {bound : Nat} :
    (∀ n, ∃ x y, x ≤ bound ∧ AlternatingRisePath x (alternatingPeriodWindow periods 0 n) y) ↔
      ∃ f : Nat → Nat, f 0 ≤ bound ∧ ∀ n, AlternatingRiseStep (f n) (periods n) (f (n + 1)) := by
  constructor
  · intro all
    let valid (n x : Nat) := ∃ y, AlternatingRisePath x (alternatingPeriodWindow periods 0 n) y
    have shorter {i j x : Nat} (early : i ≤ j) (works : valid j x) : valid i x := by
      obtain ⟨y, path⟩ := works
      exact alternating_rise_initial_window_prefix path early
    have each (n : Nat) : ∃ x, x ≤ bound ∧ valid n x := by
      obtain ⟨x, y, size, path⟩ := all n
      exact ⟨x, size, y, path⟩
    obtain ⟨x, size, prefixes⟩ := bounded_prefixes_share_start valid shorter bound each
    obtain ⟨f, start, trace⟩ := alternating_rise_trace_of_all_prefixes prefixes
    exact ⟨f, start.symm ▸ size, trace⟩
  · rintro ⟨f, start, trace⟩ n
    exact ⟨f 0, f (0 + n), start, alternating_period_window_path trace 0 n⟩

#print axioms alternating_rise_bounded_prefixes_iff_trace

theorem alternating_rise_step_deterministic {x y z p q : Nat}
    (left : AlternatingRiseStep x p y) (right : AlternatingRiseStep x q z) : p = q ∧ y = z := by
  obtain ⟨u, odd_u, source_u, finish_u⟩ := alternating_rise_step_exact_exponents left
  obtain ⟨v, odd_v, source_v, finish_v⟩ := alternating_rise_step_exact_exponents right
  have exact_period {p u : Nat} (odd : u % 2 = 1) (source : x + 17 = 2 ^ (11 * p + 2) * u) :
      ¬(2 : Nat) ^ (11 * p + 3) ∣ x + 17 := by
    rw [source, pow_succ (2 : Nat) (11 * p + 2), Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
    omega
  have order {p q u v : Nat} (odd : u % 2 = 1) (source : x + 17 = 2 ^ (11 * p + 2) * u)
      (other : x + 17 = 2 ^ (11 * q + 2) * v) : q ≤ p := by
    by_contra! late
    exact exact_period odd source ((pow_dvd_pow 2 (by omega : 11 * p + 3 ≤ 11 * q + 2)).trans ⟨v, other⟩)
  have same : p = q := Nat.le_antisymm (order odd_v source_v source_u) (order odd_u source_u source_v)
  subst q
  have cofactor := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (source_u.symm.trans source_v)
  rw [cofactor] at finish_u
  exact ⟨rfl, by omega⟩

theorem alternating_rise_path_unique_target_of_length {x y z : Nat} {s t : List Nat}
    (left : AlternatingRisePath x s y) (right : AlternatingRisePath x t z) (length : s.length = t.length) : y = z := by
  induction left generalizing t z with
  | nil =>
    cases right with
    | nil => rfl
    | cons => simp at length
  | cons first _ ih =>
    cases right with
    | nil => simp at length
    | cons second tail =>
      obtain ⟨same_period, same_middle⟩ := alternating_rise_step_deterministic first second
      cases same_period
      cases same_middle
      exact ih tail (by simpa only [List.length_cons, Nat.add_left_inj] using length)

/-- The minima over all period lists of increasing length must be
unbounded exactly when there is no infinite alternating trace. -/
theorem alternating_rise_unrestricted_bounded_prefixes_iff_trace {bound : Nat} :
    (∀ n, ∃ x y schedule, x ≤ bound ∧ schedule.length = n ∧ AlternatingRisePath x schedule y) ↔
      ∃ (f periods : Nat → Nat), f 0 ≤ bound ∧ ∀ n, AlternatingRiseStep (f n) (periods n) (f (n + 1)) := by
  classical
  constructor
  · intro all
    let valid (n x : Nat) := ∃ y s, s.length = n ∧ AlternatingRisePath x s y
    have shorter {i j x : Nat} (earlier : i ≤ j) (works : valid j x) : valid i x := by
      obtain ⟨y, s, size, path⟩ := works
      rw [← List.take_append_drop i s] at path
      obtain ⟨mid, first_part, _⟩ := alternating_rise_path_split path
      exact ⟨mid, s.take i, by rw [List.length_take, size, Nat.min_eq_left earlier], first_part⟩
    have each (n : Nat) : ∃ x, x ≤ bound ∧ valid n x := by
      obtain ⟨x, y, s, size, length, path⟩ := all n
      exact ⟨x, size, y, s, length, path⟩
    obtain ⟨x, size, widths⟩ := bounded_prefixes_share_start valid shorter bound each
    change ∀ n, ∃ y s, s.length = n ∧ AlternatingRisePath x s y at widths
    choose f schedule length path using widths
    have start : f 0 = x := alternating_rise_path_unique_target_of_length (path 0) (.nil x) (length 0)
    have next (n : Nat) : ∃ p, AlternatingRiseStep (f n) p (f (n + 1)) := by
      have full := path (n + 1)
      rw [← List.take_append_drop n (schedule (n + 1))] at full
      obtain ⟨mid, first_part, last⟩ := alternating_rise_path_split full
      have main_length : ((schedule (n + 1)).take n).length = (schedule n).length := by
        rw [List.length_take, length, length, Nat.min_eq_left (Nat.le_succ n)]
      have finish_length : ((schedule (n + 1)).drop n).length = 1 := by rw [List.length_drop, length]; omega
      obtain ⟨p, singleton⟩ := List.length_eq_one_iff.mp finish_length
      rw [singleton] at last
      have mid_eq := alternating_rise_path_unique_target_of_length first_part (path n) main_length
      exact ⟨p, mid_eq ▸ alternating_rise_singleton_path_step last⟩
    choose periods step using next
    exact ⟨f, periods, start.symm ▸ size, step⟩
  · rintro ⟨f, periods, size, trace⟩ n
    exact ⟨f 0, f (0 + n), alternatingPeriodWindow periods 0 n, size,
      alternating_period_window_length _ _ _, alternating_period_window_path trace 0 n⟩

#print axioms alternating_rise_unrestricted_bounded_prefixes_iff_trace

end CollatzResearch
