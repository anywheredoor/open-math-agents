import AlternatingRiseArithmetic
import Mathlib.Tactic.IntervalCases

namespace CollatzResearch

theorem alternating_rise_same_schedule_entry_dvd_gap {schedule : List Nat} {x₁ x₂ y₁ y₂ : Nat}
    (first : AlternatingRisePath x₁ schedule y₁) (second : AlternatingRisePath x₂ schedule y₂) :
    2 ^ (11 * schedule.sum + 3 * schedule.length) ∣ x₂ - x₁ := by
  have coprime := ((show Nat.Coprime 2 3 by decide).pow_left (11 * schedule.sum + 3 * schedule.length)).pow_right
    (7 * schedule.sum + 2 * schedule.length)
  apply coprime.dvd_of_dvd_mul_left
  rw [← alternating_rise_schedule_scales_gap first second]
  exact dvd_mul_right _ _

theorem alternating_rise_same_schedule_exit_dvd_gap {schedule : List Nat} {x₁ x₂ y₁ y₂ : Nat}
    (first : AlternatingRisePath x₁ schedule y₁) (second : AlternatingRisePath x₂ schedule y₂) :
    3 ^ (7 * schedule.sum + 2 * schedule.length) ∣ y₂ - y₁ := by
  have coprime := ((show Nat.Coprime 3 2 by decide).pow_left (7 * schedule.sum + 2 * schedule.length)).pow_right
    (11 * schedule.sum + 3 * schedule.length)
  apply coprime.dvd_of_dvd_mul_left
  rw [alternating_rise_schedule_scales_gap first second]
  exact dvd_mul_right _ _

/-- Equal future schedules give a binary congruence and equal past
schedules give a ternary congruence at the two central values. -/
theorem alternating_rise_two_sided_dvd_gap {past future : List Nat} {a b x y c d : Nat}
    (past₁ : AlternatingRisePath a past x) (past₂ : AlternatingRisePath b past y)
    (future₁ : AlternatingRisePath x future c) (future₂ : AlternatingRisePath y future d) :
    2 ^ (11 * future.sum + 3 * future.length) * 3 ^ (7 * past.sum + 2 * past.length) ∣ y - x := by
  have coprime := ((show Nat.Coprime 2 3 by decide).pow_left (11 * future.sum + 3 * future.length)).pow_right
    (7 * past.sum + 2 * past.length)
  exact coprime.mul_dvd_of_dvd_of_dvd (alternating_rise_same_schedule_entry_dvd_gap future₁ future₂)
    (alternating_rise_same_schedule_exit_dvd_gap past₁ past₂)

private theorem alternating_rise_path_length_le_sum {schedule : List Nat} {x y : Nat}
    (path : AlternatingRisePath x schedule y) : schedule.length ≤ schedule.sum := by
  induction path with
  | nil => simp
  | cons step _ ih =>
    obtain ⟨_, positive, _⟩ := step
    simp only [List.length_cons, List.sum_cons]
    omega

theorem alternating_rise_two_sided_min_gap {past future : List Nat} {a b x y c d : Nat}
    (past₁ : AlternatingRisePath a past x) (past₂ : AlternatingRisePath b past y)
    (future₁ : AlternatingRisePath x future c) (future₂ : AlternatingRisePath y future d) (distinct : x < y) :
    2 ^ (14 * (past.length + future.length)) ≤ y - x := by
  have first := alternating_rise_path_length_le_sum past₁
  have second := alternating_rise_path_length_le_sum future₁
  have later_bound : (2 : Nat) ^ (14 * future.length) ≤ 2 ^ (11 * future.sum + 3 * future.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have earlier_bound : (2 : Nat) ^ (14 * past.length) ≤ 3 ^ (7 * past.sum + 2 * past.length) := by
    calc
      _ ≤ 2 ^ (11 * past.sum + 3 * past.length) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have bound := Nat.mul_le_mul later_bound earlier_bound
  rw [← pow_add, show 14 * future.length + 14 * past.length = 14 * (past.length + future.length) by omega] at bound
  exact bound.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt distinct)
    (alternating_rise_two_sided_dvd_gap past₁ past₂ future₁ future₂))

def alternatingPeriodWindow (periods : Nat → Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | width + 1 => periods start :: alternatingPeriodWindow periods (start + 1) width

theorem alternating_period_window_length (periods : Nat → Nat) (start width : Nat) :
    (alternatingPeriodWindow periods start width).length = width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih => simp only [alternatingPeriodWindow, List.length_cons, ih]

theorem alternating_period_window_path {f periods : Nat → Nat}
    (trace : ∀ i, AlternatingRiseStep (f i) (periods i) (f (i + 1))) (start width : Nat) :
    AlternatingRisePath (f start) (alternatingPeriodWindow periods start width) (f (start + width)) := by
  induction width generalizing start with
  | zero => exact .nil _
  | succ width ih =>
    rw [alternatingPeriodWindow, show start + (width + 1) = (start + 1) + width by omega]
    exact .cons (trace start) (ih (start + 1))

theorem alternating_equal_centered_windows_min_gap {f periods : Nat → Nat}
    (trace : ∀ i, AlternatingRiseStep (f i) (periods i) (f (i + 1)))
    {i j back ahead : Nat} (different : i < j) (history : back ≤ i)
    (past : alternatingPeriodWindow periods (i - back) back = alternatingPeriodWindow periods (j - back) back)
    (future : alternatingPeriodWindow periods i ahead = alternatingPeriodWindow periods j ahead) :
    2 ^ (14 * (back + ahead)) ≤ f j - f i := by
  have i_past := alternating_period_window_path trace (i - back) back
  have j_past := alternating_period_window_path trace (j - back) back
  rw [Nat.sub_add_cancel history] at i_past
  rw [Nat.sub_add_cancel (by omega : back ≤ j), ← past] at j_past
  have i_future := alternating_period_window_path trace i ahead
  have j_future := alternating_period_window_path trace j ahead
  rw [← future] at j_future
  have increasing : StrictMono f := strictMono_nat_of_lt_succ (fun t => alternating_rise_step_increases (trace t))
  have gap := alternating_rise_two_sided_min_gap i_past j_past i_future j_future (increasing different)
  simpa only [alternating_period_window_length] using gap

private theorem alternating_rise_small_period_less_than_double {x y periods : Nat}
    (step : AlternatingRiseStep x periods y) (bounded : periods ≤ 8) : y + 17 < 2 * (x + 17) := by
  obtain ⟨u, odd, entry, exit⟩ := alternating_rise_step_exact_exponents step
  have gain : (3 : Nat) ^ (7 * periods + 2) < 2 ^ (11 * periods + 4) := by
    interval_cases periods <;> decide
  have weighted := Nat.mul_lt_mul_of_pos_right gain (by omega : 0 < u)
  have bound : (2 : Nat) ^ (11 * periods + 4) * u = 4 * (x + 17) := by
    rw [show 11 * periods + 4 = (11 * periods + 2) + 2 by omega,
      pow_add (2 : Nat) (11 * periods + 2) 2, show (2 : Nat) ^ 2 = 4 by decide, entry]
    ac_rfl
  rw [← exit, bound] at weighted
  omega

theorem alternating_rise_bounded_height {f periods : Nat → Nat}
    (trace : ∀ i, AlternatingRiseStep (f i) (periods i) (f (i + 1))) (bounded : ∀ i, periods i ≤ 8)
    {height : Nat} (initial : f 0 + 17 ≤ 2 ^ height) (i : Nat) : f i + 17 ≤ 2 ^ (i + height) := by
  induction i with
  | zero => simpa only [Nat.zero_add] using initial
  | succ i ih =>
    rw [show i + 1 + height = (i + height) + 1 by omega, pow_succ']
    exact (alternating_rise_small_period_less_than_double (trace i) (bounded i)).le.trans (Nat.mul_le_mul_left 2 ih)

/-- Short initial segments of a bounded-period orbit cannot contain two
equal centered windows whose total width is large relative to height. -/
theorem alternating_equal_centered_windows_force_height {f periods : Nat → Nat}
    (trace : ∀ i, AlternatingRiseStep (f i) (periods i) (f (i + 1))) (bounded : ∀ i, periods i ≤ 8)
    {i j back ahead height : Nat} (initial : f 0 + 17 ≤ 2 ^ height)
    (different : i < j) (history : back ≤ i)
    (past : alternatingPeriodWindow periods (i - back) back = alternatingPeriodWindow periods (j - back) back)
    (future : alternatingPeriodWindow periods i ahead = alternatingPeriodWindow periods j ahead) :
    14 * (back + ahead) < j + height := by
  have gap := alternating_equal_centered_windows_min_gap trace different history past future
  have upper := alternating_rise_bounded_height trace bounded initial j
  by_contra! low
  have force : (2 : Nat) ^ (j + height) ≤ f j - f i :=
    (Nat.pow_le_pow_right (by decide) low).trans gap
  omega

/-- For periods at most eight, short initial segments exhibit at least
fourteen times the window width minus the initial binary height. -/
theorem alternating_rise_initial_windows_injective {f periods : Nat → Nat}
    (trace : ∀ i, AlternatingRiseStep (f i) (periods i) (f (i + 1))) (bounded : ∀ i, periods i ≤ 8)
    {width height : Nat} (initial : f 0 + 17 ≤ 2 ^ height) :
    Function.Injective (fun i : Fin (14 * width - height + 1) => alternatingPeriodWindow periods i width) := by
  intro i j equal
  apply Fin.ext
  have separated (a b : Fin (14 * width - height + 1)) (early : a.val < b.val)
      (same : alternatingPeriodWindow periods a width = alternatingPeriodWindow periods b width) : False := by
    have bound := alternating_equal_centered_windows_force_height trace bounded initial early
      (back := 0) (by omega) (by rfl) same
    have index := b.isLt
    omega
  rcases lt_trichotomy i.val j.val with early | same | late
  · exact (separated i j early equal).elim
  · exact same
  · exact (separated j i late equal.symm).elim

#print axioms alternating_rise_two_sided_dvd_gap
#print axioms alternating_equal_centered_windows_force_height
#print axioms alternating_rise_initial_windows_injective

end CollatzResearch
