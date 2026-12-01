import AlternatingRisePartners
import Mathlib.Tactic.Ring

namespace CollatzResearch

/-- The alternating step fixes the exact binary valuation of the
entry and the common odd cofactor at the shifted output. -/
theorem alternating_rise_step_exact_exponents {x periods y : Nat}
    (step : AlternatingRiseStep x periods y) :
    ∃ u, u % 2 = 1 ∧ x + 17 = 2 ^ (11 * periods + 2) * u ∧
      2 * (y + 17) + 3 = 3 ^ (7 * periods + 2) * u := by
  obtain ⟨v, _, _, entry, residue, exit, _⟩ := step
  let w := (2187 : Nat) ^ periods * v - 17
  have residue : w % 16 = 11 := residue
  have next : y = elevenRise w := exit
  have middle : w + 17 = 2187 ^ periods * v := by
    dsimp only [w] at residue ⊢
    omega
  have four_dvd : 4 ∣ w + 17 := by omega
  rw [middle] at four_dvd
  have coprime : Nat.Coprime 4 (2187 ^ periods) :=
    (((show Nat.Coprime 2 3 by decide).pow_left 2).pow_right 7).pow_right periods
  obtain ⟨u, v_form⟩ := coprime.dvd_of_dvd_mul_left four_dvd
  have binary : (2 : Nat) ^ (11 * periods + 2) = 2048 ^ periods * 4 := by
    rw [pow_add, pow_mul]
    rfl
  have ternary : (3 : Nat) ^ (7 * periods + 2) = 9 * 2187 ^ periods := by
    rw [pow_add, pow_mul, Nat.mul_comm]
    rfl
  have scaled : 8 * (y + 17) + 12 = 9 * (w + 17) := by
    rw [next, elevenRise]
    omega
  have after : 2 * (y + 17) + 3 = 3 ^ (7 * periods + 2) * u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4 * (2 * (y + 17) + 3) = 8 * (y + 17) + 12 := by omega
      _ = 9 * (w + 17) := scaled
      _ = 4 * (3 ^ (7 * periods + 2) * u) := by rw [middle, v_form, ternary]; ac_rfl
  have odd_term : ((3 : Nat) ^ (7 * periods + 2)) % 2 = 1 :=
    Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
  have product_odd : (3 ^ (7 * periods + 2) * u) % 2 = 1 := by rw [← after]; omega
  rw [Nat.mul_mod, odd_term, Nat.one_mul, Nat.mod_mod] at product_odd
  refine ⟨u, product_odd, ?_, after⟩
  rw [entry, v_form, binary, Nat.mul_assoc]

theorem alternating_rise_shifted_target_mod_nine {x periods y : Nat}
    (step : AlternatingRiseStep x periods y) : (y + 17) % 9 = 3 := by
  obtain ⟨u, _, _, finish⟩ := alternating_rise_step_exact_exponents step
  have multiple : 9 ∣ 2 * (y + 17) + 3 := by
    rw [finish]
    exact Nat.dvd_mul_right_of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 7 * periods + 2)) _
  omega

/-- Once an entry itself comes from an alternating block, the output
recovers the period count through an exact ternary valuation. -/
theorem alternating_rise_interior_target_ternary_exponent {x periods y : Nat}
    (step : AlternatingRiseStep x periods y) (interior : (x + 17) % 9 = 3) :
    3 ^ (7 * periods + 3) ∣ 2 * (y + 17) + 3 ∧
      ¬3 ^ (7 * periods + 4) ∣ 2 * (y + 17) + 3 := by
  obtain ⟨u, _, source, finish⟩ := alternating_rise_step_exact_exponents step
  have three_dvd : 3 ∣ x + 17 := by omega
  have nine_not : ¬9 ∣ x + 17 := by omega
  rw [source] at three_dvd nine_not
  have lower : 3 ∣ u := ((show Nat.Coprime 3 2 by decide).pow_right _).dvd_of_dvd_mul_left three_dvd
  have upper : ¬9 ∣ u := fun more => nine_not (Nat.dvd_mul_left_of_dvd more _)
  rw [finish, show 7 * periods + 3 = (7 * periods + 2) + 1 by omega,
    show 7 * periods + 4 = (7 * periods + 2) + 2 by omega,
    pow_add (3 : Nat) (7 * periods + 2) 1, pow_add (3 : Nat) (7 * periods + 2) 2,
    Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < (3 : Nat))),
    Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < (3 : Nat)))]
  exact ⟨lower, upper⟩

theorem alternating_rise_interior_predecessor_unique {x x' periods periods' y : Nat}
    (first : AlternatingRiseStep x periods y) (second : AlternatingRiseStep x' periods' y)
    (interior : (x + 17) % 9 = 3) (interior' : (x' + 17) % 9 = 3) :
    x = x' ∧ periods = periods' := by
  obtain ⟨lower, upper⟩ := alternating_rise_interior_target_ternary_exponent first interior
  obtain ⟨lower', upper'⟩ := alternating_rise_interior_target_ternary_exponent second interior'
  have equal : periods = periods' := by
    rcases lt_trichotomy periods periods' with early | exact_match | late
    · exact (upper ((pow_dvd_pow 3 (by omega : 7 * periods + 4 ≤ 7 * periods' + 3)).trans lower')).elim
    · exact exact_match
    · exact (upper' ((pow_dvd_pow 3 (by omega : 7 * periods' + 4 ≤ 7 * periods + 3)).trans lower)).elim
  subst periods'
  obtain ⟨u, _, source, finish⟩ := alternating_rise_step_exact_exponents first
  obtain ⟨u', _, source', finish'⟩ := alternating_rise_step_exact_exponents second
  have cofactor := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < (3 : Nat))) (finish.symm.trans finish')
  rw [cofactor] at source
  exact ⟨by omega, rfl⟩

theorem alternating_rise_step_increases {x periods y : Nat} (step : AlternatingRiseStep x periods y) : x < y := by
  obtain ⟨v, positive, v_pos, entry, residue, exit, _⟩ := step
  let w := (2187 : Nat) ^ periods * v - 17
  have powers : (2048 : Nat) ^ periods < 2187 ^ periods :=
    Nat.pow_lt_pow_left (by decide) positive.ne'
  have products := Nat.mul_lt_mul_of_pos_right powers v_pos
  have earlier : x < w := by dsimp only [w]; omega
  have residue : w % 16 = 11 := residue
  have next : y = elevenRise w := exit
  have later : w < y := by rw [next, elevenRise]; omega
  exact earlier.trans later

theorem alternating_rise_path_increases {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) (nonempty : schedule ≠ []) : x < y := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @cons x middle y periods rest step path ih =>
    have strict := alternating_rise_step_increases step
    by_cases empty : rest = []
    · subst rest
      cases path
      exact strict
    · exact strict.trans (ih empty)

private theorem alternating_rise_step_affine {x periods y : Nat} (step : AlternatingRiseStep x periods y) :
    2 ^ (11 * periods + 3) * (y + 17) + 3 * 2 ^ (11 * periods + 2) =
      3 ^ (7 * periods + 2) * (x + 17) := by
  obtain ⟨u, _, source, finish⟩ := alternating_rise_step_exact_exponents step
  calc
    _ = 2 ^ (11 * periods + 2) * (2 * (y + 17) + 3) := by
      simp only [pow_succ (2 : Nat) (11 * periods + 2), Nat.mul_assoc, Nat.mul_add]
      ac_rfl
    _ = _ := by rw [source, finish]; ac_rfl

/-- The same list of period counts has the same affine offset for
every entry at which the full list of alternating steps is valid. -/
theorem alternating_rise_schedule_affine (schedule : List Nat) :
    ∃ offset, ∀ {x y : Nat}, AlternatingRisePath x schedule y →
      2 ^ (11 * schedule.sum + 3 * schedule.length) * (y + 17) + offset =
        3 ^ (7 * schedule.sum + 2 * schedule.length) * (x + 17) := by
  induction schedule with
  | nil =>
    refine ⟨0, ?_⟩
    intro x y path
    cases path
    simp
  | cons periods rest ih =>
    obtain ⟨offset, affine_rest⟩ := ih
    let d := (2 : Nat) ^ (11 * periods + 3)
    let c := 3 * (2 : Nat) ^ (11 * periods + 2)
    let a := (3 : Nat) ^ (7 * rest.sum + 2 * rest.length)
    refine ⟨d * offset + a * c, ?_⟩
    intro x y path
    obtain ⟨middle, step, tail⟩ : ∃ middle, AlternatingRiseStep x periods middle ∧ AlternatingRisePath middle rest y := by
      cases path with
      | cons step tail => exact ⟨_, step, tail⟩
    have first := alternating_rise_step_affine step
    have remaining : 2 ^ (11 * rest.sum + 3 * rest.length) * (y + 17) + offset = a * (middle + 17) :=
      affine_rest tail
    have binary_exp : 11 * (periods :: rest).sum + 3 * (periods :: rest).length =
        (11 * periods + 3) + (11 * rest.sum + 3 * rest.length) := by simp [Nat.mul_add]; omega
    have ternary_exp : 7 * (periods :: rest).sum + 2 * (periods :: rest).length =
        (7 * rest.sum + 2 * rest.length) + (7 * periods + 2) := by simp [Nat.mul_add]; omega
    rw [binary_exp, ternary_exp,
      pow_add (2 : Nat) (11 * periods + 3) (11 * rest.sum + 3 * rest.length),
      pow_add (3 : Nat) (7 * rest.sum + 2 * rest.length) (7 * periods + 2)]
    change d * 2 ^ (11 * rest.sum + 3 * rest.length) * (y + 17) + (d * offset + a * c) =
      a * 3 ^ (7 * periods + 2) * (x + 17)
    calc
      _ = d * (2 ^ (11 * rest.sum + 3 * rest.length) * (y + 17) + offset) + a * c := by
        ring
      _ = a * (d * (middle + 17) + c) := by rw [remaining]; ring
      _ = _ := by rw [show d * (middle + 17) + c = 3 ^ (7 * periods + 2) * (x + 17) from first, Nat.mul_assoc]

theorem alternating_rise_schedule_scales_gap {schedule : List Nat} {x₁ x₂ y₁ y₂ : Nat}
    (first : AlternatingRisePath x₁ schedule y₁) (second : AlternatingRisePath x₂ schedule y₂) :
    2 ^ (11 * schedule.sum + 3 * schedule.length) * (y₂ - y₁) =
      3 ^ (7 * schedule.sum + 2 * schedule.length) * (x₂ - x₁) := by
  obtain ⟨offset, affine⟩ := alternating_rise_schedule_affine schedule
  let d := (2 : Nat) ^ (11 * schedule.sum + 3 * schedule.length)
  let a := (3 : Nat) ^ (7 * schedule.sum + 2 * schedule.length)
  change d * (y₂ - y₁) = a * (x₂ - x₁)
  calc
    _ = (d * (y₂ + 17) + offset) - (d * (y₁ + 17) + offset) := by
      rw [Nat.add_sub_add_right, ← Nat.mul_sub, Nat.add_sub_add_right]
    _ = _ := by rw [affine second, affine first, ← Nat.mul_sub, Nat.add_sub_add_right]

/-- Repeated copies of the same period list force a growing power of
two to divide the first gap between their endpoints. -/
theorem alternating_schedule_repetition_dvd_gap {schedule : List Nat} {f : Nat → Nat} {rounds : Nat}
    (trace : ∀ i ≤ rounds, AlternatingRisePath (f i) schedule (f (i + 1))) :
    (2 : Nat) ^ ((11 * schedule.sum + 3 * schedule.length) * rounds) ∣ f 1 - f 0 := by
  let d := (2 : Nat) ^ (11 * schedule.sum + 3 * schedule.length)
  let a := (3 : Nat) ^ (7 * schedule.sum + 2 * schedule.length)
  let gap (i : Nat) := f (i + 1) - f i
  have coprime : Nat.Coprime d a := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have step (i : Nat) (within : i + 1 ≤ rounds) : d * gap (i + 1) = a * gap i :=
    alternating_rise_schedule_scales_gap (trace i (by omega)) (trace (i + 1) within)
  have scaled (i : Nat) (within : i ≤ rounds) : d ^ i * gap i = a ^ i * gap 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = d ^ i * (d * gap (i + 1)) := by rw [pow_succ, Nat.mul_assoc]
        _ = a * (d ^ i * gap i) := by rw [step i within]; ac_rfl
        _ = _ := by rw [ih (by omega), pow_succ', Nat.mul_assoc]
  rw [pow_mul]
  change d ^ rounds ∣ gap 0
  apply ((coprime.pow_left rounds).pow_right rounds).dvd_of_dvd_mul_left
  rw [← scaled rounds le_rfl]
  exact dvd_mul_right _ _

theorem alternating_rise_no_infinite_repeated_schedule {schedule : List Nat} (nonempty : schedule ≠ [])
    (f : Nat → Nat) : ¬ ∀ i, AlternatingRisePath (f i) schedule (f (i + 1)) := by
  intro trace
  let gap := f 1 - f 0
  have positive : 0 < gap := Nat.sub_pos_of_lt (alternating_rise_path_increases (trace 0) nonempty)
  have length_pos : 0 < schedule.length := by
    cases schedule with
    | nil => exact (nonempty rfl).elim
    | cons => simp
  have divides := alternating_schedule_repetition_dvd_gap (rounds := gap) (fun i _ => trace i)
  have lower : gap ≤ (11 * schedule.sum + 3 * schedule.length) * gap :=
    Nat.le_mul_of_pos_left _ (by omega)
  have impossible : gap < (2 : Nat) ^ ((11 * schedule.sum + 3 * schedule.length) * gap) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) lower)
  exact absurd (Nat.le_of_dvd positive divides) (not_le_of_gt impossible)

#print axioms alternating_rise_step_exact_exponents
#print axioms alternating_rise_interior_predecessor_unique
#print axioms alternating_rise_schedule_affine
#print axioms alternating_schedule_repetition_dvd_gap
#print axioms alternating_rise_no_infinite_repeated_schedule

end CollatzResearch
