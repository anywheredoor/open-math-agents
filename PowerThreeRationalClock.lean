import ScaledShortcut
import SharperTripling
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem scaled_shortcut_even_power (q x : Int) (r : Nat) :
    (scaledShortcut q)^[r] (2 ^ r * x) = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : scaledShortcut q (2 * (2 ^ r * x)) = 2 ^ r * x := by
      simp only [scaledShortcut, if_pos (by omega : (2 * (2 ^ r * x)) % 2 = 0)]
      omega
    rw [pow_succ' (2 : Int), mul_assoc, Function.iterate_succ_apply, step, ih]

private theorem three_pow_odd_int (a : Nat) : ((3 : Int) ^ a) % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem scaled_shortcut_odd_removes_three {a t : Nat} {u : Int} (odd : u % 2 = 1) (z : Int) :
    scaledShortcut (3 ^ (a + 1)) (u + 2 ^ (t + 1) * z) = 3 * ((u + 3 ^ a) / 2 + 2 ^ t * z) := by
  have u_plus : u + 3 ^ a = 2 * ((u + (3 : Int) ^ a) / 2) := by
    have other_odd := three_pow_odd_int a
    omega
  rw [pow_succ' (2 : Int), pow_succ' (3 : Int)]
  have still_odd : (u + (2 * 2 ^ t) * z) % 2 ≠ 0 := by
    rw [mul_assoc]
    omega
  simp only [scaledShortcut, if_neg still_odd]
  have doubled : 3 * (u + (2 * 2 ^ t) * z) + 3 * 3 ^ a =
      2 * (3 * ((u + 3 ^ a) / 2 + 2 ^ t * z)) := calc
    _ = 3 * (u + 3 ^ a) + 6 * (2 ^ t * z) := by ring
    _ = 3 * (2 * ((u + 3 ^ a) / 2)) + 6 * (2 ^ t * z) := congrArg (fun s => 3 * s + 6 * (2 ^ t * z)) u_plus
    _ = _ := by ring
  rw [doubled]
  omega

private theorem int_nonzero_two_pow_odd {n : Int} (nonzero : n ≠ 0) :
    ∃ r : Nat, ∃ u : Int, n = 2 ^ r * u ∧ u % 2 = 1 ∧
      n.natAbs = 2 ^ r * u.natAbs ∧ (0 < n → 0 < u) := by
  have abs_pos : 0 < n.natAbs := Nat.pos_of_ne_zero (fun zero => nonzero (Int.natAbs_eq_zero.mp zero))
  obtain ⟨r, u, factor, odd⟩ := power_two_odd_part n.natAbs abs_pos
  have u_pos : 0 < u := by omega
  have cast : (n.natAbs : Int) = 2 ^ r * (u : Int) := by exact_mod_cast factor
  have u_odd : (u : Int) % 2 = 1 := by exact_mod_cast odd
  by_cases sign : 0 ≤ n
  · refine ⟨r, (u : Int), (Int.ofNat_natAbs_of_nonneg sign).symm.trans cast, u_odd, ?_, by omega⟩
    simpa only [Int.natAbs_natCast] using factor
  · have opposite : n = -(n.natAbs : Int) := by
      have abs := Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0)
      omega
    refine ⟨r, -(u : Int), ?_, by omega, ?_, by omega⟩
    · rw [opposite, cast, Int.mul_neg]
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using factor

/-- A ternary rational reference reaches an integer after a bounded
clock if the numerator is positive or coprime to three. The identity
holds for all signed lifts at the same clock. -/
theorem three_rational_bounded_signed_exhaustion {a B R : Nat} {n : Int}
    (admissible : 0 < a → 0 < n ∨ n % 3 ≠ 0) (lower : -(B : Int) ≤ n) (upper : n ≤ B)
    (denominator : (3 : Nat) ^ a ≤ B) (binary : B ≤ 2 ^ R) :
    ∃ t ≤ a * (R + 1), ∃ b : Int, -(B : Int) ≤ b ∧ b ≤ B ∧ (0 < n → 0 < b) ∧
      ∀ z : Int, (scaledShortcut ((3 : Int) ^ a))^[t] (n + 2 ^ t * z) = 3 ^ a * (b + z) := by
  induction a generalizing n with
  | zero => exact ⟨0, by omega, n, lower, upper, id, fun z => by simp⟩
  | succ a ih =>
    have allowed := admissible (Nat.succ_pos a)
    have nonzero : n ≠ 0 := by
      intro zero
      rw [zero] at allowed
      rcases allowed with positive | unit <;> omega
    obtain ⟨r, u, form, odd, abs_form, pos_factor⟩ := int_nonzero_two_pow_odd nonzero
    have abs_bound : n.natAbs ≤ B := by
      have cast_bound : (n.natAbs : Int) ≤ B := by
        rcases Int.natAbs_eq n with n_pos | n_neg <;> omega
      exact_mod_cast cast_bound
    have u_abs : 0 < u.natAbs := by
      apply Nat.pos_of_ne_zero
      intro zero
      have gone := Int.natAbs_eq_zero.mp zero
      omega
    have u_bounds : -(B : Int) ≤ u ∧ u ≤ B := by
      have small : u.natAbs ≤ B := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)).trans (abs_form ▸ abs_bound)
      have as_int : (u.natAbs : Int) ≤ B := by exact_mod_cast small
      rcases Int.natAbs_eq u with u_pos | u_neg <;> omega
    have scale_small : (2 : Nat) ^ r ≤ 2 ^ R := calc
      _ ≤ 2 ^ r * u.natAbs := Nat.le_mul_of_pos_right _ u_abs
      _ = n.natAbs := abs_form.symm
      _ ≤ B := abs_bound
      _ ≤ _ := binary
    have r_bound : r ≤ R := by
      by_contra! large
      exact not_lt_of_ge scale_small (Nat.pow_lt_pow_right (by decide) large)
    have denominator_small : (3 : Nat) ^ a ≤ B :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ a)).trans denominator
    have denominator_int : (3 : Int) ^ a ≤ B := by exact_mod_cast denominator_small
    have three_pos : 0 < (3 : Int) ^ a := by exact_mod_cast (Nat.pow_pos (by decide) : 0 < (3 : Nat) ^ a)
    let next := (u + (3 : Int) ^ a) / 2
    have next_bounds : -(B : Int) ≤ next ∧ next ≤ B := by dsimp only [next]; omega
    have next_pos : 0 < n → 0 < next := by
      intro positive
      have u_pos := pos_factor positive
      dsimp only [next]
      omega
    have next_allowed (remaining : 0 < a) : 0 < next ∨ next % 3 ≠ 0 := by
      rcases allowed with positive | unit
      · exact Or.inl (next_pos positive)
      · right
        intro divides
        have u_unit : u % 3 ≠ 0 := by
          intro u_zero
          apply unit
          rw [form, Int.mul_emod, u_zero, mul_zero]
          decide
        have q_zero : (3 : Int) ^ a % 3 = 0 := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero remaining.ne'
          rw [pow_succ', Int.mul_emod]
          simp
        have doubled : u + (3 : Int) ^ a = 2 * next := by
          have odd_q := three_pow_odd_int a
          dsimp only [next]
          omega
        have modulo := congrArg (fun z : Int => z % 3) doubled
        rw [Int.add_emod, q_zero, add_zero, Int.emod_emod, Int.mul_emod, divides, mul_zero] at modulo
        exact u_unit modulo
    obtain ⟨t, clock, b, b_lower, b_upper, b_pos, tail⟩ := ih next_allowed next_bounds.1 next_bounds.2 denominator_small
    refine ⟨t + 1 + r, ?_, b, b_lower, b_upper, b_pos ∘ next_pos, ?_⟩
    · calc
        _ = (r + 1) + t := by omega
        _ ≤ (R + 1) + a * (R + 1) := Nat.add_le_add (Nat.add_le_add_right r_bound 1) clock
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · intro z
      have source : n + 2 ^ (t + 1 + r) * z = 2 ^ r * (u + 2 ^ (t + 1) * z) := by
        rw [form, pow_add]
        ring
      rw [source, Function.iterate_add_apply _ (t + 1) r, scaled_shortcut_even_power,
        Function.iterate_succ_apply, scaled_shortcut_odd_removes_three odd, pow_succ' (3 : Int),
        iterate_scaledShortcut_mul (three_pow_odd_int a) (by decide : (3 : Int) % 2 = 1)]
      change 3 * ((scaledShortcut ((3 : Int) ^ a))^[t] (next + 2 ^ t * z)) = _
      rw [tail]
      ring

/-- Positive references give positive integer endpoints. -/
theorem three_rational_bounded_affine_exhaustion {a n B R : Nat}
    (positive : 0 < n) (n_small : n ≤ B) (denominator : (3 : Nat) ^ a ≤ B) (binary : B ≤ 2 ^ R) :
    ∃ t ≤ a * (R + 1), ∃ b, 0 < b ∧ b ≤ B ∧
      ∀ z : Int, (scaledShortcut ((3 : Int) ^ a))^[t] ((n : Int) + 2 ^ t * z) = 3 ^ a * ((b : Int) + z) := by
  have n_pos : 0 < (n : Int) := by exact_mod_cast positive
  have n_upper : (n : Int) ≤ B := by exact_mod_cast n_small
  obtain ⟨t, clock, b, _, upper, positive_end, lift⟩ := three_rational_bounded_signed_exhaustion
    (n := (n : Int)) (fun _ => Or.inl n_pos) (by omega) n_upper denominator binary
  have b_pos := positive_end n_pos
  have cast : (b.toNat : Int) = b := Int.toNat_of_nonneg b_pos.le
  exact ⟨t, clock, b.toNat, by omega, by omega, fun z => by rw [cast]; exact lift z⟩

/-- At sufficient binary precision, the earlier cofactor reaches a
positive integer lift with a clock depending only on its ternary
denominator. -/
theorem earlier_cofactor_has_integer_lift {a n L u w : Nat}
    (positive : 0 < n) (small : n ≤ (3 : Nat) ^ a) (enough : a * (2 * a + 1) ≤ L)
    (factor : (3 : Nat) ^ a * w = 2 ^ L * u + n) :
    ∃ t ≤ a * (2 * a + 1), ∃ b, 0 < b ∧ b ≤ (3 : Nat) ^ a ∧
      (shortcut^[t]) w = 2 ^ (L - t) * u + b := by
  have binary : (3 : Nat) ^ a ≤ 2 ^ (2 * a) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) a
  obtain ⟨t, clock, b, b_pos, b_small, lift⟩ := three_rational_bounded_affine_exhaustion positive small (le_refl _) binary
  have in_time : t ≤ L := clock.trans enough
  have odd := three_pow_odd_int a
  have factor_int : (3 : Int) ^ a * (w : Int) = 2 ^ L * (u : Int) + n := by exact_mod_cast factor
  have powers : (2 : Int) ^ t * 2 ^ (L - t) = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le in_time]
  have source : (3 : Int) ^ a * (w : Int) = n + 2 ^ t * (2 ^ (L - t) * (u : Int)) := by
    rw [factor_int, ← mul_assoc ((2 : Int) ^ t), powers, add_comm]
  have walk := lift (2 ^ (L - t) * (u : Int))
  rw [← source, iterate_scaled_nat odd, add_comm (b : Int)] at walk
  have nonzero : (3 : Int) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have exact_value := mul_left_cancel₀ nonzero walk
  exact ⟨t, clock, b, b_pos, b_small, by exact_mod_cast exact_value⟩

#print axioms three_rational_bounded_signed_exhaustion
#print axioms three_rational_bounded_affine_exhaustion
#print axioms earlier_cofactor_has_integer_lift

end CollatzResearch
