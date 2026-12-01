import OddThenRisePrefixComparisons
import GrowingResidueTransport

namespace CollatzResearch

private theorem eighth_prefix_three_rise_value {x v : Nat}
    (scale : x + 5 = 6561 * v) (residue : v % 3 = 1) :
    (shortcut^[10]) (oddThenRisePrefixComparison 3 3 x) = v := by
  let t := v / 3
  have v_form : v = 3 * t + 1 := by dsimp [t]; omega
  have input : oddThenRisePrefixComparison 3 3 x = 340 + 2 ^ 10 * t := by
    change (1024 * (x + 5) - 6561) / 19683 - 1 = 340 + 1024 * t
    rw [scale, v_form]
    have numerator : 1024 * (6561 * (3 * t + 1)) - 6561 = 19683 * (1024 * t + 341) := by
      rw [Nat.mul_add 6561, Nat.mul_one, Nat.mul_add 1024,
        Nat.add_sub_assoc (by decide : 6561 ≤ 1024 * 6561)]
      ring
    rw [numerator, Nat.mul_div_cancel_left _ (by decide : 0 < 19683)]
    omega
  rw [input, (shortcut_translate_odd_count 10 340 t).2, v_form]
  have base : (shortcut^[10]) 340 = 1 := by decide
  have odds : oddSteps 10 340 = 1 := by decide
  rw [base, odds, pow_one, Nat.add_comm]

/-- The eighth of the original odd-run start supplies the small ternary cofactor
at the exit after three rising blocks. -/
theorem eighth_prefix_supplies_three_rise_cofactor (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (eighth : label (p / 8) = true) (run : ElevenRiseRun (pureOddThenHalf k u) 3) :
    ∃ v, ((elevenRise^[3]) (pureOddThenHalf k u)) + 5 = 6561 * v ∧ label v = true := by
  let x := (elevenRise^[3]) (pureOddThenHalf k u)
  obtain ⟨v, scale⟩ := (pure_odd_then_rise_terminal_ternary_divisibility u_odd run).1
  change x + 5 = 6561 * v at scale
  have affine := pure_odd_then_rise_affine_form u_odd run
  change 1024 * (x + 5) = 6561 + 3 ^ (6 + k + 3) * u at affine
  have reduced : 1024 * v = 1 + 3 ^ (k + 1) * u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6561)
    calc
      _ = 1024 * (x + 5) := by rw [scale, Nat.mul_left_comm]
      _ = _ := by
        rw [affine, show 6 + k + 3 = 8 + (k + 1) by omega, pow_add, Nat.mul_assoc,
          Nat.mul_add, Nat.mul_one]
        rfl
  have phase : v % 3 = 1 := by
    have input : 1024 * v % 3 = 1 := by
      rw [reduced, pow_succ' (3 : Nat), Nat.mul_assoc, Nat.add_comm, Nat.mul_add_mod_self_left]
    omega
  have good := pure_odd_then_rise_prefix_comparison_true label halve odd_step form u_odd
    (depth := 3) (by omega) (by simpa only [show (2 : Nat) ^ 3 = 8 by decide] using eighth) run
  have walk := shortcut_iterate_label label halve odd_step 10 (oddThenRisePrefixComparison 3 3 x)
  rw [eighth_prefix_three_rise_value scale phase] at walk
  exact ⟨v, scale, walk.trans good⟩

/-- A cofactor at the three-rise exit follows a fixed thirteen-shortcut
word whenever the native orbit is aligned at the eleven-cycle center. -/
theorem eighth_prefix_cofactor_thirteen_step {v q : Nat} (entry : 2187 * v + 4 = 8192 * q) :
    (shortcut^[13]) v = q + 6 := by
  have aligned : 2187 * v + 4 ≡ 2187 * 884 + 4 [MOD 8192] := by
    change (2187 * v + 4) % 8192 = (2187 * 884 + 4) % 8192
    rw [entry, Nat.mul_mod_right]
  have residue : v % 8192 = 884 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 8192 2187)
      (Nat.ModEq.add_right_cancel' 4 aligned)
  let t := v / 8192
  have v_form : v = 884 + 8192 * t := by rw [← residue]; exact (Nat.mod_add_div v 8192).symm
  have q_form : q = 2187 * t + 236 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8192)
    rw [← entry, v_form]
    ring
  have translated := (shortcut_translate_odd_count 13 884 t).2
  change (shortcut^[13]) (884 + 8192 * t) = (shortcut^[13]) 884 + 3 ^ oddSteps 13 884 * t at translated
  rw [v_form, translated, q_form]
  have base : (shortcut^[13]) 884 = 242 := by decide
  have odds : oddSteps 13 884 = 7 := by decide
  rw [base, odds]
  change 242 + 2187 * t = 2187 * t + 236 + 6
  omega

theorem eighth_prefix_supplies_aligned_cofactor (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u q : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (eighth : label (p / 8) = true) (run : ElevenRiseRun (pureOddThenHalf k u) 3)
    (aligned : ((elevenRise^[3]) (pureOddThenHalf k u)) + 17 = 24576 * q) :
    label (q + 6) = true := by
  obtain ⟨v, native, good⟩ :=
    eighth_prefix_supplies_three_rise_cofactor label halve odd_step form u_odd eighth run
  have entry : 2187 * v + 4 = 8192 * q := by
    have split : 3 * (2187 * v + 4) = 3 * (8192 * q) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, show (3 : Nat) * 2187 = 6561 by decide, ← native]
      omega
    exact Nat.eq_of_mul_eq_mul_left (by decide) split
  rw [← eighth_prefix_cofactor_thirteen_step entry]
  exact (shortcut_iterate_label label halve odd_step 13 v).trans good

theorem shortcut_positive_cycle_powers (r t : Nat) :
    (shortcut^[2 * r]) (2 ^ (2 * r) * t + 1) = 3 ^ r * t + 1 := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have base (z : Nat) : (shortcut^[2]) (4 * z + 1) = 3 * z + 1 := by
      have walk := (shortcut_translate_odd_count 2 1 z).2
      change (shortcut^[2]) (1 + 4 * z) = 1 + 3 * z at walk
      simpa only [Nat.add_comm] using walk
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, Function.iterate_add_apply,
      pow_add, show (2 : Nat) ^ 2 = 4 by decide,
      show (2 : Nat) ^ (2 * r) * 4 * t = 4 * (2 ^ (2 * r) * t) by ac_rfl, base,
      show 3 * (2 ^ (2 * r) * t) = 2 ^ (2 * r) * (3 * t) by ac_rfl,
      ih (3 * t), pow_succ, Nat.mul_assoc]

/-- The same cofactor orbit follows the positive one-two cycle when further
binary digits remain fixed. -/
theorem aligned_eighth_prefix_follows_positive_cycle (r t : Nat) :
    (shortcut^[2 * r + 6]) (2 ^ (2 * r + 6) * t + 6) = 3 ^ (r + 2) * t + 1 := by
  have walk := (shortcut_translate_odd_count 6 6 (2 ^ (2 * r) * t)).2
  change (shortcut^[6]) (6 + 64 * (2 ^ (2 * r) * t)) = 1 + 9 * (2 ^ (2 * r) * t) at walk
  have input : 2 ^ (2 * r + 6) * t + 6 = 6 + 64 * (2 ^ (2 * r) * t) := by
    rw [pow_add, show (2 : Nat) ^ 6 = 64 by decide]
    ac_rfl
  rw [input, Function.iterate_add_apply, walk,
    show 1 + 9 * (2 ^ (2 * r) * t) = 2 ^ (2 * r) * (9 * t) + 1 by ac_rfl,
    shortcut_positive_cycle_powers, pow_add, Nat.mul_assoc]
  rfl

#print axioms eighth_prefix_supplies_aligned_cofactor
#print axioms aligned_eighth_prefix_follows_positive_cycle

end CollatzResearch
