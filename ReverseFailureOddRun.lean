import SharperTripling
import NegativeShadowDescent
import ReverseFrontierTransfer

namespace CollatzResearch

/-- If a nonconvergent integer has a convergent triple, a maximal
initial run of at least three odd shortcuts ends with exactly one halving. -/
theorem reverse_tripling_odd_run_terminal_mod_four (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u : Nat} (form : p = 2 ^ (k + 3) * u - 1) (odd : u % 2 = 1)
    (bad : label p = false) (triple : label (3 * p) = true) :
    ((3 : Nat) ^ (k + 3) * u - 1) % 4 = 2 := by
  have prod_odd : ((3 : Nat) ^ (k + 3) * u) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd (3 : Nat) by decide).pow).mul (Nat.odd_iff.mpr odd))
  have scale : (3 : Nat) ^ (k + 3) * u = 3 * (3 ^ (k + 2) * u) := by
    rw [show k + 3 = k + 2 + 1 by omega, pow_succ', Nat.mul_assoc]
  by_contra! different
  have congruence : ((3 : Nat) ^ (k + 2) * u) % 4 = 3 := by omega
  have meet := initial_odd_run_then_two_halves_joins_triple k u (by omega) congruence
  rw [← form] at meet
  have conflict := congrArg label meet
  rw [shortcut_iterate_label label halve odd_step, shortcut_iterate_label label halve odd_step,
    bad, triple] at conflict
  contradiction

theorem false_with_true_half_odd_run_terminal_mod_four (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u : Nat} (form : p = 2 ^ (k + 3) * u - 1) (odd : u % 2 = 1)
    (bad : label p = false) (half : label (p / 2) = true) :
    ((3 : Nat) ^ (k + 3) * u - 1) % 4 = 2 := by
  have scale : p + 1 = 8 * (2 ^ k * u) := by
    have pos : 0 < (2 : Nat) ^ (k + 3) * u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    calc
      _ = 2 ^ (k + 3) * u := by omega
      _ = _ := by rw [pow_add, show (2 : Nat) ^ 3 = 8 by decide]; ac_rfl
  have suffix : p % 8 = 7 := by omega
  have triple := (triple_seven_mod_eight_label_eq_half label halve odd_step suffix).trans half
  exact reverse_tripling_odd_run_terminal_mod_four label halve odd_step form odd bad triple

#print axioms reverse_tripling_odd_run_terminal_mod_four
#print axioms false_with_true_half_odd_run_terminal_mod_four

end CollatzResearch
