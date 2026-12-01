import OddNineHighPhase
import ReverseFrontierTransfer
import PureOddRunExits

namespace CollatzResearch

theorem odd_run_label_eq (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {i t u : Nat} (positive : 0 < u) :
    label ((2 : Nat) ^ (i + t) * u - 1) = label (2 ^ t * (3 ^ i * u) - 1) := by
  have path : (shortcut^[i]) ((2 : Nat) ^ (i + t) * u - 1) = 2 ^ t * (3 ^ i * u) - 1 := by
    rw [pow_add, Nat.mul_assoc, all_odd_stretch (Nat.mul_pos (Nat.two_pow_pos _) positive)]
    rw [show (3 : Nat) ^ i * (2 ^ t * u) = 2 ^ t * (3 ^ i * u) by ac_rfl]
  exact (shortcut_iterate_label label halve odd_step i _).symm.trans (congrArg label path)

/-- Taking a binary prefix commutes with the common odd run as long as the
removed bits lie inside its remaining binary factor. -/
theorem odd_run_prefix_label_eq (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {i j t u : Nat} (positive : 0 < u) :
    label (((2 : Nat) ^ (t + j) * (3 ^ i * u) - 1) / 2 ^ j) = label (2 ^ (i + t) * u - 1) := by
  have z_pos : 0 < (2 : Nat) ^ t * (3 ^ i * u) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.pow_pos (by decide)) positive)
  rw [Nat.add_comm t j, pow_add (2 : Nat), Nat.mul_assoc, div_of_one_below_multiple (Nat.two_pow_pos _) z_pos]
  exact (odd_run_label_eq label halve odd_step positive).symm

/-- A failing odd arm and its convergent half yield reverse tripling all along
the common odd run while the failing values remain seven modulo eight. -/
theorem odd_run_reverse_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {i t u : Nat}
    (positive : 0 < u) (room : 2 ≤ t)
    (bad : label ((2 : Nat) ^ (i + t + 1) * u - 1) = false)
    (good : label ((2 : Nat) ^ (i + t) * u - 1) = true) :
    let x := (2 : Nat) ^ (t + 1) * (3 ^ i * u) - 1
    x % 8 = 7 ∧ label x = false ∧ label (x / 2) = true ∧ label (3 * x) = true := by
  let z := (2 : Nat) ^ t * (3 ^ i * u)
  let x := (2 : Nat) ^ (t + 1) * (3 ^ i * u) - 1
  have positive_z : 0 < z := Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.pow_pos (by decide)) positive)
  have x_form : x = 2 * z - 1 := by
    dsimp only [x, z]
    rw [pow_succ' (2 : Nat), Nat.mul_assoc]
  have x_half : x / 2 = z - 1 := by omega
  have divisible : 8 ∣ (2 : Nat) ^ (t + 1) := Nat.pow_dvd_pow 2 (show 3 ≤ t + 1 by omega)
  have mod_zero : (2 * z) % 8 = 0 := by
    dsimp only [z]
    rw [← Nat.mul_assoc, ← pow_succ' (2 : Nat)]
    exact Nat.mod_eq_zero_of_dvd (divisible.trans (dvd_mul_right _ _))
  have suffix : x % 8 = 7 := by omega
  have lower := odd_run_label_eq label halve odd_step (i := i) (t := t + 1) positive
  rw [← Nat.add_assoc] at lower
  have failed : label x = false := lower.symm.trans bad
  have parent : label (x / 2) = true := by
    rw [x_half]
    exact (odd_run_label_eq label halve odd_step (i := i) (t := t) positive).symm.trans good
  exact ⟨suffix, failed, parent, (triple_seven_mod_eight_label_eq_half label halve odd_step suffix).trans parent⟩

#print axioms odd_run_reverse_tripling
#print axioms odd_run_prefix_label_eq

end CollatzResearch
