import CrestDoublingBridge

namespace CollatzResearch

/-- Once the binary class extends two digits past the valuation of the
odd-run parameter, the adaptive quarter-bridge crest is fixed. -/
theorem quarter_bridge_crest_lift {r bits : Nat} (s : Nat)
    (visible : (177147 * r + 145619) % 2 ^ (bits - 1) ≠ 0) :
    oddCrestDigit (708588 * (r + 2 ^ bits * s) + 582475) =
      oddCrestDigit (708588 * r + 582475) := by
  let v := 177147 * r + 145619
  let y := 708588 * r + 582475
  have v_pos : 0 < v := by dsimp [v]; omega
  obtain ⟨k, u, param, u_odd⟩ := power_two_odd_part v v_pos
  have bound : k + 2 ≤ bits := by
    by_contra! hidden
    have div : (2 : Nat) ^ (bits - 1) ∣ 2 ^ k :=
      (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
    have divided : (2 : Nat) ^ (bits - 1) ∣ v := by
      rw [param]
      exact dvd_mul_of_dvd_left div _
    exact visible (Nat.mod_eq_zero_of_dvd divided)
  have form : y + 1 = 2 ^ ((k + 1) + 1) * u := by
    calc
      _ = 4 * v := by dsimp [v, y]; ring
      _ = _ := by rw [param, show k + 1 + 1 = 2 + k by omega, pow_add, Nat.mul_assoc]; rfl
  have powered : (2 : Nat) ^ (k + 4) * 2 ^ (bits - (k + 2)) = 4 * 2 ^ bits := by
    rw [← pow_add, show k + 4 + (bits - (k + 2)) = 2 + bits by omega, pow_add]
    rfl
  have lift := odd_crest_digit_lift form u_odd (2 ^ (bits - (k + 2)) * (177147 * s))
  have input : 708588 * (r + 2 ^ bits * s) + 582475 =
      y + 2 ^ (k + 1 + 3) * (2 ^ (bits - (k + 2)) * (177147 * s)) := by
    rw [show k + 1 + 3 = k + 4 by omega, ← Nat.mul_assoc ((2 : Nat) ^ (k + 4)), powered]
    dsimp [y]
    ring
  rw [input]
  exact lift

def quarterCrestFixed64 (r : Nat) : Bool :=
  let v := 177147 * r + 145619
  (List.range 5).any fun k =>
    (v % 2 ^ k == 0) && (v / 2 ^ k % 2 == 1) && (3 ^ (k + 1) * (v / 2 ^ k) % 4 == 3)

/-- Thirty-one out of sixty-four parameter classes have a certified
dropping crest using these six binary digits. -/
theorem quarter_crest_fixed_count :
    ((List.range 64).filter quarterCrestFixed64).length = 31 := by
  decide

theorem quarter_bridge_passes_fixed64 {t : Nat} (checked : quarterCrestFixed64 (t % 64) = true) :
    quarterBridgeSource (1048576 * t + 861951) = true := by
  let r := t % 64
  let v := 177147 * r + 145619
  obtain ⟨k, bounded, flags⟩ := List.any_eq_true.mp checked
  have k_bound := List.mem_range.mp bounded
  obtain ⟨both, drop⟩ := Bool.and_eq_true_iff.mp flags
  obtain ⟨divisible, odd⟩ := Bool.and_eq_true_iff.mp both
  let u := v / 2 ^ k
  have part : v = 2 ^ k * u := by
    have h := Nat.mod_add_div v (2 ^ k)
    rw [beq_iff_eq.mp divisible, Nat.zero_add] at h
    exact h.symm
  have visible : v % 32 ≠ 0 := by
    intro hides
    have div : (2 : Nat) ^ (k + 1) ∣ 32 :=
      (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega : k + 1 ≤ 5)
    have h := div.trans (Nat.dvd_of_mod_eq_zero hides)
    rw [part, pow_succ] at h
    have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) h)
    exact (by decide : (0 : Nat) ≠ 1) (zero.symm.trans (beq_iff_eq.mp odd))
  have form : 708588 * r + 582475 + 1 = 2 ^ ((k + 1) + 1) * u := by
    calc
      _ = 4 * v := by dsimp [v]; ring
      _ = _ := by rw [part, show k + 1 + 1 = 2 + k by omega, pow_add, Nat.mul_assoc]; rfl
  have root_drop : oddCrestDigit (708588 * r + 582475) = 3 :=
    (odd_crest_digit_of_form form (beq_iff_eq.mp odd)).trans (beq_iff_eq.mp drop)
  have stable := quarter_bridge_crest_lift (r := t % 64) (bits := 6) (t / 64) visible
  change oddCrestDigit (708588 * (t % 64 + 64 * (t / 64)) + 582475) =
    oddCrestDigit (708588 * (t % 64) + 582475) at stable
  rw [Nat.mod_add_div] at stable
  have chosen : oddCrestDigit (708588 * t + 582475) = 3 :=
    stable.trans root_drop
  unfold quarterBridgeSource
  rw [Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < (1048576 : Nat))]
  have quotient : t + 861951 / 1048576 = t := by
    rw [Nat.div_eq_of_lt (by decide : 861951 < 1048576), Nat.add_zero]
  rw [quotient, chosen]
  decide

#print axioms quarter_bridge_passes_fixed64
#print axioms quarter_crest_fixed_count

end CollatzResearch
