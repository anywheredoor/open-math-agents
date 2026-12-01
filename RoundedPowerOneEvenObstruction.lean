import RoundedPowerOneEven
import PowerOneCofactorRealization
import PowerOneSecondaryShadow

namespace CollatzResearch

/-- Fix any high first valuation in the even three-cycle comparison.
The two earlier comparison arms still miss arbitrarily large exponents
at every prescribed bounded depth after that valuation clock. -/
theorem power_one_fifteen_bounded_follow_up_misses {k e : Nat} (k_pos : 0 < k) (phase : e < 3)
    (D bound : Nat) :
    let v := 3 * k + 3 + e
    ∃ m w, bound ≤ m ∧ m % 4 = 0 ∧ w % 2 = 1 ∧ (3 : Nat) ^ (m - 1) + 5 = 2 ^ v * w ∧
      ∀ i ≤ D, ∀ j ≤ D,
        (shortcut^[i + v]) (3 ^ m + 1) ≠ (shortcut^[j + v]) (3 ^ (m - 1) + 1) ∧
        (shortcut^[i + v]) (3 ^ m + 1) ≠ (shortcut^[j + v]) (3 ^ (m - 2) + 1) := by
  let v := 3 * k + 3 + e
  let a := 2 * k + 2 + e
  let q := (3 : Nat) ^ a
  let P := (3 : Nat) ^ (k - 1)
  let c := powerOneFifteenOffset e
  let C := c + P + q * c + q
  let B := (2 : Nat) ^ D * C
  let l := D + (C + 3)
  have phase_bounds : 2 ≤ c ∧ c ≤ 10 := by
    have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have valuation : 4 ≤ v := by dsimp [v]; omega
  have precision : 3 ≤ D + l := calc
    _ ≤ C + 3 := Nat.le_add_left _ _
    _ ≤ l := Nat.le_add_left _ _
    _ ≤ D + l := Nat.le_add_left _ _
  obtain ⟨m, w, beyond, even, odd, factor, close⟩ :=
    power_one_realizes_secondary_shadow valuation precision a (max bound 2)
  have w_pos : 0 < w := by omega
  have m_large : 2 ≤ m := (Nat.le_max_right bound 2).trans beyond
  have room : c ≤ q * w := calc
    c ≤ 10 := phase_bounds.2
    _ ≤ (3 : Nat) ^ 4 := by decide
    _ ≤ q := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ w_pos
  have q_odd : q % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
  have P_pos : 0 < P := Nat.pow_pos (by decide)
  have large : B < (2 : Nat) ^ l := by
    dsimp only [l, B]
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left ((show C < C + 3 by omega).trans Nat.lt_two_pow_self) (Nat.two_pow_pos D)
  have upper_scale : P * (q * w) = (3 : Nat) ^ (3 * k + 1 + e) * w := by
    dsimp only [P, q, a]
    rw [← Nat.mul_assoc, ← pow_add, show k - 1 + (2 * k + 2 + e) = 3 * k + 1 + e by omega]
  obtain ⟨native, earlier, core⟩ := power_three_plus_one_fifteen_paths m_large phase w_pos factor
  change (shortcut^[v]) (3 ^ m + 1) = q * w - c at native
  change (shortcut^[v]) (3 ^ (m - 1) + 1) = 3 ^ (3 * k + 1 + e) * w - 1 at earlier
  change (shortcut^[v]) (3 ^ (m - 2) + 1) = w at core
  refine ⟨m, w, (Nat.le_max_left _ _).trans beyond, even, odd, factor, ?_⟩
  intro i hi j hj
  have lower_i : (2 : Nat) ^ i ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hi
  have lower_j : (2 : Nat) ^ j ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hj
  have higher : (2 : Nat) ^ i * c + 2 ^ j * P ≤ B := calc
    _ ≤ 2 ^ D * c + 2 ^ D * P := Nat.add_le_add (Nat.mul_le_mul_right _ lower_i) (Nat.mul_le_mul_right _ lower_j)
    _ = 2 ^ D * (c + P) := by rw [Nat.mul_add]
    _ ≤ B := Nat.mul_le_mul_left _ ((Nat.le_add_right (c + P) (q * c)).trans (Nat.le_add_right _ q))
  have unscaled : q * ((2 : Nat) ^ i * c) + 2 ^ j * q ≤ B := calc
    _ ≤ q * (2 ^ D * c) + 2 ^ D * q := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lower_i)) (Nat.mul_le_mul_right _ lower_j)
    _ = 2 ^ D * (q * c + q) := by ring
    _ ≤ B := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left (q * c) (c + P)) q)
  have enough : (2 : Int) ^ (max i j + l) ∣ (q : Int) * w - 1 := by
    have low := (pow_dvd_pow (2 : Int) (Nat.add_le_add_right (max_le hi hj) l)).trans close
    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using low
  have separated := power_one_secondary_shadow_separates q_odd P_pos phase_bounds.1 room enough
    (by exact_mod_cast higher.trans_lt large) (by exact_mod_cast unscaled.trans_lt large)
  rw [upper_scale] at separated
  change (shortcut^[i + v]) (3 ^ m + 1) ≠ (shortcut^[j + v]) (3 ^ (m - 1) + 1) ∧
    (shortcut^[i + v]) (3 ^ m + 1) ≠ (shortcut^[j + v]) (3 ^ (m - 2) + 1)
  simpa only [Function.iterate_add_apply shortcut i v, Function.iterate_add_apply shortcut j v,
    native, earlier, core] using separated

#print axioms power_one_fifteen_bounded_follow_up_misses

end CollatzResearch
