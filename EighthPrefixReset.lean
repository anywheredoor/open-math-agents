import EighthPrefixGeneralPeriod

namespace CollatzResearch

theorem reset_eighth_prefix_forward {periods u r : Nat} (positive : 0 < periods)
    (relation : 3 ^ (7 * periods + 2) * u = 32 * r + 1) :
    let y := (shortcut^[11 * (periods - 1) + 5]) (2 ^ (11 * (periods - 1)) * u + 6)
    ∃ d, 3 * periods + 6 ≤ 2 * d ∧ r < 3 ^ d * y ∧ 3 ^ d * y ≤ r + 22 * 3 ^ d := by
  by_cases multiple : 2 ≤ periods
  · obtain ⟨d, _, count, lower, upper, _⟩ := reset_eighth_prefix_multiple_period_forward multiple relation
    exact ⟨d, count, lower, upper⟩
  obtain rfl : periods = 1 := by omega
  change 19683 * u = 32 * r + 1 at relation
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.one_mul]
  change ∃ d, 9 ≤ 2 * d ∧ r < 3 ^ d * (shortcut^[5]) (u + 6) ∧
    3 ^ d * (shortcut^[5]) (u + 6) ≤ r + 22 * 3 ^ d
  have congruence : 19683 * u ≡ 19683 * 11 [MOD 32] := by
    change (19683 * u) % 32 = (19683 * 11) % 32
    rw [relation, Nat.mul_add_mod_self_left]
  have residue : u % 32 = 11 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 32 19683) congruence
  let t := u / 32
  have u_form : u = 11 + 32 * t := by rw [← residue]; exact (Nat.mod_add_div _ _).symm
  have r_form : r = 6766 + 19683 * t := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32)
    have total : 32 * r + 1 = 32 * (6766 + 19683 * t) + 1 := by rw [← relation, u_form]; ring
    exact Nat.add_right_cancel total
  have walk : (shortcut^[5]) (u + 6) = 5 + 9 * t := by
    have translated := (shortcut_translate_odd_count 5 17 t).2
    change (shortcut^[5]) (17 + 32 * t) = 5 + 9 * t at translated
    rw [u_form, show 11 + 32 * t + 6 = 17 + 32 * t by omega]
    exact translated
  have scaled : (3 : Nat) ^ 7 * (shortcut^[5]) (u + 6) = r + 4169 := by
    rw [walk, r_form]
    ring
  exact ⟨7, by decide, by rw [scaled]; omega, by rw [scaled]; exact Nat.add_le_add_left (by decide) _⟩

#print axioms reset_eighth_prefix_forward

end CollatzResearch
