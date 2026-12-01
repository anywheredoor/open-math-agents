import RoundedPowerOneEven
import PowerOneShiftedJoins

namespace CollatzResearch

private theorem three_pow_add_mod_2048 {i j k a b c : Nat}
    (left : (3 : Nat) ^ i % 2048 = a) (right : (3 : Nat) ^ j % 2048 = b)
    (exponents : i + j = k) (product : a * b % 2048 = c) : (3 : Nat) ^ k % 2048 = c := by
  rw [← exponents, pow_add, Nat.mul_mod, left, right]
  exact product

private theorem three_pow_fifteen_class_data :
    (3 : Nat) ^ 512 % 2048 = 1 ∧ (3 : Nat) ^ 443 % 2048 = 315 := by
  have at1 : (3 : Nat) ^ 1 % 2048 = 3 := by decide
  have at2 : (3 : Nat) ^ 2 % 2048 = 9 := by decide
  have at4 : (3 : Nat) ^ 4 % 2048 = 81 := by decide
  have at8 : (3 : Nat) ^ 8 % 2048 = 417 := three_pow_add_mod_2048 at4 at4 (by decide) (by decide)
  have at16 : (3 : Nat) ^ 16 % 2048 = 1857 := three_pow_add_mod_2048 at8 at8 (by decide) (by decide)
  have at32 : (3 : Nat) ^ 32 % 2048 = 1665 := three_pow_add_mod_2048 at16 at16 (by decide) (by decide)
  have at64 : (3 : Nat) ^ 64 % 2048 = 1281 := three_pow_add_mod_2048 at32 at32 (by decide) (by decide)
  have at128 : (3 : Nat) ^ 128 % 2048 = 513 := three_pow_add_mod_2048 at64 at64 (by decide) (by decide)
  have at256 : (3 : Nat) ^ 256 % 2048 = 1025 := three_pow_add_mod_2048 at128 at128 (by decide) (by decide)
  have at384 : (3 : Nat) ^ 384 % 2048 = 1537 := three_pow_add_mod_2048 at256 at128 (by decide) (by decide)
  have at416 : (3 : Nat) ^ 416 % 2048 = 1153 := three_pow_add_mod_2048 at384 at32 (by decide) (by decide)
  have at432 : (3 : Nat) ^ 432 % 2048 = 961 := three_pow_add_mod_2048 at416 at16 (by decide) (by decide)
  have at440 : (3 : Nat) ^ 440 % 2048 = 1377 := three_pow_add_mod_2048 at432 at8 (by decide) (by decide)
  have at442 : (3 : Nat) ^ 442 % 2048 = 105 := three_pow_add_mod_2048 at440 at2 (by decide) (by decide)
  exact ⟨three_pow_add_mod_2048 at256 at256 (by decide) (by decide),
    three_pow_add_mod_2048 at442 at1 (by decide) (by decide)⟩

/-- An even exponent class is ruled out by the first equal-scale exit
from the three-cycle comparison and a five-shortcut tail. -/
theorem power_three_plus_one_joins_previous_at_four_forty_four {m : Nat} (bits : m % 512 = 444) :
    (shortcut^[11]) (3 ^ m + 1) = (shortcut^[11]) (3 ^ (m - 1) + 1) := by
  have before : (m - 1) % 512 = 443 := by omega
  have exponent : 443 + 512 * ((m - 1) / 512) = m - 1 := by rw [← before]; exact Nat.mod_add_div _ _
  obtain ⟨cycle, seed⟩ := three_pow_fifteen_class_data
  have power_mod : ((3 : Nat) ^ (m - 1)) % 2048 = 315 := calc
    _ = (3 ^ 443 * ((3 : Nat) ^ 512) ^ ((m - 1) / 512)) % 2048 := by rw [← pow_mul, ← pow_add, exponent]
    _ = _ := by rw [Nat.mul_mod, seed, Nat.pow_mod ((3 : Nat) ^ 512) ((m - 1) / 512) 2048, cycle, one_pow]; decide
  have added : (((3 : Nat) ^ (m - 1) + 5) % 2048) = 320 := by rw [Nat.add_mod, power_mod]
  have divides : 64 ∣ (3 : Nat) ^ (m - 1) + 5 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2048), added]
  obtain ⟨w, factor⟩ := divides
  have w_mod : w % 32 = 5 := by
    have seen : (64 * w) % 2048 = 320 := by rw [← factor, added]
    omega
  obtain ⟨native, earlier, _⟩ := power_three_plus_one_fifteen_paths (k := 1) (e := 0)
    (by omega : 2 ≤ m) (by decide) (by omega : 0 < w) factor
  have checked : powerOneShiftedJoinCheck 4 5 4 1 5 w = true := by
    unfold powerOneShiftedJoinCheck
    dsimp only
    rw [show w % 2 ^ 5 = 5 from w_mod]
    decide
  have joined := power_one_shifted_join_sound checked
  have at_clock (n : Nat) : (shortcut^[11]) n = (shortcut^[5]) ((shortcut^[6]) n) :=
    Function.iterate_add_apply shortcut 5 6 n
  simpa only [at_clock, native, earlier, powerOneFifteenOffset] using joined

#print axioms power_three_plus_one_joins_previous_at_four_forty_four

end CollatzResearch
