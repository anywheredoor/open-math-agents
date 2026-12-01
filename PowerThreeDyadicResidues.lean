import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

private theorem three_power_two_lift_factor (n : Nat) :
    ∃ u, u % 2 = 1 ∧ (3 : Nat) ^ (2 ^ (n + 1)) = 1 + 2 ^ (n + 3) * u := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨u, odd, factor⟩ := ih
    refine ⟨u + 2 ^ (n + 2) * (u * u), ?_, ?_⟩
    · have even : (2 : Nat) ^ (n + 2) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1 ≤ n + 2))
      rw [Nat.add_mod, odd, Nat.mul_mod, even, Nat.zero_mul]
    · have double : (2 : Nat) ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [pow_succ']
      have four : (2 : Nat) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) := by
        rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ']
      rw [pow_succ (2 : Nat) (n + 1), pow_mul, factor, four, double]
      ring

private theorem modEq_lift_to_double {M x r : Nat} (low : x ≡ r [MOD M]) :
    x ≡ r [MOD 2 * M] ∨ x + M ≡ r [MOD 2 * M] := by
  obtain ⟨u, offset⟩ := Nat.modEq_iff_dvd.mp low
  by_cases even : u % 2 = 0
  · left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨u / 2, ?_⟩
    have form : u = 2 * (u / 2) := by omega
    calc
      _ = (M : Int) * u := offset
      _ = (M : Int) * (2 * (u / 2)) := congrArg ((M : Int) * ·) form
      _ = _ := by push_cast; ring
  · right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨u / 2, ?_⟩
    have form : u - 1 = 2 * (u / 2) := by omega
    calc
      _ = (M : Int) * (u - 1) := by push_cast; rw [mul_sub, mul_one]; omega
      _ = (M : Int) * (2 * (u / 2)) := congrArg ((M : Int) * ·) form
      _ = _ := by push_cast; ring

/-- Powers of three cover the two residue classes modulo eight that
they encounter, at every finer dyadic precision. -/
theorem three_pow_represents_dyadic_residue (n r : Nat) (allowed : r % 8 = 1 ∨ r % 8 = 3) :
    ∃ m, (3 : Nat) ^ m ≡ r [MOD 2 ^ (n + 3)] := by
  induction n with
  | zero =>
    rcases allowed with one | three
    · exact ⟨0, one.symm⟩
    · exact ⟨1, three.symm⟩
  | succ n ih =>
    let M := (2 : Nat) ^ (n + 3)
    have at_double : (2 : Nat) ^ (n + 1 + 3) = 2 * M := by
      dsimp only [M]
      rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ']
    rw [at_double]
    obtain ⟨m, low⟩ := ih
    rcases modEq_lift_to_double low with same | shifted
    · exact ⟨m, same⟩
    · obtain ⟨u, u_odd, lift⟩ := three_power_two_lift_factor n
      let p := (3 : Nat) ^ m
      have p_odd : p % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
      have product_odd : (p * u) % 2 = 1 := by rw [Nat.mul_mod, p_odd, u_odd]
      have form : p * u = 1 + 2 * (p * u / 2) := by omega
      have product : p * (1 + M * u) = p + M + (2 * M) * (p * u / 2) := calc
        _ = p + M * (p * u) := by ring
        _ = p + M * (1 + 2 * (p * u / 2)) := congrArg (fun x => p + M * x) form
        _ = _ := by ring
      have flip : ((3 : Nat) ^ (m + 2 ^ (n + 1))) ≡ p + M [MOD 2 * M] := by
        change ((3 : Nat) ^ (m + 2 ^ (n + 1))) % (2 * M) = (p + M) % (2 * M)
        rw [pow_add, lift]
        change (p * (1 + M * u)) % (2 * M) = _
        rw [product, Nat.add_mul_mod_self_left]
      exact ⟨_, flip.trans shifted⟩

private theorem three_power_two_period (n : Nat) :
    (3 : Nat) ^ (2 ^ (n + 1)) ≡ 1 [MOD 2 ^ (n + 3)] := by
  obtain ⟨u, _, lift⟩ := three_power_two_lift_factor n
  change ((3 : Nat) ^ (2 ^ (n + 1))) % (2 ^ (n + 3)) = 1 % (2 ^ (n + 3))
  rw [lift, Nat.add_mul_mod_self_left]

/-- Each permitted dyadic residue has representatives with arbitrarily
large ternary exponents. -/
theorem three_pow_represents_dyadic_residue_above (n r bound : Nat)
    (allowed : r % 8 = 1 ∨ r % 8 = 3) :
    ∃ m, bound ≤ m ∧ (3 : Nat) ^ m ≡ r [MOD 2 ^ (n + 3)] := by
  obtain ⟨m, hits⟩ := three_pow_represents_dyadic_residue n r allowed
  let P := (2 : Nat) ^ (n + 1)
  refine ⟨m + P * bound, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_left bound (Nat.two_pow_pos _)).trans (Nat.le_add_left _ _)
  · have same := ((three_power_two_period n).pow bound).mul_left ((3 : Nat) ^ m)
    rw [one_pow, Nat.mul_one] at same
    rw [pow_add (3 : Nat) m (P * bound), pow_mul (3 : Nat) P bound]
    exact same.trans hits

theorem three_pow_has_odd_inverse_at_dyadic_precision {a L : Nat} (precision : 3 ≤ L) :
    ∃ u, u % 2 = 1 ∧ (3 : Nat) ^ a * u ≡ 1 [MOD 2 ^ L] := by
  let n := L - 3
  let P := (2 : Nat) ^ (n + 1)
  have modulus : n + 3 = L := by dsimp [n]; omega
  have room : a ≤ P * (a + 1) := (Nat.le_succ a).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  let j := P * (a + 1) - a
  have total : a + j = P * (a + 1) := by dsimp [j]; omega
  refine ⟨3 ^ j, Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow), ?_⟩
  have period := three_power_two_period n
  change (3 : Nat) ^ P ≡ 1 [MOD 2 ^ (n + 3)] at period
  rw [modulus] at period
  rw [← pow_add, total, pow_mul (3 : Nat) P (a + 1)]
  simpa only [one_pow] using period.pow (a + 1)

#print axioms three_pow_represents_dyadic_residue_above
#print axioms three_pow_has_odd_inverse_at_dyadic_precision

end CollatzResearch
