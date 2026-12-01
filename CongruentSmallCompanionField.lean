import Mathlib

/-! Finite checks for the rank-five quadratic base change with companion `E₅`. -/

namespace BSD.CongruentSmallCompanionField

theorem field_local_data :
    (57715 : ℕ) = 5 * (7 * 17 * 97) ∧
    (-11543 : ℤ) % 8 = 1 ∧ (-11543 : ℤ) % 5 = 2 := by
  decide

theorem companion_point : (75 / 8 : ℚ) ^ 2 = (25 / 4 : ℚ) ^ 3 - 25 * (25 / 4) := by
  norm_num

theorem transferred_point : (-11543 : ℚ) * (-865725 / 8) ^ 2 =
    (-288575 / 4 : ℚ) ^ 3 - (57715 : ℚ) ^ 2 * (-288575 / 4) := by
  norm_num

-- Bits record the classes of P, (0,0), and (5,0), in that order.
private def kummerPair (j : Fin 8) : ℤ × ℤ :=
  (((-1 : ℤ) ^ (j.val / 2 % 2)) * 5 ^ (j.val / 4),
    5 ^ (j.val % 2 + j.val / 2 % 2) * 10 ^ (j.val / 4))

private def residueSquare (a : ℤ) (p : ℕ) : Bool :=
  (a % (p : ℤ)).toNat ^ ((p - 1) / 2) % p == 1

private def locallyDivisible (j : Fin 8) (p : ℕ) : Bool :=
  residueSquare (kummerPair j).1 p && residueSquare (kummerPair j).2 p

/-- No nonzero class among the eight global Kummer classes is locally
divisible by two at both ramified primes. -/
theorem antinorm_kernel_is_zero : ∀ j : Fin 8,
    locallyDivisible j 7 = true → locallyDivisible j 17 = true → j = 0 := by
  decide

theorem isogeny_sha_order {j sha : ℕ} (hIndex : j = 512) (hSelmer : j * sha = 512) :
    sha = 1 := by
  subst j
  omega

theorem relative_bsd_factor : (1 / 2 : ℚ) * 32 * (1 / 256) * 16 = 1 := by
  norm_num

theorem companion_height_checks :
    (11 / 4 : ℚ) ^ 3 < 25 ∧ (11 / 4 : ℚ) ^ 7 < 1681 ∧ 1681 < (8 / 3 : ℚ) ^ 8 := by
  norm_num

theorem product_quotient_bound {base twist : ℝ}
    (hBase : |base| < 1 / (8 * 10 ^ 22)) (hTwist : |twist| < 8 / 5) :
    |base * twist| < 1 / (5 * 10 ^ 22) := by
  rw [abs_mul]
  calc
    |base| * |twist| < (1 / (8 * 10 ^ 22)) * (8 / 5) :=
      mul_lt_mul'' hBase hTwist (abs_nonneg base) (abs_nonneg twist)
    _ = 1 / (5 * 10 ^ 22) := by norm_num

#print axioms antinorm_kernel_is_zero
#print axioms transferred_point
#print axioms isogeny_sha_order
#print axioms relative_bsd_factor
#print axioms companion_height_checks
#print axioms product_quotient_bound

end BSD.CongruentSmallCompanionField
