import Mathlib

open scoped BigOperators

namespace BSD.HeegnerHeightMoments57715

private def quadraticSign (x : ZMod 89) : ℤ :=
  if x = 0 then 0 else if x ^ 44 = 1 then 1 else -1

private def frobeniusTrace (d : ZMod 89) : ℤ :=
  -∑ x : ZMod 89, quadraticSign (x ^ 3 - d ^ 2 * x)

theorem split_prime_and_twisted_traces :
    Nat.Prime 89 ∧ (10 : ZMod 89) ≠ 0 ∧
    (10 : ZMod 89) ^ 2 = -(37 * 57715) ∧
    quadraticSign (-57715) = -1 ∧
    frobeniusTrace 1 = 10 ∧ frobeniusTrace 57715 = -10 ∧
    frobeniusTrace 37 = -10 := by
  decide +kernel

theorem height_limit_at_split_prime :
    (frobeniusTrace 57715 : ℚ) / (89 + 1) = -(1 / 9) := by
  rw [split_prime_and_twisted_traces.2.2.2.2.2.1]
  norm_num

theorem completed_square {R : Type*} [CommRing R] (a b c q x y : R) :
    4 * a * (a * x ^ 2 + b * q * x * y + c * q ^ 2 * y ^ 2) =
      (2 * a * x + b * q * y) ^ 2 - (b ^ 2 - 4 * a * c) * q ^ 2 * y ^ 2 := by
  ring

/-- Subtracting the induced characters from the full family counts the common
rational line once. -/
theorem common_diagonal_weight {R : Type*} [Field R] {p v : R} (hp : p - 1 ≠ 0) :
    (p * v - v) / (p - 1) = v := by
  apply (div_eq_iff hp).2
  ring

private def generatorRealNumerator : ℤ :=
  -159018940731394048915869450335628173318519780336063865792235724692299254952682878

private def generatorImaginaryNumerator : ℤ :=
  37665443537992811158369057204983166563533638729617712455778071412376998360840

/-- The norm and split residues identify the principal power of the prime over 89.
The ratio at the two places above 13 has a nontrivial principal-unit component. -/
theorem generator_at_eighty_nine :
    generatorRealNumerator % 2 = generatorImaginaryNumerator % 2 ∧
    generatorRealNumerator ^ 2 + 2135455 * generatorImaginaryNumerator ^ 2 = 4 * 89 ^ 82 ∧
    (generatorRealNumerator - 79 * generatorImaginaryNumerator) % 89 = 0 ∧
    (generatorRealNumerator + 79 * generatorImaginaryNumerator) % 89 = 68 ∧
    (69 : ℤ) ^ 2 % 169 = (-2135455 : ℤ) % 169 ∧
    (generatorRealNumerator + 69 * generatorImaginaryNumerator) % 169 = 21 ∧
    (generatorRealNumerator - 69 * generatorImaginaryNumerator) % 169 = 109 ∧
    Nat.Coprime 109 169 ∧ Nat.Coprime 82 13 ∧
    (25 * 109 : ℕ) % 169 = 21 ∧ (25 : ℕ) ^ 12 % 169 = 27 := by
  norm_num [generatorRealNumerator, generatorImaginaryNumerator, Nat.Coprime]

/-- The local even-power generating factor and the constants of the real density. -/
theorem regularized_division_rational_factors :
    (1 + 1 / (89 : ℚ)) / (1 + 79 / (89 : ℚ) ^ 2) = 801 / 800 ∧
    ((89 : ℚ) / 100) ^ 2 / ((89 / 88) * (801 / 800)) = 176 / 225 ∧
    (3 / 16 : ℚ) * (176 / 225) = 11 / 75 := by
  norm_num

/-- Real and imaginary coordinates in the local logarithmic moment at 89. -/
theorem logarithmic_moment_rational_factors :
    (2 : ℚ) * (-5 / 89) = -10 / 89 ∧
    (-5 / 89 : ℚ) ^ 2 + (8 / 89) ^ 2 = 1 / 89 ∧
    (2 : ℚ) * ((1 / 2) * (-5 / 89) - (11 / 36) * (8 / 89)) = -1 / 9 ∧
    (94 / 89 : ℚ) ^ 2 + (8 / 89) ^ 2 = 100 / 89 ∧
    (8 / 89 : ℚ) / (94 / 89) = 4 / 47 := by
  norm_num

/-- The prime-power height probe at the trivial character is the geometric sum. -/
theorem prime_power_probe_augmentation {R : Type*} [CommSemiring R] (l : R) (j : ℕ) :
    (∑ i ∈ Finset.range (j + 2), l ^ i) =
      (∑ i ∈ Finset.range j, l ^ i) + (l + 1) * l ^ j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
  ring

#print axioms BSD.HeegnerHeightMoments57715.prime_power_probe_augmentation
#print axioms BSD.HeegnerHeightMoments57715.logarithmic_moment_rational_factors
#print axioms BSD.HeegnerHeightMoments57715.regularized_division_rational_factors
#print axioms BSD.HeegnerHeightMoments57715.split_prime_and_twisted_traces
#print axioms BSD.HeegnerHeightMoments57715.height_limit_at_split_prime
#print axioms BSD.HeegnerHeightMoments57715.completed_square
#print axioms BSD.HeegnerHeightMoments57715.common_diagonal_weight
#print axioms BSD.HeegnerHeightMoments57715.generator_at_eighty_nine

end BSD.HeegnerHeightMoments57715
