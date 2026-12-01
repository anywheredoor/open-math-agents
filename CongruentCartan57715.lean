import Mathlib

namespace BSD.CongruentCartan57715

private def gaussianPower : ℕ → ZMod 11 × ZMod 11
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := gaussianPower n
    (a - 7 * b, 7 * a + b)

private def slope (z : ZMod 11 × ZMod 11) : Option (ZMod 11) :=
  if z.1 = 0 then none else some (z.2 * z.1 ^ 9)

theorem oriented_generator :
    (∀ j k : Fin 12, slope (gaussianPower j) = slope (gaussianPower k) → j = k) ∧
      slope (gaussianPower 3) = some 1 ∧ slope (gaussianPower 12) = some 0 := by
  decide

private def negativeSign (t : ℕ) : Bool := t % 4 == 0 || t % 4 == 1

theorem first_level_order_counts :
    Fintype.card {t : Fin 11 // negativeSign (t.val + 1) = true} = 5 ∧
    (∑ t : Fin 11, if t.val + 1 = 6 then 2 else if negativeSign (t.val + 1) then 1 else 0) =
      (7 : ℕ) := by
  decide

private def d : ℤ := 634865
private def scaledNumerator : Fin 2 → ℤ := ![8886988, 13852085]
private def scaledDenominator : Fin 2 → ℤ := ![616005, 2769844]
private def triangleRoot : Fin 2 → ℤ := ![26033795658, 105511316742]
private def firstClass : Fin 2 → ℤ := ![679, 1]
private def secondClass : Fin 2 → ℤ := ![1309, 485]
private def firstRoot : Fin 2 → ℤ := ![71544330, 4935440510]
private def secondRoot : Fin 2 → ℤ := ![53283555, 245492478]

theorem quadratic_companion_points (i : Fin 2) :
    let a := scaledNumerator i
    let b := scaledDenominator i
    0 < b ∧ a * b * (a - b) * (a + b) = d * triangleRoot i ^ 2 ∧
      d * a * b = firstClass i * firstRoot i ^ 2 ∧
      d * (a + b) * b = secondClass i * secondRoot i ^ 2 := by
  fin_cases i <;> decide

private def decodeRows {n m : ℕ} (rows : Fin n → ℕ) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i j => if (rows i).testBit j.val then 1 else 0

private def squareClassRows : Matrix (Fin 4) (Fin 14) (ZMod 2) :=
  decodeRows ![3620, 4352, 8000, 8126]

theorem quadratic_companion_square_class_rank : squareClassRows.rank = 4 := by
  let minor := squareClassRows.submatrix id (![1, 2, 6, 8] : Fin 4 → Fin 14)
  let inverse : Matrix (Fin 4) (Fin 4) (ZMod 2) := decodeRows ![11, 1, 6, 2]
  have inverse_times_minor : inverse * minor = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have lower : 4 ≤ minor.rank := by
    simpa [inverse_times_minor, Matrix.rank_one] using Matrix.rank_mul_le_right inverse minor
  exact le_antisymm (Matrix.rank_le_height _)
    (lower.trans (squareClassRows.rank_submatrix_le _ _))

private def primes : Fin 5 → ℕ := ![5, 7, 11, 17, 97]

private def residueBit (a : ℤ) (p : ℕ) : ZMod 2 :=
  if ((a % (p : ℤ)) ^ ((p - 1) / 2)) % (p : ℤ) = 1 then 0 else 1

theorem quadratic_companion_factorization :
    d = ∏ i : Fin 5, (primes i : ℤ) ∧
      (∀ i, (primes i).Prime) ∧ Function.Injective primes ∧ d % 8 = 1 := by
  decide

private def legendreBlock (i j : Fin 5) : ZMod 2 :=
  if i = j then ∑ k : Fin 5, if k = i then 0 else residueBit (primes k) (primes i)
  else residueBit (primes j) (primes i)

private def topRow (i : Fin 5) : Fin 10 := ⟨2 * i.val, by omega⟩
private def bottomRow (i : Fin 5) : Fin 10 := ⟨2 * i.val + 1, by omega⟩

private def monsky : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
  decodeRows ![58, 833, 25, 864, 138, 452, 23, 736, 27, 864]

theorem quadratic_companion_monsky_entries (i j : Fin 5) :
    let dTwo := if i = j then residueBit 2 (primes i) else 0
    let dNegTwo := if i = j then residueBit (-2) (primes i) else 0
    monsky (topRow i) (j.castAdd 5) = legendreBlock i j + dNegTwo ∧
      monsky (topRow i) (Fin.natAdd 5 j) = dTwo ∧
      monsky (bottomRow i) (j.castAdd 5) = dTwo ∧
      monsky (bottomRow i) (Fin.natAdd 5 j) = legendreBlock i j + dTwo := by
  revert i j
  decide

theorem quadratic_companion_monsky_rank : monsky.rank = 8 := by
  let indices : Fin 8 → Fin 10 := Fin.castAdd 2
  let minor := monsky.submatrix indices indices
  let inverse : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
    decodeRows ![118, 15, 220, 151, 229, 124, 116, 136]
  let expansion : Matrix (Fin 10) (Fin 8) (ZMod 2) :=
    decodeRows ![1, 2, 4, 8, 16, 32, 64, 128, 11, 8]
  have inverse_times_minor : inverse * minor = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have lower : 8 ≤ minor.rank := by
    simpa [inverse_times_minor, Matrix.rank_one] using Matrix.rank_mul_le_right inverse minor
  have expand : expansion * monsky.submatrix indices id = monsky := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine le_antisymm ?_ (lower.trans (monsky.rank_submatrix_le _ _))
  rw [← expand]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

namespace Local

private def inertiaOrbit (x : ZMod 12) : Finset (ZMod 12) :=
  {x, x + 6, 1 - x, 7 - x}

private def decompositionOrbit (x : ZMod 12) : Finset (ZMod 12) :=
  Finset.univ.filter fun y =>
    ∃ j : Fin 4, y = x + 3 * (j.val : ZMod 12) ∨ y = 1 - x + 3 * (j.val : ZMod 12)

theorem dyadic_orbit_sizes :
    (∀ x : ZMod 12, (inertiaOrbit x).card = 4) ∧
      (decompositionOrbit 0).card = 8 ∧ (decompositionOrbit 2).card = 4 ∧
      (Finset.univ.filter fun x : ZMod 12 => -x = x).card = 2 := by
  decide

theorem odd_frobenius_residues :
    slope (-1, 2) = slope (gaussianPower 10) ∧
      slope (1, 4) = slope (gaussianPower 11) ∧
      slope (9, 4) = slope (gaussianPower 10) ∧
      (11 ^ 3 : ZMod 7) = 1 ∧ (11 : ZMod 3) = -1 ∧ (11 ^ 9 : ZMod 19) = 1 := by
  decide

theorem finite_factor_arithmetic :
    2 + 7 + 1 + 2 = (12 : ℕ) ∧
      (60 : ℚ) = 2 * 18 + (1 + 2) * 8 ∧
      (2 : ℚ) ^ 24 * (2 * 4) * 8 / (2 ^ 5 * 2 ^ 9 * 4 ^ 2) = 2 ^ 12 ∧
      Nat.gcd ((3 + 1) ^ 2) (19 + 1) = 4 ∧
      12 ^ 4 / (2 ^ 4 * 3) = (432 : ℕ) := by
  exact ⟨by decide, by norm_num, by norm_num, by decide, by decide⟩

private def localBits (a p : ℤ) : ℕ :=
  let divisible := a % p = 0
  let unit := if divisible then a / p else a
  (if divisible then 1 else 0) +
    (if ((unit % p) ^ ((p.toNat - 1) / 2)) % p = 1 then 0 else 2)

private def pairBits (a b p : ℤ) : ℕ := localBits a p + 4 * localBits b p

private def localMask (a b : ℤ) : ℕ :=
  pairBits a b 5 + 16 * pairBits a b 17 + 256 * pairBits a b 97

private def localClasses : Fin 6 → ℤ × ℤ :=
  ![(-1, 119), (-85, 70), (-1, 35), (35, 238), (-1, 57715), (57715, 115430)]

private def localRows : Fin 6 → ℕ := ![192, 55, 12, 203, 3276, 4087]

theorem local_square_class_rows (i : Fin 6) :
    localMask (localClasses i).1 (localClasses i).2 = localRows i := by
  fin_cases i <;> decide

theorem local_square_class_rank :
    (decodeRows (m := 12) localRows).rank = 6 := by
  let matrix := decodeRows (m := 12) localRows
  let minor := matrix.submatrix id (![0, 2, 4, 6, 8, 10] : Fin 6 → Fin 12)
  let inverse : Matrix (Fin 6) (Fin 6) (ZMod 2) := decodeRows ![9, 4, 15, 1, 54, 21]
  have inverse_times_minor : inverse * minor = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have lower : 6 ≤ minor.rank := by
    simpa [inverse_times_minor, Matrix.rank_one] using Matrix.rank_mul_le_right inverse minor
  exact le_antisymm (Matrix.rank_le_height _) (lower.trans (matrix.rank_submatrix_le _ _))

private def double (point : Option (ZMod 11 × ZMod 11)) : Option (ZMod 11 × ZMod 11) :=
  match point with
  | none => none
  | some (x, y) =>
      if y = 0 then none else
        let tangent := (3 * x ^ 2 - 57715 ^ 2) * (2 * y) ^ 9
        let nextX := tangent ^ 2 - 2 * x
        some (nextX, tangent * (x - nextX) - y)

theorem reductions_multiplied_by_four :
    double (double (some (6, 7))) = some (3, 2) ∧
      double (double (some (3, 2))) = some (3, 2) ∧
      double (double (some (2, 0))) = none ∧
      double (double (some (10, 5))) = some (3, 9) ∧
      double (some (3, 2)) = some (3, 9) := by
  decide

end Local

namespace QuadraticLayer

private def squareClasses : Fin 8 → ℤ × ℤ :=
  ![(-1, 119), (-85, 70), (-1, 35), (35, 238), (679, 1309), (1, 485),
    (-1, 57715), (57715, 115430)]

private def classPrimes : Fin 5 → ℤ := ![2, 5, 7, 17, 97]

private def classMask (a : ℤ) : ℕ :=
  (if a < 0 then 1 else 0) +
    ∑ j : Fin 5, if a % classPrimes j = 0 then 2 ^ (j.val + 1) else 0

private def rows : Fin 8 → ℕ := ![1537, 917, 769, 1676, 1576, 2304, 3841, 4028]

theorem square_class_encodings (i : Fin 8) :
    classMask (squareClasses i).1 + 64 * classMask (squareClasses i).2 = rows i := by
  fin_cases i <;> decide

private def combinedMask (b : Fin 256) : ℕ :=
  (List.ofFn fun i : Fin 8 => if b.val.testBit i.val then rows i else 0).foldl Nat.xor 0

set_option maxRecDepth 2048 in
theorem quadratic_kummer_kernel :
    ∀ b : Fin 256, combinedMask b = 0 ↔ b = 0 ∨ b = 97 ∨ b = 182 ∨ b = 215 := by
  decide

theorem dyadic_translation {R : Type*} [CommRing R] (x y π : R) :
    (y + x + π) ^ 2 - ((1 + x + π) ^ 3 - (1 + x + π)) =
      y ^ 2 + 2 * x * y + 2 * π * y -
        (x ^ 3 + (3 * π + 2) * x ^ 2 + (3 * π ^ 2 + 4 * π + 2) * x +
          (π ^ 3 + 2 * π ^ 2 + 2 * π)) := by
  ring

theorem dyadic_coefficient_factors {R : Type*} [CommRing R] (π : R)
    (h : π ^ 2 - 6 * π - 2 = 0) :
    3 * π ^ 2 + 4 * π + 2 = 2 * π * (2 * π - 1) ∧
      π ^ 3 + 2 * π ^ 2 + 2 * π = 2 * π ^ 2 * (π - 2) := by
  constructor
  · linear_combination -h
  · linear_combination -π * h

theorem dyadic_residue_polynomials :
    (∀ x : ZMod 2, x ^ 3 + x = x * (x + 1) ^ 2) ∧
      (∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0) := by
  decide

theorem relative_factors :
    (2 ^ 10 : ℚ) / (2 ^ 5 * 2 ^ 7) = 1 / 4 ∧
      (2 ^ 6 : ℚ) / 4 ^ 2 = 4 := by
  norm_num

end QuadraticLayer

end BSD.CongruentCartan57715

#print axioms BSD.CongruentCartan57715.oriented_generator
#print axioms BSD.CongruentCartan57715.first_level_order_counts
#print axioms BSD.CongruentCartan57715.quadratic_companion_points
#print axioms BSD.CongruentCartan57715.quadratic_companion_square_class_rank
#print axioms BSD.CongruentCartan57715.quadratic_companion_factorization
#print axioms BSD.CongruentCartan57715.quadratic_companion_monsky_entries
#print axioms BSD.CongruentCartan57715.quadratic_companion_monsky_rank
#print axioms BSD.CongruentCartan57715.Local.dyadic_orbit_sizes
#print axioms BSD.CongruentCartan57715.Local.odd_frobenius_residues
#print axioms BSD.CongruentCartan57715.Local.finite_factor_arithmetic
#print axioms BSD.CongruentCartan57715.Local.local_square_class_rows
#print axioms BSD.CongruentCartan57715.Local.local_square_class_rank
#print axioms BSD.CongruentCartan57715.Local.reductions_multiplied_by_four
#print axioms BSD.CongruentCartan57715.QuadraticLayer.square_class_encodings
#print axioms BSD.CongruentCartan57715.QuadraticLayer.quadratic_kummer_kernel
#print axioms BSD.CongruentCartan57715.QuadraticLayer.dyadic_translation
#print axioms BSD.CongruentCartan57715.QuadraticLayer.dyadic_coefficient_factors
#print axioms BSD.CongruentCartan57715.QuadraticLayer.dyadic_residue_polynomials
#print axioms BSD.CongruentCartan57715.QuadraticLayer.relative_factors
