import Mathlib

/-! Finite data for the 2-descent of the congruent-number curve at 57715. -/

namespace BSD.CongruentRankFour57715

private def d : ℤ := 57715
private def pointX : Fin 4 → ℤ := ![-56644, -37485, -19600, 91035]
private def pointY : Fin 4 → ℤ := ![2633946, 8496600, 7599900, 21241500]
private def firstClass : Fin 4 → ℤ := ![-1, -85, -1, 35]
private def secondClass : Fin 4 → ℤ := ![119, 70, 35, 238]
private def firstSquareRoot : Fin 4 → ℤ := ![238, 21, 140, 51]
private def secondSquareRoot : Fin 4 → ℤ := ![3, 17, 33, 25]

theorem point_equations_and_square_classes (i : Fin 4) :
    pointY i ^ 2 = pointX i * (pointX i ^ 2 - d ^ 2) ∧
    pointX i = firstClass i * firstSquareRoot i ^ 2 ∧
    pointX i + d = secondClass i * secondSquareRoot i ^ 2 := by
  fin_cases i <;> decide

private def coordinateDifferenceGcd (i j : Fin 4) : ℕ :=
  Nat.gcd (pointX i - pointX j).natAbs (pointY i - pointY j).natAbs

theorem point_collision_divisors :
    coordinateDifferenceGcd 0 1 = 7 ^ 2 * 17 * 23 ∧
    coordinateDifferenceGcd 0 2 = 2 * 3 * 7 ^ 3 ∧
    coordinateDifferenceGcd 0 3 = 7 * 17 ^ 2 * 73 ∧
    coordinateDifferenceGcd 1 2 = 5 * 7 ^ 2 ∧
    coordinateDifferenceGcd 1 3 = 2 ^ 2 * 3 ^ 2 * 5 * 7 * 17 ∧
    coordinateDifferenceGcd 2 3 = 5 * 7 * 29 := by
  decide

private def primes : Fin 4 → ℕ := ![5, 7, 17, 97]
private def residueBit (a : ℤ) (p : ℕ) : ZMod 2 :=
  if ((a % (p : ℤ)) ^ ((p - 1) / 2)) % (p : ℤ) = 1 then 0 else 1

theorem factorization_and_residues :
    d = (primes 0 : ℤ) * primes 1 * primes 2 * primes 3 ∧
    (∀ i, (primes i).Prime) ∧
    (∀ i j : Fin 4, i ≠ j → residueBit (primes j) (primes i) = 1) ∧
    (∀ i : Fin 4, residueBit 2 (primes i) = (![1, 0, 0, 0] : Fin 4 → ZMod 2) i) ∧
    (∀ i : Fin 4, residueBit (-2) (primes i) = (![1, 1, 0, 0] : Fin 4 → ZMod 2) i) := by
  decide

def monskyMatrix : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0, 1, 1, 1, 1, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 1, 1, 1;
     0, 0, 0, 0, 1, 0, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1]

private def monskyIndices : Fin 4 → Fin 8 := ![0, 1, 4, 5]
private def monskyMinorInverse : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 1, 0, 1; 1, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 1]
private def monskyRowExpansion : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 0, 0; 0, 1, 0, 0;
     0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 1, 0; 1, 1, 1, 0]

theorem monsky_rank : monskyMatrix.rank = 4 := by
  let Q := monskyMatrix.submatrix monskyIndices monskyIndices
  have hminor : monskyMinorInverse * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hlower : 4 ≤ Q.rank := by
    have h := Matrix.rank_mul_le_right monskyMinorInverse Q
    simpa [hminor, Matrix.rank_one] using h
  have hexpand : monskyRowExpansion * monskyMatrix.submatrix monskyIndices id = monskyMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine le_antisymm ?_ (hlower.trans (monskyMatrix.rank_submatrix_le _ _))
  rw [← hexpand]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Rows encode the four points and the two torsion pairs `(-1,d)`, `(d,2d)`.
For each coordinate the bit order is sign, 2, 5, 7, 17, 97. -/
def squareClassRows : Matrix (Fin 6) (Fin 12) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0;
     1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]

private def squareClassColumns : Fin 6 → Fin 12 := ![0, 2, 3, 4, 8, 10]
private def squareClassMinorInverse : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0;
     1, 1, 1, 1, 1, 1;
     1, 1, 0, 0, 0, 1;
     1, 0, 0, 1, 1, 1;
     1, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 1, 0]

theorem square_class_rank : squareClassRows.rank = 6 := by
  let Q := squareClassRows.submatrix id squareClassColumns
  have hminor : squareClassMinorInverse * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hlower : 6 ≤ Q.rank := by
    have h := Matrix.rank_mul_le_right squareClassMinorInverse Q
    simpa [hminor, Matrix.rank_one] using h
  exact le_antisymm (Matrix.rank_le_height _) (hlower.trans (squareClassRows.rank_submatrix_le _ _))

namespace HeegnerCompanion

private def disc : ℤ := -4825799
private def twistParameter : ℤ := 278520989285
private def twistPrimes : Fin 8 → ℕ := ![5, 7, 17, 97, 11, 37, 71, 167]
private def splitPrimes : Fin 6 → ℤ := ![5, 7, 17, 97, 13, 29]
private def splitRoots : Fin 6 → ℤ := ![1, 1, 5, 40, 3, 2]

set_option maxRecDepth 4096 in
theorem twist_and_splitting_data :
    twistParameter = d * (-disc) ∧
    twistParameter = ∏ j : Fin 8, (twistPrimes j : ℤ) ∧
    (∀ j : Fin 8, (twistPrimes j).Prime) ∧ Function.Injective twistPrimes ∧
    disc % 8 = 1 ∧ twistParameter % 8 = 5 ∧
    (∀ j : Fin 6, (splitRoots j ^ 2 - disc) % splitPrimes j = 0) := by
  decide

theorem twist_point_equation :
    (1009549365097183350 : ℤ)^2 = 1032045374140 * (1032045374140^2 - twistParameter^2) ∧
    (2516 : ℤ) * 679 * (2516 - 679) * (2516 + 679) = twistParameter * 6^2 ∧
    (4 * (2 * 2516) : ℕ) < 12^4 := by
  decide

private def decodeRows {n m : ℕ} (rows : Fin n → ℕ) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i j => if (rows i).testBit j.val then 1 else 0

private def twistMonsky : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  decodeRows ![430, 143, 255, 111, 4246, 8365, 94, 229,
    44545, 36096, 65280, 28416, 34320, 44320, 7680, 25856]

private def legendreBlock (i j : Fin 8) : ZMod 2 :=
  if i = j then ∑ k : Fin 8, if k = i then 0 else residueBit (twistPrimes k) (twistPrimes i)
  else residueBit (twistPrimes j) (twistPrimes i)

theorem twist_monsky_entries (i j : Fin 8) :
    let dTwo := if i = j then residueBit 2 (twistPrimes i) else 0
    let dNegTwo := if i = j then residueBit (-2) (twistPrimes i) else 0
    twistMonsky (i.castAdd 8) (j.castAdd 8) = legendreBlock i j + dNegTwo ∧
    twistMonsky (i.castAdd 8) (Fin.natAdd 8 j) = dTwo ∧
    twistMonsky (Fin.natAdd 8 i) (j.castAdd 8) = dTwo ∧
    twistMonsky (Fin.natAdd 8 i) (Fin.natAdd 8 j) = legendreBlock i j + dTwo := by
  revert i j
  decide

private def pivotRows : Fin 15 → Fin 16 := ![1, 0, 5, 4, 2, 3, 8, 6, 7, 10, 9, 12, 11, 13, 14]
private def minorInverse : Matrix (Fin 15) (Fin 15) (ZMod 2) :=
  decodeRows ![14108, 9221, 13885, 21493, 30432, 16732, 14253, 30416, 30275, 8259,
    24227, 11488, 4608, 25948, 20767]
private def rowExpansion : Matrix (Fin 16) (Fin 15) (ZMod 2) :=
  decodeRows ![2, 1, 16, 32, 8, 4, 128, 256, 64, 1024, 512, 4096, 2048, 8192, 16384, 7331]

set_option maxHeartbeats 1800000 in
theorem twist_monsky_rank : twistMonsky.rank = 15 := by
  let minor := twistMonsky.submatrix pivotRows Fin.castSucc
  have hminor : minorInverse * minor = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hlower : 15 ≤ minor.rank := by
    simpa [hminor, Matrix.rank_one] using Matrix.rank_mul_le_right minorInverse minor
  have hexpand : rowExpansion * twistMonsky.submatrix pivotRows id = twistMonsky := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine le_antisymm ?_ (hlower.trans (twistMonsky.rank_submatrix_le _ _))
  rw [← hexpand]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end HeegnerCompanion

end BSD.CongruentRankFour57715

#print axioms BSD.CongruentRankFour57715.point_equations_and_square_classes
#print axioms BSD.CongruentRankFour57715.point_collision_divisors
#print axioms BSD.CongruentRankFour57715.factorization_and_residues
#print axioms BSD.CongruentRankFour57715.monsky_rank
#print axioms BSD.CongruentRankFour57715.square_class_rank
#print axioms BSD.CongruentRankFour57715.HeegnerCompanion.twist_and_splitting_data
#print axioms BSD.CongruentRankFour57715.HeegnerCompanion.twist_point_equation
#print axioms BSD.CongruentRankFour57715.HeegnerCompanion.twist_monsky_entries
#print axioms BSD.CongruentRankFour57715.HeegnerCompanion.twist_monsky_rank
