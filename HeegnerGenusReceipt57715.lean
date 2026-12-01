import Mathlib

namespace BSD.HeegnerGenusReceipt57715

private def cosetMoments : List (List (ZMod 13 × ZMod 13)) := [
 [(5, 9), (2, 5), (8, 3), (11, 4)],
 [(9, 5), (5, 7), (5, 1), (8, 12)],
 [(4, 6), (6, 8), (1, 0), (1, 0)],
 [(10, 1), (0, 4), (1, 5), (4, 8)],
 [(2, 2), (2, 6), (9, 11), (2, 11)],
 [(10, 1), (4, 10), (1, 3), (8, 5)],
 [(2, 11), (5, 12), (3, 5), (4, 3)],
 [(12, 1), (3, 11), (5, 5), (10, 12)],
 [(5, 10), (12, 9), (10, 6), (12, 10)],
 [(4, 7), (8, 0), (10, 10), (11, 10)],
 [(8, 10), (2, 6), (12, 3), (8, 10)],
 [(4, 11), (8, 12), (10, 5), (0, 0)],
 [(5, 4), (9, 6), (7, 1), (9, 3)],
 [(3, 1), (9, 0), (1, 4), (1, 6)],
 [(7, 0), (9, 11), (10, 4), (12, 8)],
 [(4, 6), (8, 4), (5, 0), (10, 1)],
 [(3, 1), (11, 12), (6, 2), (5, 11)],
 [(9, 6), (3, 10), (11, 0), (8, 3)],
 [(6, 1), (7, 5), (9, 12), (5, 6)],
 [(9, 8), (7, 9), (1, 6), (9, 7)],
 [(4, 12), (4, 9), (11, 3), (6, 5)],
 [(12, 12), (0, 1), (11, 10), (10, 1)],
 [(7, 9), (9, 8), (1, 1), (10, 1)],
 [(9, 7), (9, 2), (12, 2), (12, 7)],
 [(4, 2), (6, 6), (1, 11), (12, 8)],
 [(4, 1), (10, 6), (12, 6), (2, 9)],
 [(3, 12), (8, 3), (3, 3), (4, 10)],
 [(10, 12), (5, 0), (12, 3), (3, 0)],
 [(8, 1), (8, 6), (8, 4), (8, 10)],
 [(7, 10), (8, 10), (7, 6), (2, 0)],
 [(7, 4), (9, 9), (1, 4), (7, 7)],
 [(10, 12), (9, 7), (9, 12), (8, 5)],
 [(0, 5), (1, 9), (5, 2), (7, 2)],
 [(6, 12), (1, 8), (8, 1), (2, 9)],
 [(3, 12), (6, 2), (3, 9), (7, 8)],
 [(8, 3), (0, 10), (3, 4), (1, 3)],
 [(7, 3), (10, 1), (3, 11), (8, 9)],
 [(0, 8), (12, 11), (9, 10), (10, 9)],
 [(5, 3), (12, 0), (10, 2), (2, 9)],
 [(4, 7), (6, 9), (9, 0), (1, 10)],
 [(8, 12), (7, 9), (10, 5), (0, 9)]
]

private def sumMoment (rows : List (List (ZMod 13 × ZMod 13)))
    (k : ℕ) : ZMod 13 × ZMod 13 :=
  rows.foldl (fun s row =>
    let t := row[k]?.getD (0, 0)
    (s.1 + t.1, s.2 + t.2)) (0, 0)

private def total := sumMoment cosetMoments

theorem trace_receipt :
    cosetMoments.length = 41 ∧ total 0 = (0, 0) ∧ total 1 = (0, 0) ∧
    total 2 = (0, 0) ∧ total 3 = (0, 1) := by
  decide

local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

private def model : WeierstrassCurve.Affine (ZMod 103) :=
  ⟨0, 0, 0, -1, 0⟩

private def cubic : model.Point :=
  .some 14 84 (by
    rw [model.nonsingular_iff', model.equation_iff]
    decide)

theorem cubic_residue_nonzero : cubic ≠ 0 := by
  decide

theorem cubic_residue_killed_by_13 : (13 : ℕ) • cubic = 0 := by
  decide +kernel

/-- The additional quaternion seeds have the required CM discriminant. -/
theorem additional_detector_discriminants :
    (864 : ℤ)^2 + 883 * (33^2 + 22^2) = 2135455 ∧
      (1461 : ℤ)^2 + 467 * (1^2 + 1^2) = 2135455 ∧
      (113 : ℤ)^2 + 13103 * (9^2 + 9^2) = 2135455 := by decide

/-- The horizontal choices cover the 41 cosets at the new detector primes. -/
theorem additional_detector_path_covers :
    (∀ j : ZMod 41, ∃ a b c d : Fin 3,
      j = (a.val : ZMod 41) + 33 * ((b.val : ZMod 41) - 1) +
        2 * ((c.val : ZMod 41) - 1) + 13 * ((d.val : ZMod 41) - 1)) ∧
    (∀ j : ZMod 41, ∃ (a : Fin 7) (b c : Fin 3),
      j = (a.val : ZMod 41) + 26 * ((b.val : ZMod 41) - 1) +
        33 * ((c.val : ZMod 41) - 1)) ∧
    (∀ j : ZMod 41, ∃ (a : Fin 4) (b c d : Fin 3),
      j = (a.val : ZMod 41) + 10 * ((b.val : ZMod 41) - 1) +
        30 * ((c.val : ZMod 41) - 1) + 36 * ((d.val : ZMod 41) - 1)) := by
  decide

/-- Reduction of monomial exponents in a binomial extension, also when
Frobenius permutes the monomial basis. -/
theorem binomial_extension_power {R : Type*} [Monoid R] (u η : R) (d k : ℕ)
    (relation : u ^ d = η) : u ^ k = η ^ (k / d) * u ^ (k % d) := by
  rw [← relation, ← pow_mul, ← pow_add, Nat.div_add_mod]

private def cosetMoments883 : List (List (ZMod 13 × ZMod 13)) := [
 [(4, 3), (6, 9), (1, 7), (0, 2)],
 [(0, 1), (9, 7), (0, 9), (6, 8)],
 [(10, 1), (1, 10), (9, 2), (10, 4)],
 [(12, 5), (2, 2), (12, 3), (5, 8)],
 [(12, 12), (11, 1), (1, 8), (5, 2)],
 [(3, 8), (10, 8), (7, 4), (4, 2)],
 [(11, 9), (4, 11), (1, 11), (11, 4)],
 [(11, 5), (7, 6), (2, 0), (2, 3)],
 [(6, 11), (6, 7), (2, 9), (11, 6)],
 [(3, 8), (3, 8), (12, 1), (2, 6)],
 [(11, 7), (9, 0), (9, 7), (6, 10)],
 [(5, 0), (3, 4), (2, 8), (12, 2)],
 [(2, 5), (10, 8), (12, 7), (2, 8)],
 [(6, 6), (10, 12), (7, 0), (4, 10)],
 [(7, 3), (9, 7), (9, 11), (0, 2)],
 [(3, 4), (5, 8), (2, 2), (12, 0)],
 [(10, 8), (5, 4), (3, 0), (7, 7)],
 [(7, 4), (3, 4), (2, 10), (3, 0)],
 [(2, 9), (7, 9), (5, 4), (6, 10)],
 [(6, 3), (5, 4), (1, 7), (3, 7)],
 [(0, 9), (11, 10), (6, 2), (10, 10)],
 [(3, 6), (1, 2), (9, 0), (9, 3)],
 [(1, 1), (5, 8), (7, 5), (4, 6)],
 [(1, 5), (10, 12), (4, 12), (5, 1)],
 [(12, 1), (10, 0), (0, 3), (11, 3)],
 [(10, 4), (7, 11), (1, 6), (2, 3)],
 [(0, 1), (9, 1), (11, 1), (0, 7)],
 [(12, 2), (7, 6), (7, 3), (9, 4)],
 [(2, 7), (12, 4), (6, 8), (6, 8)],
 [(6, 4), (12, 2), (5, 3), (0, 5)],
 [(1, 12), (6, 4), (0, 12), (0, 8)],
 [(10, 6), (3, 7), (5, 11), (3, 5)],
 [(8, 0), (2, 9), (9, 6), (4, 1)],
 [(7, 10), (10, 4), (0, 6), (8, 9)],
 [(1, 2), (2, 10), (5, 4), (1, 0)],
 [(6, 10), (6, 11), (4, 11), (8, 9)],
 [(10, 8), (12, 4), (5, 3), (4, 3)],
 [(7, 11), (10, 3), (2, 8), (10, 10)],
 [(9, 3), (0, 2), (7, 2), (0, 6)],
 [(3, 1), (12, 11), (4, 12), (2, 10)],
 [(7, 6), (1, 10), (12, 6), (5, 9)]
]

theorem detector883_trace_receipt :
    cosetMoments883.length = 41 ∧ sumMoment cosetMoments883 0 = (0, 0) ∧
      sumMoment cosetMoments883 1 = (0, 0) ∧ sumMoment cosetMoments883 2 = (0, 0) ∧
      sumMoment cosetMoments883 3 = (4, 0) := by decide

local instance : Fact (Nat.Prime 883) := ⟨by norm_num⟩

private def source883 : WeierstrassCurve.Affine (ZMod 883) :=
  ⟨0, 0, 0, -1, 0⟩

private def target883 : WeierstrassCurve.Affine (ZMod 883) :=
  ⟨0, 0, 0, -(57715 : ZMod 883)^2, 0⟩

private def cubic883 : source883.Point :=
  .some 219 614 (by
    rw [source883.nonsingular_iff', source883.equation_iff]
    decide)

private def firstMomentBasis883 : source883.Point :=
  .some 735 551 (by
    rw [source883.nonsingular_iff', source883.equation_iff]
    decide)

private def generator883 : target883.Point :=
  .some 60 318 (by
    rw [target883.nonsingular_iff', target883.equation_iff]
    decide)

private def transported883 : target883.Point :=
  .some 560 452 (by
    rw [target883.nonsingular_iff', target883.equation_iff]
    decide)

theorem detector883_reduction_arithmetic :
    (4 : ℕ) • firstMomentBasis883 = cubic883 ∧
      (13 : ℕ) • cubic883 = 0 ∧ (13 : ℕ) • generator883 = 0 ∧
      (6 : ℕ) • generator883 = transported883 ∧
      (423 : ZMod 883)^2 = -57715 ∧ (423 : ZMod 883)^2 * 219 = 560 ∧
      (423 : ZMod 883)^3 * 614 = 452 := by
  decide +kernel

theorem detector883_excludes_kato :
    (-4 : ZMod 13) * 6 = 2 ∧
      (1 * 8 + 9 * 9 + 1 * 5 + 9 * 12 : ZMod 13) = 7 ∧
      (∀ u : ZMod 13, 7 * u^3 ≠ 2 ∧ 7 * u^3 ≠ -2) := by decide

private def cosetMoments467 : List (List (ZMod 13 × ZMod 13)) := [
 [(12, 11), (5, 3), (4, 9), (5, 4)],
 [(7, 7), (8, 6), (3, 1), (9, 5)],
 [(11, 8), (1, 8), (8, 1), (1, 12)],
 [(3, 10), (1, 3), (7, 8), (6, 7)],
 [(2, 0), (4, 5), (6, 1), (4, 7)],
 [(5, 7), (3, 6), (11, 3), (1, 8)],
 [(11, 5), (4, 2), (6, 1), (4, 2)],
 [(3, 4), (8, 2), (12, 3), (3, 3)],
 [(4, 12), (10, 2), (4, 4), (5, 3)],
 [(12, 2), (4, 11), (9, 12), (10, 3)],
 [(1, 4), (7, 5), (6, 5), (6, 9)],
 [(11, 12), (8, 4), (2, 0), (7, 7)],
 [(7, 6), (7, 4), (8, 1), (1, 6)],
 [(7, 11), (5, 9), (12, 11), (5, 7)],
 [(7, 9), (3, 4), (0, 11), (0, 6)],
 [(10, 5), (9, 9), (12, 5), (4, 3)],
 [(7, 9), (5, 0), (0, 3), (9, 1)],
 [(9, 7), (12, 4), (12, 10), (2, 12)],
 [(10, 0), (10, 11), (0, 10), (8, 5)],
 [(3, 3), (11, 2), (9, 6), (4, 12)],
 [(0, 12), (10, 12), (0, 1), (1, 5)],
 [(7, 4), (12, 7), (7, 12), (6, 12)],
 [(10, 0), (4, 11), (4, 10), (2, 5)],
 [(2, 10), (0, 4), (12, 9), (3, 1)],
 [(0, 1), (3, 3), (9, 2), (8, 4)],
 [(5, 6), (12, 12), (7, 11), (2, 5)],
 [(9, 6), (11, 2), (4, 12), (9, 2)],
 [(1, 9), (10, 2), (4, 12), (2, 11)],
 [(8, 4), (1, 6), (1, 12), (7, 1)],
 [(2, 3), (8, 3), (11, 8), (3, 7)],
 [(10, 8), (5, 2), (6, 5), (7, 0)],
 [(5, 6), (4, 4), (6, 12), (6, 5)],
 [(5, 7), (8, 1), (1, 2), (9, 8)],
 [(7, 4), (10, 3), (1, 8), (4, 11)],
 [(3, 9), (4, 12), (6, 5), (9, 0)],
 [(11, 1), (10, 8), (5, 5), (4, 10)],
 [(7, 12), (10, 6), (1, 9), (10, 11)],
 [(8, 9), (5, 3), (7, 8), (11, 5)],
 [(7, 2), (10, 4), (0, 2), (6, 7)],
 [(4, 1), (6, 6), (11, 8), (2, 5)],
 [(7, 1), (5, 10), (0, 2), (3, 2)]
]

theorem detector467_trace_receipt :
    cosetMoments467.length = 41 ∧ sumMoment cosetMoments467 0 = (0, 0) ∧
      sumMoment cosetMoments467 1 = (0, 0) ∧ sumMoment cosetMoments467 2 = (0, 0) ∧
      sumMoment cosetMoments467 3 = (0, 5) := by decide

local instance : Fact (Nat.Prime 467) := ⟨by norm_num⟩

private def source467 : WeierstrassCurve.Affine (ZMod 467) :=
  ⟨0, 0, 0, -1, 0⟩

private def target467 : WeierstrassCurve.Affine (ZMod 467) :=
  ⟨0, 0, 0, -(57715 : ZMod 467)^2, 0⟩

private def cubic467 : source467.Point :=
  .some 286 206 (by
    rw [source467.nonsingular_iff', source467.equation_iff]
    decide)

private def secondMomentBasis467 : source467.Point :=
  .some 63 165 (by
    rw [source467.nonsingular_iff', source467.equation_iff]
    decide)

private def generator467 : target467.Point :=
  .some 17 27 (by
    rw [target467.nonsingular_iff', target467.equation_iff]
    decide)

private def transported467 : target467.Point :=
  .some 92 229 (by
    rw [target467.nonsingular_iff', target467.equation_iff]
    decide)

theorem detector467_reduction_arithmetic :
    (5 : ℕ) • secondMomentBasis467 = cubic467 ∧
      (13 : ℕ) • cubic467 = 0 ∧ (13 : ℕ) • generator467 = 0 ∧
      (5 : ℕ) • generator467 = transported467 ∧
      (100 : ZMod 467)^2 = -57715 ∧ (100 : ZMod 467)^2 * 286 = 92 ∧
      (100 : ZMod 467)^3 * 206 = 229 ∧ (-4 : ZMod 13) * 5 = 6 := by
  decide +kernel

private def reductionRows : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![12, 7, 8, 4; 1, 9, 5, 2; 1, 9, 1, 9; 1, 0, 1, 12]

theorem reduction_rows_invertible : reductionRows.det = 5 := by
  rw [Matrix.det_apply]
  decide

private def residueCandidate (c d : ZMod 13) : Fin 4 → ZMod 13 :=
  ![12 + 4 * c + 7 * d, 1 + 10 * c + 3 * d, 4 + 4 * c + 12 * d, 3 + 8 * c + 5 * d]

/-- The candidate specialization for prescribed residues at 883 and 467,
with the reduction at 103 fixed to the chosen normalization. -/
theorem genus_residue_coordinates (c d : ZMod 13) :
    reductionRows.mulVec (residueCandidate c d) = ![0, 8, c, d] := by
  revert c d
  decide

private def residueHeights (c d : ZMod 13) : ZMod 13 × ZMod 13 :=
  let z := residueCandidate c d
  let height : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
    !![4, 4, 8, 10; 4, 9, 8, 11; 8, 8, 12, 12; 10, 11, 12, 8]
  ((![9, 8, 10, 11] : Fin 4 → ZMod 13) ⬝ᵥ z, z ⬝ᵥ height.mulVec z)

theorem genus_candidate_height_values :
    residueHeights 2 6 = (0, 0) ∧ residueHeights 2 (-6) = (2, 1) ∧
      residueHeights (-2) 6 = (12, 3) ∧ residueHeights (-2) (-6) = (1, 10) := by
  decide

private def cosetMoments13103 : List (List (ZMod 13 × ZMod 13)) := [
  [(2, 11), (5, 8), (12, 9), (11, 9)],
  [(3, 0), (4, 12), (8, 1), (10, 5)],
  [(10, 3), (9, 2), (12, 0), (1, 1)],
  [(3, 5), (10, 0), (2, 0), (0, 3)],
  [(0, 11), (12, 1), (1, 9), (11, 12)],
  [(8, 3), (11, 3), (12, 9), (1, 5)],
  [(3, 3), (6, 8), (12, 7), (9, 3)],
  [(2, 8), (4, 9), (5, 7), (0, 11)],
  [(0, 9), (10, 3), (9, 11), (2, 8)],
  [(11, 11), (7, 7), (2, 10), (12, 7)],
  [(2, 3), (10, 8), (6, 9), (3, 5)],
  [(9, 0), (7, 3), (0, 11), (8, 4)],
  [(10, 0), (7, 1), (7, 12), (10, 8)],
  [(1, 12), (10, 0), (3, 3), (10, 10)],
  [(9, 11), (4, 8), (8, 4), (4, 4)],
  [(12, 12), (11, 9), (12, 11), (12, 8)],
  [(6, 2), (8, 4), (11, 8), (4, 2)],
  [(6, 12), (12, 12), (3, 6), (12, 3)],
  [(0, 0), (2, 11), (7, 8), (8, 8)],
  [(10, 5), (0, 8), (1, 5), (0, 5)],
  [(4, 0), (0, 4), (4, 7), (1, 2)],
  [(4, 11), (0, 7), (1, 5), (10, 1)],
  [(0, 0), (2, 2), (2, 4), (9, 0)],
  [(4, 6), (9, 2), (2, 9), (9, 12)],
  [(9, 0), (4, 9), (5, 2), (4, 4)],
  [(3, 7), (7, 7), (7, 10), (6, 2)],
  [(7, 12), (5, 2), (6, 3), (11, 9)],
  [(11, 3), (12, 2), (11, 2), (1, 6)],
  [(0, 6), (8, 8), (2, 9), (12, 11)],
  [(9, 6), (0, 5), (2, 6), (7, 1)],
  [(1, 12), (10, 5), (6, 2), (2, 11)],
  [(5, 3), (6, 7), (10, 5), (0, 8)],
  [(10, 7), (10, 12), (2, 5), (12, 5)],
  [(7, 2), (1, 7), (6, 5), (2, 12)],
  [(11, 8), (6, 9), (11, 7), (3, 11)],
  [(4, 0), (3, 10), (3, 4), (12, 6)],
  [(3, 8), (11, 7), (9, 3), (3, 8)],
  [(0, 6), (8, 12), (8, 5), (3, 10)],
  [(12, 12), (11, 1), (2, 2), (11, 8)],
  [(0, 9), (10, 1), (10, 0), (7, 6)],
  [(10, 8), (1, 11), (5, 12), (1, 6)]
]

theorem detector13103_trace_receipt :
    cosetMoments13103.length = 41 ∧ sumMoment cosetMoments13103 0 = (0, 0) ∧
      sumMoment cosetMoments13103 1 = (0, 0) ∧ sumMoment cosetMoments13103 2 = (0, 0) ∧
      sumMoment cosetMoments13103 3 = (7, 0) := by decide

local instance : Fact (Nat.Prime 13103) := ⟨by norm_num⟩

private def source13103 : WeierstrassCurve.Affine (ZMod 13103) :=
  ⟨0, 0, 0, -1, 0⟩

private def target13103 : WeierstrassCurve.Affine (ZMod 13103) :=
  ⟨0, 0, 0, -(57715 : ZMod 13103)^2, 0⟩

private def cubic13103 : source13103.Point :=
  .some (x := 6473) (y := 2526) (by
    rw [source13103.nonsingular_iff', source13103.equation_iff]
    decide)

private def firstMomentBasis13103 : source13103.Point :=
  .some (x := 6264) (y := 1698) (by
    rw [source13103.nonsingular_iff', source13103.equation_iff]
    decide)

private def generator13103 : target13103.Point :=
  .some (x := 10994) (y := 2692) (by
    rw [target13103.nonsingular_iff', target13103.equation_iff]
    decide)

private def transported13103 : target13103.Point :=
  .some (x := 3541) (y := 9946) (by
    rw [target13103.nonsingular_iff', target13103.equation_iff]
    decide)

theorem detector13103_reduction_arithmetic :
    (7 : ℕ) • firstMomentBasis13103 = cubic13103 ∧
      (13 : ℕ) • cubic13103 = 0 ∧ (13 : ℕ) • generator13103 = 0 ∧
      (5 : ℕ) • generator13103 = transported13103 ∧
      (2311 : ZMod 13103)^2 = -57715 ∧ (2311 : ZMod 13103)^2 * 6473 = 3541 ∧
      (2311 : ZMod 13103)^3 * 2526 = 9946 ∧ (-4 : ZMod 13) * 5 = 6 := by
  decide +kernel

private def basisAt13103 : Fin 4 → target13103.Point :=
  ![.some (x := 8871) (y := 243) (by
      rw [target13103.nonsingular_iff', target13103.equation_iff]
      decide),
    .some (x := 1824) (y := 5856) (by
      rw [target13103.nonsingular_iff', target13103.equation_iff]
      decide),
    .some (x := 6606) (y := 160) (by
      rw [target13103.nonsingular_iff', target13103.equation_iff]
      decide),
    .some (x := 12417) (y := 1537) (by
      rw [target13103.nonsingular_iff', target13103.equation_iff]
      decide)]

private def logsAt13103 : Fin 4 → ℕ := ![1, 7, 6, 5]

theorem detector13103_projection_arithmetic (j : Fin 4) :
    (1008 : ℕ) • basisAt13103 j = logsAt13103 j • generator13103 := by
  fin_cases j <;> decide +kernel

private def fourthResidue (c d : ZMod 13) : ZMod 13 :=
  (![1, 7, 6, 5] : Fin 4 → ZMod 13) ⬝ᵥ residueCandidate c d

theorem detector13103_selects_genus_residue (c d : ZMod 13)
    (hc : c = 2 ∨ c = -2) (hd : d = 6 ∨ d = -6)
    (h : fourthResidue c d = 6 ∨ fourthResidue c d = -6) :
    residueCandidate c d = ![1, 2, 2, 9] ∧ residueHeights c d = (1, 10) := by
  revert c d
  decide

#print axioms trace_receipt
#print axioms cubic_residue_nonzero
#print axioms cubic_residue_killed_by_13
#print axioms additional_detector_discriminants
#print axioms additional_detector_path_covers
#print axioms binomial_extension_power
#print axioms detector883_trace_receipt
#print axioms detector883_reduction_arithmetic
#print axioms detector883_excludes_kato
#print axioms detector467_trace_receipt
#print axioms detector467_reduction_arithmetic
#print axioms reduction_rows_invertible
#print axioms genus_residue_coordinates
#print axioms genus_candidate_height_values
#print axioms detector13103_trace_receipt
#print axioms detector13103_reduction_arithmetic
#print axioms detector13103_projection_arithmetic
#print axioms detector13103_selects_genus_residue

end BSD.HeegnerGenusReceipt57715
