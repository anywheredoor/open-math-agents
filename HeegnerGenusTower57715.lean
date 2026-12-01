import Mathlib

open scoped BigOperators

namespace BSD.HeegnerGenusTower57715

private def companionBucket : Fin 13 → ℤ :=
  ![8, -8, -8, -32, 120, 56, -56, -120, 32, 8, 8, -8, 0]

private def companionJet (j : ℕ) : ZMod 13 :=
  ∑ t : Fin 13, (companionBucket t : ZMod 13) * (t.val.choose j : ZMod 13)

/-- The finite ordinary symbol calculation for the companion \(E_{37}\). -/
theorem companion_unit_linear_coefficient :
    companionJet 0 = 0 ∧ companionJet 1 = 5 ∧ (2 : ZMod 13)^2 * companionJet 1 = 7 := by
  decide

/-- In a rank-one family, a vector with a unit coordinate generates integral vectors
whose cross-multiplication identities vanish. -/
theorem primitive_rank_one {R ι : Type*} [CommRing R] {v w : ι → R}
    (i : ι) (u : Rˣ) (hv : v i = (u : R)) (minor : ∀ j : ι, v i * w j = w i * v j) :
    w = fun j => (w i * (u⁻¹ : Rˣ).val) * v j := by
  funext j
  calc
    w j = (u⁻¹ : Rˣ).val * (v i * w j) := by
      rw [hv, ← mul_assoc]
      simp
    _ = (w i * (u⁻¹ : Rˣ).val) * v j := by rw [minor j]; ring

/-- At finite layers, a square-zero augmentation direction contributes exactly
the first binomial term. -/
theorem square_zero_specialization {R : Type*} [CommRing R] (x : R)
    (nilpotent : x * x = 0) (n : ℕ) : (1 + x)^n - 1 = (n : R) * x := by
  have expansion (k : ℕ) : (1 + x)^k = 1 + (k : R) * x := by
    induction k with
    | zero => simp
    | succ k previous =>
      rw [pow_succ, previous, Nat.cast_succ]
      calc
        (1 + (k : R) * x) * (1 + x) =
            1 + ((k : R) + 1) * x + (k : R) * (x * x) := by ring
        _ = 1 + ((k : R) + 1) * x := by simp [nilpotent]
  rw [expansion]
  ring

/-- Four positive exponents with two at least two and total at most six. -/
theorem minimal_torsion_exponents (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (bound : a + b + c + d ≤ 6) :
    a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 2 := by
  omega

/-- The divided cyclotomic polynomial gives the inverse of a group-ring
difference on the primitive subspace after inverting the layer prime. -/
theorem cyclotomic_difference_denominator {R : Type*} [CommRing R]
    (g : R) (step p : ℕ) :
    (∑ j ∈ Finset.range p, ∑ i ∈ Finset.range (step * j), g ^ i) * (g - 1) =
      (∑ j ∈ Finset.range p, (g ^ step) ^ j) - (p : R) := by
  rw [Finset.sum_mul]
  simp_rw [geom_sum_mul, pow_mul]
  rw [Finset.sum_sub_distrib]
  simp

/-- Absolute regulators carry an extra degree factor before comparison with
the number-field BSD regulator. -/
theorem adjacent_relative_bsd_exponent (r degree oldDegree : ℤ) :
    2 * r * degree + 6 - (r * degree - oldDegree) -
      (r * degree + oldDegree + 4) = 2 := by
  ring

/-- Summing the conductor index against the sizes of the primitive blocks. -/
theorem coherent_height_block_sum (p : ℤ) (r : ℕ) :
    (∑ k ∈ Finset.range r, ((k : ℤ) + 1) * (p ^ (k + 1) - p ^ k)) =
      (r : ℤ) * p ^ r - ∑ k ∈ Finset.range r, p ^ k := by
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

/-- Rational factors in the two-root correlation and the conductor-prime lag. -/
theorem coherent_height_rational_constants :
    (164 / 13 : ℚ) * (123 / 130) + (12 / 13) * (9 / 130) = 12 ∧
    (164 / 13 : ℚ) * (9 / 130) - (12 / 13) * (123 / 130) = 0 ∧
    (123 / 130 : ℚ) ^ 2 + (9 / 130) ^ 2 = 9 / 10 ∧
    (1 - 37 / 169 + (12 / 169) * (3 / 7) : ℚ) * (1183 / 960) = 1 ∧
    (-57715 : ZMod 13) ^ 6 = -1 := by
  have twist_sign : (-57715 : ZMod 13) ^ 6 = -1 := by decide +kernel
  rw [twist_sign]
  norm_num

/-- A unit coordinate makes the scalar action on the finite trace generator faithful. -/
theorem primitive_trace_scalar_injective {R ι : Type*} [CommRing R] (v : ι → R)
    (i : ι) (u : Rˣ) (unit_coordinate : v i = (u : R)) :
    Function.Injective (fun a : R => fun j => a * v j) := by
  intro a b same
  have coefficient : a * v i = b * v i := congrFun same i
  rw [unit_coordinate] at coefficient
  have scaled := congrArg (fun x : R => x * (u⁻¹ : Rˣ).val) coefficient
  simpa [mul_assoc] using scaled

/-- The unnormalized average of a character on a finite cyclic group. -/
theorem cyclic_trace_character_sum {K : Type*} [Field K] [DecidableEq K] (x : K) (n : ℕ)
    (character : x ^ n = 1) :
    (∑ k ∈ Finset.range n, x ^ k) = if x = 1 then (n : K) else 0 := by
  by_cases trivial : x = 1
  · simp [trivial]
  · rw [if_neg trivial]
    have identity : (∑ k ∈ Finset.range n, x ^ k) * (x - 1) = 0 := by
      rw [geom_sum_mul, character, sub_self]
    exact (mul_eq_zero.mp identity).resolve_right (sub_ne_zero.mpr trivial)

/-- The determinant on the first anticyclotomic radical, with the last basis
vector in the radical of the second derived pairing. -/
theorem second_derived_height_pencil {R : Type*} [CommRing R]
    (u v a h11 h12 h13 h22 h23 h33 : R) :
    (!![u * h11, u * h12 + v ^ 2 * a, u * h13;
        u * h12 - v ^ 2 * a, u * h22, u * h23;
        u * h13, u * h23, u * h33] : Matrix (Fin 3) (Fin 3) R).det =
      u ^ 3 * (!![h11, h12, h13; h12, h22, h23; h13, h23, h33] :
        Matrix (Fin 3) (Fin 3) R).det + u * v ^ 4 * a ^ 2 * h33 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

/-- The alternating three-dimensional form determines a radical vector by
its three entries. The mixed coefficient is the symmetric height of that vector. -/
theorem second_derived_height_radical_coefficient {R : Type*} [CommRing R]
    (u v a b c h11 h12 h13 h22 h23 h33 : R) :
    let H : Matrix (Fin 3) (Fin 3) R :=
      !![h11, h12, h13; h12, h22, h23; h13, h23, h33]
    let A : Matrix (Fin 3) (Fin 3) R := !![0, a, b; -a, 0, c; -b, -c, 0]
    let w : Fin 3 → R := ![c, -b, a]
    A.mulVec w = 0 ∧
      (u • H + v ^ 2 • A).det = u ^ 3 * H.det + u * v ^ 4 * (w ⬝ᵥ H.mulVec w) := by
  dsimp only
  constructor
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- The real-period-normalized ordinary quotients for the rational curve and
its rank-one companion give the square of the normalized scale. -/
theorem genus_ordinary_quotient_residues :
    (8 * 5 * 6 : ZMod 13) = 6 ∧ (8 * 5 * 7 : ZMod 13) = 7 ∧
      (8 * 5 : ZMod 13) ≠ 0 ∧
      (7 * 2 : ZMod 13) = 1 ∧ ((1 - 2 : ZMod 13) ^ 2 = 1) ∧
      (6 * 7 : ZMod 13) = 4 ^ 2 ∧
      (∀ x : ZMod 13, (4 * x) ^ 2 = 3 ↔ x = 1 ∨ x = -1) := by
  decide

/-- Removing a generator with a unit coordinate in the free summand
leaves precisely the complementary module. -/
theorem split_primitive_relaxation {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : Rˣ) (y : M) :
    let proj : R × M → M := fun x => x.2 - (x.1 * (↑(u⁻¹ : Rˣ) : R)) • y
    Function.Surjective proj ∧
      ∀ x, proj x = 0 ↔ ∃ t : R, x = (t * (u : R), t • y) := by
  dsimp only
  constructor
  · intro m
    exact ⟨(0, m), by simp⟩
  · rintro ⟨r, m⟩
    constructor
    · intro h
      refine ⟨r * (↑(u⁻¹ : Rˣ) : R), Prod.ext ?_ (sub_eq_zero.mp h)⟩
      simp [mul_assoc]
    · rintro ⟨t, h⟩
      cases h
      simp [mul_assoc]

/-- The number of characters of orders at most the given power, including
the trivial character. -/
theorem character_order_sum (p : ℤ) (n : ℕ) :
    1 + (∑ j ∈ Finset.range n, (p ^ (j + 1) - p ^ j)) = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

/-- The contribution from a cyclotomic block after subtracting corestriction. -/
theorem mixed_layer_exponent (qi qn ei gap : ℤ) :
    5 * qi + (qn - qi) + 6 * gap * ei - (qn + 4) =
      4 * (qi - 1) + 6 * gap * ei := by
  ring

private def primaryLength (m n : ℕ) : ℕ :=
  2 * n + ∑ j ∈ Finset.range m,
    (4 * (13 ^ min (j + 1) n - 1) + 6 * (n - (j + 1)) * 12 * 13 ^ j)

theorem mixed_layer_order_checks :
    primaryLength 1 0 = 0 ∧ primaryLength 0 1 = 2 ∧
      primaryLength 1 1 = 50 ∧ primaryLength 2 1 = 98 ∧
      primaryLength 1 2 = 124 ∧ primaryLength 2 2 = 796 := by
  decide

#print axioms BSD.HeegnerGenusTower57715.primitive_trace_scalar_injective
#print axioms BSD.HeegnerGenusTower57715.cyclic_trace_character_sum
#print axioms BSD.HeegnerGenusTower57715.second_derived_height_pencil
#print axioms BSD.HeegnerGenusTower57715.second_derived_height_radical_coefficient
#print axioms BSD.HeegnerGenusTower57715.genus_ordinary_quotient_residues
#print axioms BSD.HeegnerGenusTower57715.split_primitive_relaxation
#print axioms BSD.HeegnerGenusTower57715.character_order_sum
#print axioms BSD.HeegnerGenusTower57715.mixed_layer_exponent
#print axioms BSD.HeegnerGenusTower57715.mixed_layer_order_checks
#print axioms BSD.HeegnerGenusTower57715.coherent_height_block_sum
#print axioms BSD.HeegnerGenusTower57715.coherent_height_rational_constants
#print axioms BSD.HeegnerGenusTower57715.cyclotomic_difference_denominator
#print axioms BSD.HeegnerGenusTower57715.adjacent_relative_bsd_exponent
#print axioms BSD.HeegnerGenusTower57715.companion_unit_linear_coefficient
#print axioms BSD.HeegnerGenusTower57715.primitive_rank_one
#print axioms BSD.HeegnerGenusTower57715.square_zero_specialization
#print axioms BSD.HeegnerGenusTower57715.minimal_torsion_exponents

end BSD.HeegnerGenusTower57715
