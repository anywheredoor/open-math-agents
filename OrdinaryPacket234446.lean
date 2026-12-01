import Mathlib

/-! Arithmetic checks for the first ordinary packets of 234446.a1. The
directed modular-symbol calculation and Iwasawa-theoretic inputs are external. -/

namespace BSD.OrdinaryPacket234446

open Filter PowerSeries
open scoped Topology

def projectedMass : Fin 13 → ℤ := ![12, 24, 12, -8, -24, -20, 8, 20, 20, 8, -20, -24, -8]

def binomialMoment (k : ℕ) : ℤ := ∑ j : Fin 13, projectedMass j * (j.val.choose k : ℤ)

theorem exact_binomial_moments :
    (List.range 5).map binomialMoment = [0, -312, -1716, -5772, -12976] := by
  decide

theorem first_nonzero_residue_at_four :
    (List.range 5).map (fun k => binomialMoment k % 13) = [0, 0, 0, 0, 11] := by
  decide

def projectedMassAtEleven : Fin 11 → ℤ := ![4, -4, 0, -4, -4, -4, -4, 0, -4, 4, 16]

def binomialMomentAtEleven (k : ℕ) : ℤ :=
  ∑ j : Fin 11, projectedMassAtEleven j * (j.val.choose k : ℤ)

theorem exact_binomial_moments_at_eleven :
    (List.range 5).map binomialMomentAtEleven = [0, 88, 616, 1892, 3500] := by
  decide

theorem first_nonzero_residue_at_four_at_eleven :
    (List.range 5).map (fun k => binomialMomentAtEleven k % 11) = [0, 0, 0, 0, 2] := by
  decide

theorem unit_root_residue :
    (7 : ZMod 13) ^ 2 + 6 * 7 + 13 = 0 ∧ (7 : ZMod 13) ≠ 0 ∧
      2 * (7 : ZMod 13) + 6 ≠ 0 := by
  decide

theorem affine_count_at_thirteen :
    ((List.range 13).map fun x =>
      ((List.range 13).filter fun y =>
        y * y % 13 == (4 * x ^ 3 + 10 * x ^ 2 + 9 * x + 12) % 13).length).sum = 19 := by
  decide

theorem affine_count_at_eleven :
    ((List.range 11).map fun x =>
      ((List.range 11).filter fun y =>
        y * y % 11 == (4 * x ^ 3 + 8 * x ^ 2 + 3 * x + 1) % 11).length).sum = 17 := by
  decide

theorem small_affine_counts :
    ((List.range 3).map fun x =>
      ((List.range 3).filter fun y => y * y % 3 == (4 * x ^ 3 + 2 * x + 1) % 3).length).sum = 6 ∧
    ((List.range 5).map fun x =>
      ((List.range 5).filter fun y =>
        y * y % 5 == (4 * x ^ 3 + 2 * x ^ 2 + 4 * x + 1) % 5).length).sum = 9 := by
  decide

theorem small_frobenius_polynomials_rootless :
    (∀ x : Fin 2, (x.val ^ 2 + 3 * x.val + 3) % 2 ≠ 0) ∧
    (∀ x : Fin 3, (x.val ^ 2 + 4 * x.val + 5) % 3 ≠ 0) ∧
    (∀ x : Fin 5, (x.val ^ 2 + 3 * x.val + 3) % 5 ≠ 0) ∧
    (∀ x : Fin 7, (x.val ^ 2 + 4 * x.val + 5) % 7 ≠ 0) := by
  decide

theorem padic_zero_of_all_prime_powers_dvd (p : ℕ) [Fact p.Prime] {x : ℤ_[p]}
    (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm (n : ℕ) : ‖x‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    obtain ⟨y, rfl⟩ := h n
    rw [norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have hlimit : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    (Eventually.of_forall hnorm))

/-- The first four coefficient congruences at all levels and one unit
fourth coefficient force both the order and the unit factor. -/
theorem fourth_power_times_unit (p : ℕ) [Fact p.Prime] {F : ℤ_[p]⟦X⟧}
    (hLow : ∀ k < 4, ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ coeff k F)
    (hFourth : IsUnit (coeff 4 F)) : ∃ U : ℤ_[p]⟦X⟧, IsUnit U ∧ F = X ^ 4 * U := by
  have hzero : ∀ k < 4, coeff k F = 0 :=
    fun k hk => padic_zero_of_all_prime_powers_dvd p (hLow k hk)
  obtain ⟨U, rfl⟩ := X_pow_dvd_iff.mpr hzero
  refine ⟨U, isUnit_iff_constantCoeff.mpr ?_, rfl⟩
  have hcoeff : coeff 4 (X ^ 4 * U) = coeff 0 U := coeff_X_pow_mul U 4 0
  rwa [← coeff_zero_eq_constantCoeff_apply, ← hcoeff]

def residuePacket (p q : ℕ) [NeZero q] (weights : Fin q → ℤ) (j : ZMod q) : ZMod p :=
  weights ⟨j.val, ZMod.val_lt j⟩

def circularProduct {R : Type*} [CommRing R] {q : ℕ} [NeZero q]
    (f g : ZMod q → R) (x : ZMod q) : R := ∑ j, f j * g (x - j)

theorem eleven_packet_inverse_mod_thirteen :
    ∀ x : ZMod 11, circularProduct (residuePacket 13 11 projectedMassAtEleven)
      (residuePacket 13 11 ![5, 0, 5, 0, 12, 9, 8, 8, 9, 12, 0]) x =
        if x = 0 then (8 : ZMod 13) else 7 := by
  decide

theorem thirteen_packet_inverse_mod_eleven :
    ∀ x : ZMod 13, circularProduct (residuePacket 11 13 projectedMass)
      (residuePacket 11 13 ![7, 1, 4, 6, 7, 6, 6, 7, 6, 4, 1, 7, 0]) x =
        if x = 0 then (6 : ZMod 11) else 5 := by
  decide

/-- Evaluating a cyclic convolution against an additive character multiplies
the evaluations of the two factors. -/
theorem eval_circularProduct {R : Type*} [CommRing R] {q : ℕ} [NeZero q]
    (f g : ZMod q → R) (χ : AddChar (ZMod q) R) :
    (∑ j, f j * χ j) * (∑ i, g i * χ i) = ∑ k, circularProduct f g k * χ k := by
  calc
    _ = ∑ j, ∑ i, (f j * g i) * χ (i + j) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, AddChar.map_add_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ j, ∑ k, (f j * g (k - j)) * χ k := by
      apply Finset.sum_congr rfl
      intro j _
      apply Fintype.sum_equiv (Equiv.addRight j)
      intro i
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [circularProduct, Finset.sum_mul]

/-- A cyclic product equal to 1 plus a constant coefficient vector
certifies a nonzero evaluation at every nontrivial character. -/
theorem eval_ne_zero_of_circular_inverse {R : Type*} [Field R] {q : ℕ} [NeZero q]
    (f g : ZMod q → R) (χ : AddChar (ZMod q) R) (hχ : χ ≠ 1) (c : R)
    (hinv : ∀ k, circularProduct f g k = c + (if k = 0 then 1 else 0)) :
    (∑ j, f j * χ j) ≠ 0 := by
  have hsum : ∑ k, χ k = 0 := AddChar.sum_eq_zero_of_ne_one hχ
  have hprod := eval_circularProduct f g χ
  simp only [hinv, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_add,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    AddChar.map_zero_eq_one] at hprod
  intro hz
  rw [hz, zero_mul] at hprod
  exact zero_ne_one hprod

theorem euler_scalars_are_units_in_residue_fields :
    (7 : ZMod 13) ^ 11 ≠ 1 ∧ (5 : ZMod 11) ^ 13 ≠ 1 := by
  decide

/-- A unit difference of powers certifies the Euler factor in the group ring. -/
theorem isUnit_sub_of_pow_eq_one {R : Type*} [CommRing R] {a u : R} {q : ℕ}
    (hu : u ^ q = 1) (ha : IsUnit (a ^ q - 1)) : IsUnit (a - u) := by
  have hprod := geom_sum₂_mul a u q
  rw [hu] at hprod
  rw [← hprod] at ha
  exact isUnit_of_mul_isUnit_right ha

/-- This passes the ordinary projected norm recurrence to its residue
ring, including the different size of the first transfer. -/
theorem projected_norm_residue_formula {R : Type*} [CommRing R] {a u v : R}
    (huv : u * v = 1) (b : ℕ → R)
    (h₁ : b 1 = (a - u - v) * b 0) (h₂ : b 2 = a * b 1 + b 0)
    (h : ∀ n, b (n + 3) = a * b (n + 2)) (n : ℕ) :
    b (n + 2) = a ^ n * ((a - u) * (a - v)) * b 0 := by
  induction n with
  | zero =>
    norm_num [h₂, h₁]
    linear_combination -(b 0) * huv
  | succ n ih =>
    rw [show n.succ + 2 = n + 3 by omega, h n, ih, pow_succ]
    ring

def cyclotomicHeightAtEleven : Matrix (Fin 4) (Fin 4) (ZMod 11) :=
  !![9, 2, 6, 9; 2, 5, 9, 0; 6, 9, 9, 10; 9, 0, 10, 5]

def cyclotomicHeightAtThirteen : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![5, 7, 0, 8; 7, 5, 12, 3; 0, 12, 2, 12; 8, 3, 12, 1]

theorem cyclotomic_height_determinants :
    cyclotomicHeightAtEleven.det = 5 ∧ cyclotomicHeightAtThirteen.det = 12 := by
  constructor
  · rw [Matrix.det_succ_row_zero]
    simp only [Matrix.det_fin_three, Fin.sum_univ_succ]
    decide
  · rw [Matrix.det_succ_row_zero]
    simp only [Matrix.det_fin_three, Fin.sum_univ_succ]
    decide

theorem cyclotomic_logarithm_duals :
    Matrix.mulVec cyclotomicHeightAtEleven ![2, 8, 0, 2] = ![8, 0, 5, 6] ∧
      Matrix.mulVec cyclotomicHeightAtThirteen ![0, 11, 11, 9] = ![6, 6, 2, 5] := by
  constructor <;> (funext i; fin_cases i <;> decide)

theorem cyclotomic_leading_residues :
    (2 : ZMod 11) = 8 * ((5 : ZMod 11) - 1) ^ 2 * cyclotomicHeightAtEleven.det ∧
      (11 : ZMod 13) = 8 * ((7 : ZMod 13) - 1) ^ 2 * cyclotomicHeightAtThirteen.det ∧
      4 * (5 : ZMod 11) ^ 2 = 1 ∧ 4 * (7 : ZMod 13) ^ 2 = 1 := by
  rw [cyclotomic_height_determinants.1, cyclotomic_height_determinants.2]
  decide

theorem fine_selmer_local_orders :
    Nat.Coprime 11 (18 * 2 * 3 * 117222) ∧ Nat.Coprime 13 (20 * 2 * 3 * 117222) := by
  decide

theorem cyclotomic_height_dual_norms :
    dotProduct (![8, 0, 5, 6] : Fin 4 → ZMod 11) ![2, 8, 0, 2] = 6 ∧
      dotProduct (![6, 6, 2, 5] : Fin 4 → ZMod 13) ![0, 11, 11, 9] = 3 := by
  decide

/-- An integral scalar-valued map with image contained in the first
augmentation ideal detects a generator from a primitive fourth coefficient. -/
theorem primitive_after_cube {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (coleman : M →ₗ[R] R)
    (hinj : Function.Injective coleman) {t : R} (ht : t ≠ 0)
    (himage : ∀ x : M, t ∣ coleman x) {w : M} {u : Rˣ}
    (hz : coleman (t ^ 3 • w) = t ^ 4 * (u : R)) :
    ∀ x : M, ∃ a : R, a • w = x := by
  have hw : coleman w = t * (u : R) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    simpa only [map_smul, smul_eq_mul, pow_succ, mul_assoc] using hz
  intro x
  obtain ⟨a, ha⟩ := himage x
  refine ⟨a * (↑u⁻¹ : R), hinj ?_⟩
  rw [map_smul, smul_eq_mul, hw, ha]
  calc
    a * (↑u⁻¹ : R) * (t * (u : R)) = t * a * ((↑u⁻¹ : R) * (u : R)) := by ring
    _ = t * a := by simp

/-- Residue of an additive coefficient after writing the primitive root
as `1 + X`. The Teichmüller lifts modulo `p²` are the `p`-th powers of the
nonzero representatives modulo `p`. -/
private def additiveTraceCoefficient (p : ℕ) (mass : Fin p → ℤ) (k : ℕ) : ℤ :=
  ∑ j : Fin p, mass j * ∑ d : Fin (p - 1),
    let a := ((d.val + 1) ^ p * (1 + p) ^ j.val) % (p ^ 2)
    (((a % p).choose (k % p) * (a / p).choose (k / p) : ℕ) : ℤ)

theorem first_additive_trace_at_eleven :
    (List.range 51).map (fun k => additiveTraceCoefficient 11 projectedMassAtEleven k % 11) =
      List.replicate 50 0 ++ [4] := by
  decide

theorem first_additive_trace_at_thirteen :
    (List.range 61).map (fun k => additiveTraceCoefficient 13 projectedMass k % 13) =
      List.replicate 60 0 ++ [4] := by
  decide

def supersingularMassThree : Fin 27 → ℤ :=
  ![8, 4, -4, -8, -4, 4, 4, -4, -8, -4, 4, 8, 8, 0, -4, 0, 4, 0,
    -4, -8, -4, 0, 4, 0, -4, 0, 8]

def supersingularMassFour : Fin 81 → ℤ :=
  ![-8, -8, 20, 16, 0, -12, -12, 0, 16, 20, -8, -8, -24, 8, 8, 28, -12, 4,
    -24, 8, 4, 16, 12, -8, 0, -20, -4, -8, 16, -8, 8, -8, 0, 0, 20, 0, 0, -20,
    -8, 4, 12, 4, -20, -12, -20, 32, 8, 32, -20, -12, -20, 4, 12, 4, -8, -20,
    0, 0, 20, 0, 0, -8, 8, -8, 16, -8, -4, -20, 0, -8, 12, 16, 4, 8, -24, 4,
    -12, 28, 8, 8, -24]

def packetTaylorModThree (depth : ℕ) (mass : Fin (3 ^ depth) → ℤ) (k : ℕ) : ZMod 3 :=
  ∑ j : Fin (3 ^ depth), (mass j : ZMod 3) *
    ∏ i ∈ Finset.range depth, ((j.val / 3 ^ i % 3).choose (k / 3 ^ i % 3) : ZMod 3)

theorem packetTaylorModThree_eq (depth : ℕ) (mass : Fin (3 ^ depth) → ℤ) {k : ℕ}
    (hk : k < 3 ^ depth) : packetTaylorModThree depth mass k =
      ∑ j : Fin (3 ^ depth), (mass j : ZMod 3) * (j.val.choose k : ZMod 3) := by
  unfold packetTaylorModThree
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← Nat.cast_prod, ZMod.natCast_eq_natCast_iff]
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (Choose.lucas_theorem_nat (p := 3) j.isLt hk).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem first_supersingular_terms_at_depth_three :
    (List.range 15).map (packetTaylorModThree 3 supersingularMassThree) =
      List.replicate 14 0 ++ [1] := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem first_supersingular_terms_at_depth_four :
    (List.range 33).map (packetTaylorModThree 4 supersingularMassFour) =
      List.replicate 32 0 ++ [2] := by
  decide

/-- After subtracting the lower-degree multiples of the cyclotomic relation,
the two depth-five packet equations determine these central residues. -/
theorem depth_five_supersingular_leading_residues (sharp flat u v : ℤ)
    (hDirect : 1864681560 = 9 * flat + 243 * u)
    (hDual : 6564888 = -27 * sharp + 27 * flat + 243 * v) :
    sharp % 9 = 0 ∧ flat % 27 = 18 := by
  omega

/-- The depth-six constant matrix is scalar, so the two rows each give a
residue modulo 27 and together detect the difference of the height formulas. -/
theorem depth_six_supersingular_leading_residues (sharp flat u v : ℤ)
    (hDirect : -94949686836 = -27 * sharp + 729 * u)
    (hDual : -5594044680 = -27 * flat + 729 * v) :
    sharp % 27 = 0 ∧ flat % 27 = 18 ∧ (2 * sharp - 5 * flat) % 27 = 18 := by
  omega

theorem supersingular_height_difference_numerator {R : Type*} [CommRing R]
    (alpha beta sharp flat : R) (hprod : alpha * beta = 3) (hsum : alpha + beta = -3) :
    (alpha * (beta - 1) ^ 2 - beta * (alpha - 1) ^ 2) * sharp +
        ((beta - 1) ^ 2 - (alpha - 1) ^ 2) * flat =
      (beta - alpha) * (2 * sharp - 5 * flat) := by
  calc
    _ = (beta - alpha) * ((alpha * beta - 1) * sharp + (alpha + beta - 2) * flat) := by ring
    _ = _ := by rw [hprod, hsum]; ring

/-- The ideal trace for a relative cyclotomic different congruent to one
modulo three jumps precisely at valuation levels congruent to one. -/
theorem supersingular_trace_ideal_jump (k s : ℕ) :
    (k + 3 * s + 2) / 3 = (k + 3 * s + 1) / 3 + 1 ↔ k % 3 = 1 := by
  omega

/-- For admissible levels, an even index in the trace kernel corresponds
to the level obtained by multiplying that index by three halves. -/
theorem supersingular_even_trace_exponent {k d : ℕ} (hk : k % 3 ≠ 1)
    (hd : d = k - (k + 1) / 3) (heven : d % 2 = 0) : 2 * k = 3 * d := by
  omega

theorem depth_three_normalized_norm_obstruction :
    (406 : ℕ) % 243 = 163 ∧ (406 * 325 : ℕ) % 729 = 1 := by
  decide

theorem prime_three_hundred_thirty_seven : Nat.Prime 337 := by norm_num

private def modularPower168At337 (r : ℕ) : ℕ :=
  let r2 := r ^ 2 % 337
  let r4 := r2 ^ 2 % 337
  let r8 := r4 ^ 2 % 337
  let r16 := r8 ^ 2 % 337
  let r32 := r16 ^ 2 % 337
  let r64 := r32 ^ 2 % 337
  let r128 := r64 ^ 2 % 337
  r128 * r32 * r8 % 337

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem short_model_affine_count_at337 :
    ((List.range 337).map fun x =>
      let r := (x ^ 3 + 81 * x + 43) % 337
      if r = 0 then 1 else if modularPower168At337 r = 1 then 2 else 0).sum = 337 := by
  decide

/-- The normalized trace dual has this minimum on any integral block
whose coordinates sum to zero. -/
theorem zero_sum_integral_block_energy {ι : Type*} [Fintype ι] {k : ι → ℤ}
    (hsum : ∑ i, k i = 0) (hne : ∃ i, k i ≠ 0) : 2 ≤ ∑ i, k i ^ 2 := by
  classical
  obtain ⟨i, hi⟩ := hne
  have hrest : (∑ j ∈ Finset.univ.erase i, k j) ≠ 0 := by
    intro h
    have hsplit := Finset.sum_erase_add Finset.univ k (Finset.mem_univ i)
    rw [h, zero_add, hsum] at hsplit
    exact hi hsplit
  obtain ⟨j, hj, hkj⟩ : ∃ j ∈ Finset.univ.erase i, k j ≠ 0 := by
    by_contra! h
    exact hrest (Finset.sum_eq_zero h)
  have hki_sq : 1 ≤ k i ^ 2 := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hi)
  have hkj_sq : 1 ≤ k j ^ 2 := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hkj)
  have hsum_sq := Finset.single_le_sum (fun j _ => sq_nonneg (k j)) hj
  rw [← Finset.sum_erase_add Finset.univ (fun j => k j ^ 2) (Finset.mem_univ i)]
  exact add_le_add (hkj_sq.trans hsum_sq) hki_sq

/-- A same-residue block pays for both positive and negative integral
lifts when its coordinates sum to zero. -/
theorem residue_block_energy {ι : Type*} [Fintype ι] {p : ℕ} {c : ℤ} (t : ι → ℤ)
    (hcard : Fintype.card ι = p) (hsum : ∑ i, t i = -c) :
    (p : ℤ) * c * (p - c) ≤ ∑ i, (c + (p : ℤ) * t i) ^ 2 := by
  calc
    (p : ℤ) * c * (p - c) = ∑ i, (c ^ 2 + (2 * c * (p : ℤ) - (p : ℤ) ^ 2) * t i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp [hcard, nsmul_eq_mul] <;> ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have ht : 0 ≤ t i * (t i + 1) := by
        by_cases h : 0 ≤ t i
        · exact mul_nonneg h (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have hm := mul_nonneg (sq_nonneg (p : ℤ)) ht
      nlinarith only [hm]

theorem nonzero_residue_energy {p c : ℤ} (hlo : 1 ≤ c) (hhi : c ≤ p - 1) :
    p - 1 ≤ c * (p - c) := by
  nlinarith only [mul_nonneg (show 0 ≤ c - 1 by omega) (show 0 ≤ p - 1 - c by omega)]

/-- Within the first half interval of the rational mesh, the distance to
every mesh point is at least the distance to zero. -/
theorem mesh_error_lower_bound (k : ℤ) {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hsmall : 2 * d * t ≤ 1) : t ≤ |(k : ℝ) / d - t| := by
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hdiv : (k : ℝ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hk' hd.le
    rw [abs_of_nonpos (sub_nonpos.mpr (hdiv.trans ht))]
    linarith only [hdiv]
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hdiv : 2 * t ≤ (k : ℝ) / d := (le_div_iff₀ hd).2 (by nlinarith only [hsmall, hk'])
    rw [abs_of_nonneg (show 0 ≤ (k : ℝ) / d - t by linarith only [hdiv, ht])]
    linarith only [hdiv]

end BSD.OrdinaryPacket234446

#print axioms BSD.OrdinaryPacket234446.exact_binomial_moments
#print axioms BSD.OrdinaryPacket234446.first_nonzero_residue_at_four
#print axioms BSD.OrdinaryPacket234446.exact_binomial_moments_at_eleven
#print axioms BSD.OrdinaryPacket234446.first_nonzero_residue_at_four_at_eleven
#print axioms BSD.OrdinaryPacket234446.unit_root_residue
#print axioms BSD.OrdinaryPacket234446.affine_count_at_thirteen
#print axioms BSD.OrdinaryPacket234446.affine_count_at_eleven
#print axioms BSD.OrdinaryPacket234446.small_affine_counts
#print axioms BSD.OrdinaryPacket234446.small_frobenius_polynomials_rootless
#print axioms BSD.OrdinaryPacket234446.fourth_power_times_unit
#print axioms BSD.OrdinaryPacket234446.eleven_packet_inverse_mod_thirteen
#print axioms BSD.OrdinaryPacket234446.thirteen_packet_inverse_mod_eleven
#print axioms BSD.OrdinaryPacket234446.eval_ne_zero_of_circular_inverse
#print axioms BSD.OrdinaryPacket234446.euler_scalars_are_units_in_residue_fields
#print axioms BSD.OrdinaryPacket234446.isUnit_sub_of_pow_eq_one
#print axioms BSD.OrdinaryPacket234446.projected_norm_residue_formula
#print axioms BSD.OrdinaryPacket234446.cyclotomic_height_determinants
#print axioms BSD.OrdinaryPacket234446.cyclotomic_logarithm_duals
#print axioms BSD.OrdinaryPacket234446.cyclotomic_leading_residues
#print axioms BSD.OrdinaryPacket234446.fine_selmer_local_orders
#print axioms BSD.OrdinaryPacket234446.cyclotomic_height_dual_norms
#print axioms BSD.OrdinaryPacket234446.primitive_after_cube
#print axioms BSD.OrdinaryPacket234446.first_additive_trace_at_eleven
#print axioms BSD.OrdinaryPacket234446.first_additive_trace_at_thirteen
#print axioms BSD.OrdinaryPacket234446.packetTaylorModThree_eq
#print axioms BSD.OrdinaryPacket234446.first_supersingular_terms_at_depth_three
#print axioms BSD.OrdinaryPacket234446.first_supersingular_terms_at_depth_four
#print axioms BSD.OrdinaryPacket234446.depth_five_supersingular_leading_residues
#print axioms BSD.OrdinaryPacket234446.depth_six_supersingular_leading_residues
#print axioms BSD.OrdinaryPacket234446.supersingular_height_difference_numerator
#print axioms BSD.OrdinaryPacket234446.supersingular_trace_ideal_jump
#print axioms BSD.OrdinaryPacket234446.supersingular_even_trace_exponent
#print axioms BSD.OrdinaryPacket234446.depth_three_normalized_norm_obstruction
#print axioms BSD.OrdinaryPacket234446.prime_three_hundred_thirty_seven
#print axioms BSD.OrdinaryPacket234446.short_model_affine_count_at337
#print axioms BSD.OrdinaryPacket234446.zero_sum_integral_block_energy
#print axioms BSD.OrdinaryPacket234446.residue_block_energy
#print axioms BSD.OrdinaryPacket234446.nonzero_residue_energy
#print axioms BSD.OrdinaryPacket234446.mesh_error_lower_bound
