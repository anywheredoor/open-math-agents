import Mathlib

open scoped BigOperators

namespace BSD.KatzCriticalMoments

/-- The cyclotomic logarithmic moment uses two opposite signs in the critical cone. -/
theorem critical_binomial {R : Type*} [CommRing R] (x y : R) (r : ℕ) :
    (y - x) ^ r = ∑ j ∈ Finset.range (r + 1),
      (-1 : R) ^ j * x ^ j * y ^ (r - j) * (r.choose j : R) := by
  rw [sub_eq_add_neg, add_comm y (-x), add_pow]
  simp only [neg_pow x]

/-- Raising a first-order approximation to the r-th power leaves one extra power
of the uniformizer beyond the scale of the r-th moment. -/
theorem scaled_power_congruence {R : Type*} [CommRing R]
    (t a b : R) (n r : ℕ) (hb : t ^ n ∣ b) (hab : t ^ (n + n) ∣ a - b) :
    t ^ (n * (r + 1)) ∣ a ^ r - b ^ r := by
  obtain ⟨b₀, rfl⟩ := hb
  obtain ⟨c, hc⟩ := hab
  rw [pow_add] at hc
  have ha : a = t ^ n * (b₀ + t ^ n * c) := by linear_combination hc
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (b₀ + t ^ n * c) b₀ r
  rw [add_sub_cancel_left] at hq
  refine ⟨c * q, ?_⟩
  calc
    a ^ r - (t ^ n * b₀) ^ r =
        t ^ (n * r) * ((b₀ + t ^ n * c) ^ r - b₀ ^ r) := by
          rw [ha, mul_pow, mul_pow, pow_mul, mul_sub]
    _ = t ^ (n * r) * (t ^ n * c * q) := by rw [hq]
    _ = t ^ (n * (r + 1)) * (c * q) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
      ring

/-- A minimal square presentation with d generators contributes at least d
powers of the augmentation ideal to its determinant. -/
theorem determinant_mem_ideal_power {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (I : Ideal R) (A : Matrix ι ι R) (hA : ∀ i j, A i j ∈ I) :
    A.det ∈ I ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply Ideal.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  have hprod : (∏ i : ι, A (σ i) i) ∈ ∏ _i : ι, I :=
    Ideal.prod_mem_prod (fun i _ => hA (σ i) i)
  simpa only [Finset.prod_const, Finset.card_univ] using hprod

/-- Cancellation along one progression of CM weights, before summing over ideals. -/
theorem unit_phase_geometric_bound (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

theorem congruent_axis_euler_factor :
    (1 - (1 : ℚ) / 5) * (1 + 1 / 7) * (1 - 1 / 17) * (1 - 1 / 97) =
      49152 / 57715 := by norm_num

end BSD.KatzCriticalMoments

#print axioms BSD.KatzCriticalMoments.critical_binomial
#print axioms BSD.KatzCriticalMoments.scaled_power_congruence
#print axioms BSD.KatzCriticalMoments.determinant_mem_ideal_power
#print axioms BSD.KatzCriticalMoments.unit_phase_geometric_bound
#print axioms BSD.KatzCriticalMoments.congruent_axis_euler_factor
