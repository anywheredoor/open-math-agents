import Mathlib

/-- In the tilted range, the valuation identity at a mixed torsion zero
    forces primitive coefficients and a specific conductor difference. -/
theorem tilted_content_resonance {p n m k μ : ℕ}
    (hp : 3 ≤ p) (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : 2 * p ^ (n - m) = 4 + 2 * k + μ * (p - 1) * p ^ (n - 1)) :
    μ = 0 ∧ p ^ (n - m) = 2 + k := by
  have hp1 : 1 ≤ p := by omega
  have hpow : p ^ (n - m) ≤ p ^ (n - 1) :=
    pow_le_pow_right₀ hp1 (by omega)
  have hbound := Nat.mul_le_mul_left 2 hpow
  have hμ : μ = 0 := by
    by_contra hne
    have hpositive : 1 ≤ μ := by omega
    have hcoef : 2 ≤ μ * (p - 1) := by
      calc
        2 ≤ p - 1 := by omega
        _ ≤ μ * (p - 1) := by
          simpa using Nat.mul_le_mul_right (p - 1) hpositive
    have hlarge := Nat.mul_le_mul_right (p ^ (n - 1)) hcoef
    omega
  refine ⟨hμ, ?_⟩
  simp only [hμ, zero_mul, add_zero] at h
  omega

/-- The normal derivative starts at degree `6 + 2*k` in the
    anticyclotomic coordinate when cancellation is possible in high layers. -/
theorem tilted_normal_degree_bound {p n m k : ℕ}
    (hp : 1 ≤ p) (hmn : m < n) (h : p ^ (n - m) = 2 + k) :
    2 * p + 2 ≤ 6 + 2 * k := by
  have hpow : p ^ 1 ≤ p ^ (n - m) := pow_le_pow_right₀ hp (by omega)
  rw [pow_one, h] at hpow
  omega
