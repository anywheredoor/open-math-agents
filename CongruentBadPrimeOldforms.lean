import Mathlib

/-! Algebraic checks for the Atkin–Lehner-matched oldform at level `32 * 57715^2`. -/

namespace BSD.CongruentBadPrimeOldforms

/-- On the three weight-two degeneracy vectors at a previously good prime,
`W_(p²)` reverses the coordinates. The two coordinates of `U_p` are
`a_p * x₀ + p * x₁` and `-x₀ + p * x₂`. -/
theorem recover_old_coordinates {p a ε x₀ x₁ x₂ : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) (hW : x₂ = ε * x₀) :
    x₀ = (-x₀ + p * x₂) / (p * ε - 1) ∧
    x₁ = (a * x₀ + p * x₁ - a * x₀) / p := by
  have hpε : p * ε - 1 ≠ 0 := by
    rcases hε with rfl | rfl <;> linarith
  have hp₀ : p ≠ 0 := by linarith
  constructor
  · apply (eq_div_iff hpε).mpr
    rw [hW]
    ring
  · apply (eq_div_iff hp₀).mpr
    ring

theorem W_eigen_U_zero_old_coordinates {p a ε x₀ x₁ x₂ : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) (hW : x₂ = ε * x₀)
    (hU₀ : a * x₀ + p * x₁ = 0) (hU₁ : -x₀ + p * x₂ = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 := by
  obtain ⟨h₀, h₁⟩ := recover_old_coordinates (a := a) (x₁ := x₁) hp hε hW
  rw [hU₁, zero_div] at h₀
  rw [hU₀, h₀] at h₁
  exact ⟨h₀, by simpa using h₁, by simp [hW, h₀]⟩

def congruentOddLocalSign (p : ℕ) : ℤ := if p % 4 = 1 then 1 else -1

theorem odd_local_signs :
    [congruentOddLocalSign 5, congruentOddLocalSign 7,
      congruentOddLocalSign 17, congruentOddLocalSign 97] = [1, -1, 1, 1] := by
  decide

theorem witness_dilation_indices :
    17 * 97 = (1649 : ℕ) ∧ 49 * 1649 = (80801 : ℕ) ∧
    1649 % 7 = 4 ∧ 17 ∣ (1649 : ℕ) ∧ 97 ∣ (1649 : ℕ) := by
  decide

private def tunnellCount (target coef : ℤ) : ℕ :=
  ((List.range 15).flatMap fun x =>
    (List.range 21).flatMap fun y => (List.range 7).filterMap fun z =>
      let X := (x : ℤ) - 7
      let Y := (y : ℤ) - 10
      let Z := (z : ℤ) - 3
      if 2 * X^2 + Y^2 + coef * Z^2 = target then some () else none).length

/-- The bounding box contains every representation for the two witness twists. -/
theorem tunnell_box {d x y z c : ℤ} (hd : d ≤ 115) (hc : 8 ≤ c)
    (h : 2 * x^2 + y^2 + c * z^2 = d) : |x| ≤ 7 ∧ |y| ≤ 10 ∧ |z| ≤ 3 := by
  have hcz : 8 * z^2 ≤ c * z^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
  have hex : 2 * x^2 ≤ 115 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have hey : y^2 ≤ 115 := by nlinarith [sq_nonneg x, sq_nonneg z]
  have hez : 8 * z^2 ≤ 115 := by nlinarith [sq_nonneg x, sq_nonneg y]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hh
    have hx : 8 ≤ |x| := by omega
    have hs := mul_le_mul hx hx (by norm_num : (0 : ℤ) ≤ 8) (abs_nonneg x)
    nlinarith [sq_abs x]
  · by_contra! hh
    have hy : 11 ≤ |y| := by omega
    have hs := mul_le_mul hy hy (by norm_num : (0 : ℤ) ≤ 11) (abs_nonneg y)
    nlinarith [sq_abs y]
  · by_contra! hh
    have hz : 4 ≤ |z| := by omega
    have hs := mul_le_mul hz hz (by norm_num : (0 : ℤ) ≤ 4) (abs_nonneg z)
    nlinarith [sq_abs z]

theorem tunnell_counts :
    tunnellCount 35 32 = 8 ∧ tunnellCount 35 8 = 24 ∧
    tunnellCount 115 32 = 8 ∧ tunnellCount 115 8 = 24 := by
  decide

#print axioms W_eigen_U_zero_old_coordinates
#print axioms odd_local_signs
#print axioms tunnell_box
#print axioms tunnell_counts

end BSD.CongruentBadPrimeOldforms
