import Mathlib

namespace BSD.CongruentHeegnerMellinSigns

theorem split_probes :
    Nat.Prime 420037 ∧ Nat.Prime 950009 ∧
    (72827 : ZMod 420037)^2 = -2135455 ∧
    (124751 : ZMod 950009)^2 = -2135455 := by
  exact ⟨by norm_num, by norm_num, by decide, by decide⟩

theorem probe_scales :
    let α := Real.pi / (2 * Real.sqrt 2 * 57715)
    8 < α * 420037 ∧ α * 420037 < 9 ∧
    18 < α * 950009 ∧ α * 950009 < 19 := by
  dsimp
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hl : (1414 / 1000 : ℝ) < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < (1415 / 1000 : ℝ) := by nlinarith
  have hp0 : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hp1 : Real.pi < (22 / 7 : ℝ) := by linarith [Real.pi_lt_d20]
  have hd : 0 < 2 * Real.sqrt 2 * 57715 := by positivity
  simp only [div_mul_eq_mul_div]
  refine ⟨(lt_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_,
    (lt_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_⟩ <;> linarith

theorem slope_and_tail_constants :
    (49 / 51 : ℚ) * (3 / (2 * 13^2)) > 1 / 125 ∧
    (51 / 49 : ℚ) * (2 / 18^2) < 7 / 1000 ∧
    (49 / 100 : ℚ) / 3^19 > 1 / 10^10 ∧
    (1 / (1 - 1 / 256)^2 : ℚ) - 1 < 1 / 100 ∧
    (16 / 64^2 : ℚ) < 1 / 100 := by
  norm_num

/-- A common subtraction parameter cannot cancel two separated probe slopes. -/
theorem separated_probe_covariance
    (r₁ r₂ m₁ m₂ b : ℝ)
    (hr₁ : 1 / 125 < r₁) (hr₂ : r₂ < 7 / 1000)
    (hm₁ : 1 / 10^10 < m₁) (hm₂ : 1 / 10^10 < m₂) :
    5 / 10^14 < |m₁ * (r₁ - b)| ∨
      5 / 10^14 < |m₂ * (r₂ - b)| := by
  rcases le_or_gt b (3 / 400) with h | h
  · left
    have hd : (1 / 2000 : ℝ) < r₁ - b := by linarith
    have hm : 0 < m₁ := by linarith
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = (1 / 10^10 : ℝ) * (1 / 2000) := by norm_num
      _ < m₁ * (1 / 2000) := mul_lt_mul_of_pos_right hm₁ (by norm_num)
      _ < _ := mul_lt_mul_of_pos_left hd hm
  · right
    have hd : (1 / 2000 : ℝ) < b - r₂ := by linarith
    have hm : 0 < m₂ := by linarith
    have he : |m₂ * (r₂ - b)| = m₂ * (b - r₂) := by
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hm) (by linarith))]
      ring
    rw [he]
    calc
      _ = (1 / 10^10 : ℝ) * (1 / 2000) := by norm_num
      _ < m₂ * (1 / 2000) := mul_lt_mul_of_pos_right hm₂ (by norm_num)
      _ < _ := mul_lt_mul_of_pos_left hd hm

theorem opposite_sign_masses (positiveMass negativeMass : ℝ)
    (htotal : 25 / 10^15 < positiveMass + negativeMass)
    (hmean : |positiveMass - negativeMass| < 1 / 10^20) :
    1 / 10^14 < positiveMass ∧ 1 / 10^14 < negativeMass := by
  rcases abs_lt.mp hmean with ⟨hl, hu⟩
  constructor <;> linarith

end BSD.CongruentHeegnerMellinSigns
