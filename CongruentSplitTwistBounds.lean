import Mathlib

/-! Index arithmetic in the split quadratic descent and the relative BSD factor. -/

namespace BSD.CongruentSplitTwistBounds

/-- The isogeny Selmer equations give a lower bound on the pure Selmer
dimension of the twist. All indices in this statement are base-two exponents. -/
theorem pure_selmer_lower_bound {r t s i j x y shaDim : ℕ}
    (hMordellWeil : i + j = r + t + 4)
    (hSelmer : j + y = 2 * s + 1 + i + x)
    (hAntiNorm : i ≤ t) (hSha : x ≤ shaDim) :
    r + 3 ≤ 2 * s + (t + shaDim) := by
  omega

theorem indices_when_bound_is_sharp {r t s i j x y shaDim : ℕ}
    (hMordellWeil : i + j = r + t + 4)
    (hSelmer : j + y = 2 * s + 1 + i + x)
    (hAntiNorm : i ≤ t) (hSha : x ≤ shaDim)
    (hSharp : r + 3 = 2 * s + (t + shaDim)) :
    i = t ∧ x = shaDim ∧ y = 0 := by
  omega

theorem exact_minimal_rank_four_cases :
    4 + 3 - 2 * 1 = (5 : ℕ) ∧ 4 + 3 - 2 * 2 = (3 : ℕ) ∧
      4 + 3 - 2 * 3 = (1 : ℕ) := by
  decide

/-- Tate's algorithm at 2 for a translated odd congruent-number model:
the translated `a₆` vanishes modulo eight and `b₈` is four modulo eight. -/
theorem translated_tate_residues {n : ℤ} (h : n ^ 2 ≡ 1 [ZMOD 8]) :
    1 - n ^ 2 ≡ 0 [ZMOD 8] ∧
      12 * (1 - n ^ 2) - (3 - n ^ 2) ^ 2 ≡ 4 [ZMOD 8] := by
  have ha₆ := (show (1 : ℤ) ≡ 1 [ZMOD 8] by decide).sub h
  have ha₄ := (show (3 : ℤ) ≡ 3 [ZMOD 8] by decide).sub h
  have hb₈ := ((show (12 : ℤ) ≡ 12 [ZMOD 8] by decide).mul ha₆).sub (ha₄.pow 2)
  exact ⟨by simpa using ha₆, hb₈.trans (by decide)⟩

/-- The factors are the period, regulator, Tamagawa, and inverse torsion ratios. -/
theorem relative_bsd_factor : (1 / 2 : ℚ) * 8 * (1 / 64) * 16 = 1 := by
  norm_num

theorem rank_three_quotient_bound {base twist : ℝ}
    (hBase : |base| ≤ 1 / (8 * 10 ^ 22)) (hTwist : |twist| ≤ 5 * 10 ^ 8) :
    |base * twist| < 1 / 10 ^ 14 := by
  rw [abs_mul]
  calc
    |base| * |twist| ≤ (1 / (8 * 10 ^ 22)) * (5 * 10 ^ 8) :=
      mul_le_mul hBase hTwist (abs_nonneg _) (by positivity)
    _ < 1 / 10 ^ 14 := by norm_num

#print axioms pure_selmer_lower_bound
#print axioms indices_when_bound_is_sharp
#print axioms translated_tate_residues
#print axioms relative_bsd_factor
#print axioms rank_three_quotient_bound

end BSD.CongruentSplitTwistBounds
