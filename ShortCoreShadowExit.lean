import ScaledShortcut
import SignedAffineTranslation

namespace CollatzResearch

/-- The two signed reference paths have four odd shortcuts and end at
opposite unit offsets. -/
theorem short_core_shadow_exit {q a : Nat} (a_pos : 0 < a) (factor : 81 * q + 71 = 128 * a) :
    (shortcut^[5]) q = 4 * a + 1 ∧ (shortcut^[7]) (3 * q) = 3 * a - 1 := by
  have linear : (81 : Int) * (q : Int) + 71 = 128 * (a : Int) := by exact_mod_cast factor
  have left_input : (81 : Int) * (q : Int) = -71 + 2 ^ 5 * (4 * (a : Int)) := by omega
  have right_input : (81 : Int) * ((3 * q : Nat) : Int) = -213 + 2 ^ 7 * (3 * (a : Int)) := by
    push_cast
    omega
  have left : (81 : Int) * ((shortcut^[5]) q : Int) = 81 + 3 ^ 4 * (4 * (a : Int)) := calc
    _ = (scaledShortcut 81)^[5] (81 * (q : Int)) := (iterate_scaled_nat (by decide) 5 q).symm
    _ = _ := by rw [left_input, scaledShortcut_affine_translate, show (scaledShortcut 81)^[5] (-71) = 81 by decide,
      show signedShortcutOddCount 81 5 (-71) = 4 by decide]
  have right : (81 : Int) * ((shortcut^[7]) (3 * q) : Int) = -81 + 3 ^ 4 * (3 * (a : Int)) := calc
    _ = (scaledShortcut 81)^[7] (81 * ((3 * q : Nat) : Int)) := (iterate_scaled_nat (by decide) 7 (3 * q)).symm
    _ = _ := by rw [right_input, scaledShortcut_affine_translate, show (scaledShortcut 81)^[7] (-213) = -81 by decide,
      show signedShortcutOddCount 81 7 (-213) = 4 by decide]
  constructor
  · have endpoint : ((shortcut^[5]) q : Int) = 4 * (a : Int) + 1 := by
      apply mul_left_cancel₀ (show (81 : Int) ≠ 0 by decide)
      rw [left]
      ring
    exact_mod_cast endpoint
  · have endpoint : ((shortcut^[7]) (3 * q) : Int) = 3 * (a : Int) - 1 := by
      apply mul_left_cancel₀ (show (81 : Int) ≠ 0 by decide)
      rw [right]
      ring
    have cast : ((3 * a - 1 : Nat) : Int) = 3 * (a : Int) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * a), Nat.cast_mul]
      rfl
    rw [← cast] at endpoint
    exact_mod_cast endpoint

#print axioms short_core_shadow_exit

end CollatzResearch
