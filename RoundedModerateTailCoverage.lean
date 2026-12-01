import RoundedModerateTailFirst
import RoundedModerateTailCert.B16
import RoundedModerateTailCert.B17
import RoundedModerateTailLater

namespace CollatzResearch

/-- All positive odd cores below 389 with fewer than ninety-one binary
clocks remaining pass the finite comparison check. -/
theorem checked_rounded_moderate_short_tail {a B : Nat} (clock : a < 91)
    (odd : B % 2 = 1) (small : B < 389) : roundedModerateTailCheck a B = true := by
  by_cases tiny : a < 7
  · have binary : (2 : Nat) ^ a ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : a ≤ 6)
    have below : ¬ (500 ≤ (2 : Nat) ^ a + B ∧ (2 ^ a + B) % 3 ≠ 0) := by omega
    simp only [roundedModerateTailCheck, if_neg below]
  · by_cases later : 18 ≤ a
    · exact roundedModerateTailColumn_sound (checked_moderate_tail_later later clock) odd small
    · by_cases before16 : a < 16
      · exact roundedModerateTailColumn_sound (checked_moderate_tail_first (by omega) before16) odd small
      · by_cases at_sixteen : a = 16
        · rw [at_sixteen]
          exact roundedModerateTailColumn_sound moderateTailColumn16 odd small
        · have at_seventeen : a = 17 := by omega
          rw [at_seventeen]
          exact roundedModerateTailColumn_sound moderateTailColumn17 odd small

#print axioms checked_rounded_moderate_short_tail

end CollatzResearch
