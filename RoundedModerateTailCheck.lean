import RoundedShortClocks
import ShortcutSix

namespace CollatzResearch

def roundedModerateTailCheck (a B : Nat) : Bool :=
  let n := (2 : Nat) ^ a + B
  if 500 ≤ n ∧ n % 3 ≠ 0 then
    shortcutHitsOne a B || shortcutSixHitsSmall 91 n
  else
    true

theorem roundedModerateTailCheck_sound {a B : Nat}
    (large : 500 ≤ (2 : Nat) ^ a + B) (unit : (2 ^ a + B) % 3 ≠ 0)
    (checked : roundedModerateTailCheck a B = true) :
    shortcutHitsOne a B = true ∨
      ∃ t ≤ 546, 0 < (shortcut^[t]) (2 ^ a + B) ∧ (shortcut^[t]) (2 ^ a + B) < 500 := by
  have eligible : 500 ≤ (2 : Nat) ^ a + B ∧ (2 ^ a + B) % 3 ≠ 0 := ⟨large, unit⟩
  have success : (shortcutHitsOne a B || shortcutSixHitsSmall 91 (2 ^ a + B)) = true := by
    simpa only [roundedModerateTailCheck, if_pos eligible] using checked
  rcases Bool.or_eq_true_iff.mp success with hits | drops
  · exact Or.inl hits
  · exact Or.inr (shortcutSixHitsSmall_sound drops)

abbrev CheckedModerateTailColumn (a : Nat) : Prop :=
  ∀ B : Fin 194, roundedModerateTailCheck a (2 * B.val + 1) = true

theorem roundedModerateTailColumn_sound {a B : Nat}
    (checked : CheckedModerateTailColumn a) (odd : B % 2 = 1) (small : B < 389) :
    roundedModerateTailCheck a B = true := by
  have individual := checked ⟨B / 2, by omega⟩
  change roundedModerateTailCheck a (2 * (B / 2) + 1) = true at individual
  rwa [show 2 * (B / 2) + 1 = B by omega] at individual

#print axioms roundedModerateTailCheck_sound
#print axioms roundedModerateTailColumn_sound

end CollatzResearch
