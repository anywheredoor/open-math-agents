import RoundedShortClocks

namespace CollatzResearch

private theorem tiny_core_hit_table : ∀ b : Fin 21, shortcutHitsOne 14 (b.val + 1) = true := by decide

theorem rounded_tiny_core_hits_one {B : Nat} (positive : 0 < B) (small : B < 22) :
    shortcutHitsOne 14 B = true := by
  have hit := tiny_core_hit_table ⟨B - 1, by omega⟩
  change shortcutHitsOne 14 (B - 1 + 1) = true at hit
  rwa [Nat.sub_add_cancel positive] at hit

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1000000 in
private theorem short_tiny_core_lift_table : ∀ a : Fin 14, ∀ b : Fin 21,
    shortcutHitsOne 102 (2 ^ a.val + (b.val + 1)) = true := by decide

/-- The binary lift of a tiny core converges even when the numerator
clock ends before the core reaches the one-two cycle. -/
theorem rounded_short_tiny_core_lift_hits_one {B a : Nat}
    (positive : 0 < B) (small : B < 22) (short : a < 14) :
    shortcutHitsOne 102 (2 ^ a + B) = true := by
  have hit := short_tiny_core_lift_table ⟨a, short⟩ ⟨B - 1, by omega⟩
  change shortcutHitsOne 102 (2 ^ a + (B - 1 + 1)) = true at hit
  rwa [Nat.sub_add_cancel positive] at hit

#print axioms rounded_tiny_core_hits_one
#print axioms rounded_short_tiny_core_lift_hits_one

end CollatzResearch
