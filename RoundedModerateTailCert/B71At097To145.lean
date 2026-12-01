import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn71At97To145 : ∀ i : Fin 48,
    roundedModerateTailCheck 71 (2 * (i.val + 97) + 1) = true := by decide

end CollatzResearch
