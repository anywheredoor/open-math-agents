import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn61At48To97 : ∀ i : Fin 49,
    roundedModerateTailCheck 61 (2 * (i.val + 48) + 1) = true := by decide

end CollatzResearch
