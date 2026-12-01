import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn23At0To97 : ∀ i : Fin 97,
    roundedModerateTailCheck 23 (2 * (i.val + 0) + 1) = true := by decide

end CollatzResearch
