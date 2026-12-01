import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn52At0To48 : ∀ i : Fin 48,
    roundedModerateTailCheck 52 (2 * (i.val + 0) + 1) = true := by decide

end CollatzResearch
