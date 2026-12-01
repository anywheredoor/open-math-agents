import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn60At48To97 : ∀ i : Fin 49,
    roundedModerateTailCheck 60 (2 * (i.val + 48) + 1) = true := by decide

end CollatzResearch
