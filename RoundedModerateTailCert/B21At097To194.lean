import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn21At97To194 : ∀ i : Fin 97,
    roundedModerateTailCheck 21 (2 * (i.val + 97) + 1) = true := by decide

end CollatzResearch
