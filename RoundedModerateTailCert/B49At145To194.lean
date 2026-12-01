import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn49At145To194 : ∀ i : Fin 49,
    roundedModerateTailCheck 49 (2 * (i.val + 145) + 1) = true := by decide

end CollatzResearch
