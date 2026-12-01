import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn12 : CheckedModerateTailColumn 12 := by decide

end CollatzResearch
