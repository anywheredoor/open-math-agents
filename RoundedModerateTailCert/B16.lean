import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn16 : CheckedModerateTailColumn 16 := by decide

end CollatzResearch
