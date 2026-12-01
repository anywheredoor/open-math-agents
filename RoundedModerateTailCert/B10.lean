import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn10 : CheckedModerateTailColumn 10 := by decide

end CollatzResearch
