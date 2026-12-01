import RoundedModerateTailCheck

namespace CollatzResearch

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem moderateTailColumn15 : CheckedModerateTailColumn 15 := by decide

end CollatzResearch
