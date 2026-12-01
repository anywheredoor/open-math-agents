import RoundedModerateTailCert.B17Lower
import RoundedModerateTailCert.B17Upper

namespace CollatzResearch

theorem moderateTailColumn17 : CheckedModerateTailColumn 17 := by
  intro i
  by_cases lower : i.val < 97
  · exact moderateTailColumn17Lower ⟨i.val, lower⟩
  · have upper := moderateTailColumn17Upper ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 17 (2 * (i.val - 97 + 97) + 1) = true at upper
    rwa [show i.val - 97 + 97 = i.val by omega] at upper

end CollatzResearch
