import RoundedModerateTailCert.B33At000To097
import RoundedModerateTailCert.B33At097To194

namespace CollatzResearch

theorem moderateTailColumn33 : CheckedModerateTailColumn 33 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn33At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 33 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn33At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 33 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
