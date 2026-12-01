import RoundedModerateTailCert.B24At000To097
import RoundedModerateTailCert.B24At097To194

namespace CollatzResearch

theorem moderateTailColumn24 : CheckedModerateTailColumn 24 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn24At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 24 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn24At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 24 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
