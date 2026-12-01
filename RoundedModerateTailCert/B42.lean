import RoundedModerateTailCert.B42At000To097
import RoundedModerateTailCert.B42At097To194

namespace CollatzResearch

theorem moderateTailColumn42 : CheckedModerateTailColumn 42 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn42At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 42 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn42At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 42 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
