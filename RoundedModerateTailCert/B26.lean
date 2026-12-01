import RoundedModerateTailCert.B26At000To097
import RoundedModerateTailCert.B26At097To194

namespace CollatzResearch

theorem moderateTailColumn26 : CheckedModerateTailColumn 26 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn26At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 26 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn26At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 26 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
