import RoundedModerateTailCert.B48At000To097
import RoundedModerateTailCert.B48At097To194

namespace CollatzResearch

theorem moderateTailColumn48 : CheckedModerateTailColumn 48 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn48At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 48 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn48At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 48 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
