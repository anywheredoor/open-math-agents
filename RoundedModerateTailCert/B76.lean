import RoundedModerateTailCert.B76At000To097
import RoundedModerateTailCert.B76At097To194

namespace CollatzResearch

theorem moderateTailColumn76 : CheckedModerateTailColumn 76 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn76At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 76 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn76At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 76 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
