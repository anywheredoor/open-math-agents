import RoundedModerateTailCert.B87At000To097
import RoundedModerateTailCert.B87At097To194

namespace CollatzResearch

theorem moderateTailColumn87 : CheckedModerateTailColumn 87 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn87At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 87 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn87At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 87 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
