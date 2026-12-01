import RoundedModerateTailCert.B32At000To097
import RoundedModerateTailCert.B32At097To194

namespace CollatzResearch

theorem moderateTailColumn32 : CheckedModerateTailColumn 32 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn32At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 32 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn32At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 32 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
