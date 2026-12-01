import RoundedModerateTailCert.B78At000To097
import RoundedModerateTailCert.B78At097To194

namespace CollatzResearch

theorem moderateTailColumn78 : CheckedModerateTailColumn 78 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn78At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 78 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    have checked := moderateTailColumn78At97To194 ⟨i.val - 97, by omega⟩
    change roundedModerateTailCheck 78 (2 * (i.val - 97 + 97) + 1) = true at checked
    rwa [show i.val - 97 + 97 = i.val by omega] at checked

end CollatzResearch
