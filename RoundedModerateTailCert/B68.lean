import RoundedModerateTailCert.B68At000To097
import RoundedModerateTailCert.B68At097To145
import RoundedModerateTailCert.B68At145To194

namespace CollatzResearch

theorem moderateTailColumn68 : CheckedModerateTailColumn 68 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn68At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 68 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    by_cases before_145 : i.val < 145
    · have checked := moderateTailColumn68At97To145 ⟨i.val - 97, by omega⟩
      change roundedModerateTailCheck 68 (2 * (i.val - 97 + 97) + 1) = true at checked
      rwa [show i.val - 97 + 97 = i.val by omega] at checked
    · skip
      have checked := moderateTailColumn68At145To194 ⟨i.val - 145, by omega⟩
      change roundedModerateTailCheck 68 (2 * (i.val - 145 + 145) + 1) = true at checked
      rwa [show i.val - 145 + 145 = i.val by omega] at checked

end CollatzResearch
