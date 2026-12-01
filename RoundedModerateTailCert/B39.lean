import RoundedModerateTailCert.B39At000To097
import RoundedModerateTailCert.B39At097To145
import RoundedModerateTailCert.B39At145To194

namespace CollatzResearch

theorem moderateTailColumn39 : CheckedModerateTailColumn 39 := by
  intro i
  by_cases before_97 : i.val < 97
  · have checked := moderateTailColumn39At0To97 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 39 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    by_cases before_145 : i.val < 145
    · have checked := moderateTailColumn39At97To145 ⟨i.val - 97, by omega⟩
      change roundedModerateTailCheck 39 (2 * (i.val - 97 + 97) + 1) = true at checked
      rwa [show i.val - 97 + 97 = i.val by omega] at checked
    · skip
      have checked := moderateTailColumn39At145To194 ⟨i.val - 145, by omega⟩
      change roundedModerateTailCheck 39 (2 * (i.val - 145 + 145) + 1) = true at checked
      rwa [show i.val - 145 + 145 = i.val by omega] at checked

end CollatzResearch
