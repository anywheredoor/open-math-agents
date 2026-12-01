import RoundedModerateTailCert.B58At000To048
import RoundedModerateTailCert.B58At048To097
import RoundedModerateTailCert.B58At097To145
import RoundedModerateTailCert.B58At145To194

namespace CollatzResearch

theorem moderateTailColumn58 : CheckedModerateTailColumn 58 := by
  intro i
  by_cases before_48 : i.val < 48
  · have checked := moderateTailColumn58At0To48 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 58 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    by_cases before_97 : i.val < 97
    · have checked := moderateTailColumn58At48To97 ⟨i.val - 48, by omega⟩
      change roundedModerateTailCheck 58 (2 * (i.val - 48 + 48) + 1) = true at checked
      rwa [show i.val - 48 + 48 = i.val by omega] at checked
    · skip
      by_cases before_145 : i.val < 145
      · have checked := moderateTailColumn58At97To145 ⟨i.val - 97, by omega⟩
        change roundedModerateTailCheck 58 (2 * (i.val - 97 + 97) + 1) = true at checked
        rwa [show i.val - 97 + 97 = i.val by omega] at checked
      · skip
        have checked := moderateTailColumn58At145To194 ⟨i.val - 145, by omega⟩
        change roundedModerateTailCheck 58 (2 * (i.val - 145 + 145) + 1) = true at checked
        rwa [show i.val - 145 + 145 = i.val by omega] at checked

end CollatzResearch
