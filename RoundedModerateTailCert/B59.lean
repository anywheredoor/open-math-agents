import RoundedModerateTailCert.B59At000To048
import RoundedModerateTailCert.B59At048To097
import RoundedModerateTailCert.B59At097To145
import RoundedModerateTailCert.B59At145To194

namespace CollatzResearch

theorem moderateTailColumn59 : CheckedModerateTailColumn 59 := by
  intro i
  by_cases before_48 : i.val < 48
  · have checked := moderateTailColumn59At0To48 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 59 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    by_cases before_97 : i.val < 97
    · have checked := moderateTailColumn59At48To97 ⟨i.val - 48, by omega⟩
      change roundedModerateTailCheck 59 (2 * (i.val - 48 + 48) + 1) = true at checked
      rwa [show i.val - 48 + 48 = i.val by omega] at checked
    · skip
      by_cases before_145 : i.val < 145
      · have checked := moderateTailColumn59At97To145 ⟨i.val - 97, by omega⟩
        change roundedModerateTailCheck 59 (2 * (i.val - 97 + 97) + 1) = true at checked
        rwa [show i.val - 97 + 97 = i.val by omega] at checked
      · skip
        have checked := moderateTailColumn59At145To194 ⟨i.val - 145, by omega⟩
        change roundedModerateTailCheck 59 (2 * (i.val - 145 + 145) + 1) = true at checked
        rwa [show i.val - 145 + 145 = i.val by omega] at checked

end CollatzResearch
