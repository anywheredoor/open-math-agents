import RoundedModerateTailCert.B61At000To048
import RoundedModerateTailCert.B61At048To097
import RoundedModerateTailCert.B61At097To145
import RoundedModerateTailCert.B61At145To194

namespace CollatzResearch

theorem moderateTailColumn61 : CheckedModerateTailColumn 61 := by
  intro i
  by_cases before_48 : i.val < 48
  · have checked := moderateTailColumn61At0To48 ⟨i.val - 0, by omega⟩
    change roundedModerateTailCheck 61 (2 * (i.val - 0 + 0) + 1) = true at checked
    rwa [show i.val - 0 + 0 = i.val by omega] at checked
  · skip
    by_cases before_97 : i.val < 97
    · have checked := moderateTailColumn61At48To97 ⟨i.val - 48, by omega⟩
      change roundedModerateTailCheck 61 (2 * (i.val - 48 + 48) + 1) = true at checked
      rwa [show i.val - 48 + 48 = i.val by omega] at checked
    · skip
      by_cases before_145 : i.val < 145
      · have checked := moderateTailColumn61At97To145 ⟨i.val - 97, by omega⟩
        change roundedModerateTailCheck 61 (2 * (i.val - 97 + 97) + 1) = true at checked
        rwa [show i.val - 97 + 97 = i.val by omega] at checked
      · skip
        have checked := moderateTailColumn61At145To194 ⟨i.val - 145, by omega⟩
        change roundedModerateTailCheck 61 (2 * (i.val - 145 + 145) + 1) = true at checked
        rwa [show i.val - 145 + 145 = i.val by omega] at checked

end CollatzResearch
