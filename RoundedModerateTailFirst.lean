import RoundedModerateTailCert.B07
import RoundedModerateTailCert.B08
import RoundedModerateTailCert.B09
import RoundedModerateTailCert.B10
import RoundedModerateTailCert.B11
import RoundedModerateTailCert.B12
import RoundedModerateTailCert.B13
import RoundedModerateTailCert.B14
import RoundedModerateTailCert.B15

namespace CollatzResearch

theorem checked_moderate_tail_first {a : Nat} (lower : 7 ≤ a) (upper : a < 16) :
    CheckedModerateTailColumn a := by
  have possible : a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moderateTailColumn07
  · exact moderateTailColumn08
  · exact moderateTailColumn09
  · exact moderateTailColumn10
  · exact moderateTailColumn11
  · exact moderateTailColumn12
  · exact moderateTailColumn13
  · exact moderateTailColumn14
  · exact moderateTailColumn15

#print axioms checked_moderate_tail_first

end CollatzResearch
