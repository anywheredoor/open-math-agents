import Mathlib.Tactic.IntervalCases
import RoundedModerateTailCert.B18
import RoundedModerateTailCert.B19
import RoundedModerateTailCert.B20
import RoundedModerateTailCert.B21
import RoundedModerateTailCert.B22
import RoundedModerateTailCert.B23
import RoundedModerateTailCert.B24
import RoundedModerateTailCert.B25
import RoundedModerateTailCert.B26
import RoundedModerateTailCert.B27
import RoundedModerateTailCert.B28
import RoundedModerateTailCert.B29
import RoundedModerateTailCert.B30
import RoundedModerateTailCert.B31
import RoundedModerateTailCert.B32
import RoundedModerateTailCert.B33
import RoundedModerateTailCert.B34
import RoundedModerateTailCert.B35
import RoundedModerateTailCert.B36
import RoundedModerateTailCert.B37
import RoundedModerateTailCert.B38
import RoundedModerateTailCert.B39
import RoundedModerateTailCert.B40
import RoundedModerateTailCert.B41
import RoundedModerateTailCert.B42
import RoundedModerateTailCert.B43
import RoundedModerateTailCert.B44
import RoundedModerateTailCert.B45
import RoundedModerateTailCert.B46
import RoundedModerateTailCert.B47
import RoundedModerateTailCert.B48
import RoundedModerateTailCert.B49
import RoundedModerateTailCert.B50
import RoundedModerateTailCert.B51
import RoundedModerateTailCert.B52
import RoundedModerateTailCert.B53
import RoundedModerateTailCert.B54
import RoundedModerateTailCert.B55
import RoundedModerateTailCert.B56
import RoundedModerateTailCert.B57
import RoundedModerateTailCert.B58
import RoundedModerateTailCert.B59
import RoundedModerateTailCert.B60
import RoundedModerateTailCert.B61
import RoundedModerateTailCert.B62
import RoundedModerateTailCert.B63
import RoundedModerateTailCert.B64
import RoundedModerateTailCert.B65
import RoundedModerateTailCert.B66
import RoundedModerateTailCert.B67
import RoundedModerateTailCert.B68
import RoundedModerateTailCert.B69
import RoundedModerateTailCert.B70
import RoundedModerateTailCert.B71
import RoundedModerateTailCert.B72
import RoundedModerateTailCert.B73
import RoundedModerateTailCert.B74
import RoundedModerateTailCert.B75
import RoundedModerateTailCert.B76
import RoundedModerateTailCert.B77
import RoundedModerateTailCert.B78
import RoundedModerateTailCert.B79
import RoundedModerateTailCert.B80
import RoundedModerateTailCert.B81
import RoundedModerateTailCert.B82
import RoundedModerateTailCert.B83
import RoundedModerateTailCert.B84
import RoundedModerateTailCert.B85
import RoundedModerateTailCert.B86
import RoundedModerateTailCert.B87
import RoundedModerateTailCert.B88
import RoundedModerateTailCert.B89
import RoundedModerateTailCert.B90

namespace CollatzResearch

theorem checked_moderate_tail_later {a : Nat} (lower : 18 ≤ a) (upper : a < 91) :
    CheckedModerateTailColumn a := by
  interval_cases a
  · exact moderateTailColumn18
  · exact moderateTailColumn19
  · exact moderateTailColumn20
  · exact moderateTailColumn21
  · exact moderateTailColumn22
  · exact moderateTailColumn23
  · exact moderateTailColumn24
  · exact moderateTailColumn25
  · exact moderateTailColumn26
  · exact moderateTailColumn27
  · exact moderateTailColumn28
  · exact moderateTailColumn29
  · exact moderateTailColumn30
  · exact moderateTailColumn31
  · exact moderateTailColumn32
  · exact moderateTailColumn33
  · exact moderateTailColumn34
  · exact moderateTailColumn35
  · exact moderateTailColumn36
  · exact moderateTailColumn37
  · exact moderateTailColumn38
  · exact moderateTailColumn39
  · exact moderateTailColumn40
  · exact moderateTailColumn41
  · exact moderateTailColumn42
  · exact moderateTailColumn43
  · exact moderateTailColumn44
  · exact moderateTailColumn45
  · exact moderateTailColumn46
  · exact moderateTailColumn47
  · exact moderateTailColumn48
  · exact moderateTailColumn49
  · exact moderateTailColumn50
  · exact moderateTailColumn51
  · exact moderateTailColumn52
  · exact moderateTailColumn53
  · exact moderateTailColumn54
  · exact moderateTailColumn55
  · exact moderateTailColumn56
  · exact moderateTailColumn57
  · exact moderateTailColumn58
  · exact moderateTailColumn59
  · exact moderateTailColumn60
  · exact moderateTailColumn61
  · exact moderateTailColumn62
  · exact moderateTailColumn63
  · exact moderateTailColumn64
  · exact moderateTailColumn65
  · exact moderateTailColumn66
  · exact moderateTailColumn67
  · exact moderateTailColumn68
  · exact moderateTailColumn69
  · exact moderateTailColumn70
  · exact moderateTailColumn71
  · exact moderateTailColumn72
  · exact moderateTailColumn73
  · exact moderateTailColumn74
  · exact moderateTailColumn75
  · exact moderateTailColumn76
  · exact moderateTailColumn77
  · exact moderateTailColumn78
  · exact moderateTailColumn79
  · exact moderateTailColumn80
  · exact moderateTailColumn81
  · exact moderateTailColumn82
  · exact moderateTailColumn83
  · exact moderateTailColumn84
  · exact moderateTailColumn85
  · exact moderateTailColumn86
  · exact moderateTailColumn87
  · exact moderateTailColumn88
  · exact moderateTailColumn89
  · exact moderateTailColumn90

#print axioms checked_moderate_tail_later

end CollatzResearch
