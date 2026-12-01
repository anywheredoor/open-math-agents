import PowerOffsetDirectMeeting

namespace CollatzResearch

def powerOffsetDirectMeetingClassCount (v t limit : Nat) : Nat :=
  ((List.range (2 ^ (t - (v + 1)))).filter (powerOffsetDirectMeetingWithHigherPower v t limit)).length

section
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem power_offset_direct_meeting_count_valuation_four :
    powerOffsetDirectMeetingClassCount 4 12 4 = 15 := by decide

theorem power_offset_direct_meeting_count_valuation_six :
    powerOffsetDirectMeetingClassCount 6 12 4 = 11 := by decide

theorem power_offset_direct_meeting_count_valuation_ten :
    powerOffsetDirectMeetingClassCount 10 17 4 = 2 := by decide

end

#print axioms power_offset_direct_meeting_count_valuation_four
#print axioms power_offset_direct_meeting_count_valuation_six
#print axioms power_offset_direct_meeting_count_valuation_ten

end CollatzResearch
