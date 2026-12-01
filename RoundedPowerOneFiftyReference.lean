import RoundedPowerOneSignedDescent

namespace CollatzResearch

set_option maxRecDepth 4500 in
theorem power_one_fifty_clock_minus_one_reference : PowerOneMinusOneReference 10 14 30 3 := by
  unfold PowerOneMinusOneReference
  decide

#print axioms power_one_fifty_clock_minus_one_reference

end CollatzResearch
