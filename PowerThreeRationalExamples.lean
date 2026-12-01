import ScaledShortcut

namespace CollatzResearch

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem seven_over_three_power_fifty_six_values :
    (scaledShortcut ((3 : Int) ^ 56))^[83] 7 = (3 : Int) ^ 56 * 1759 ∧
    ((scaledShortcut ((3 : Int) ^ 56))^[82] 7) % (3 : Int) ^ 56 ≠ 0 := by
  decide

/-- The first integer of a relevant rational cofactor can exceed the
small-core cutoff 500. -/
theorem seven_over_three_power_fifty_six_first_integer :
    (scaledShortcut ((3 : Int) ^ 56))^[83] 7 = (3 : Int) ^ 56 * 1759 ∧
    ∀ t < 83, ¬ (3 : Int) ^ 56 ∣ (scaledShortcut ((3 : Int) ^ 56))^[t] 7 := by
  obtain ⟨integer, preceding⟩ := seven_over_three_power_fifty_six_values
  refine ⟨integer, ?_⟩
  intro t earlier divides
  let q := (3 : Int) ^ 56
  obtain ⟨z, hz⟩ := divides
  have reaches : (scaledShortcut q)^[82] 7 = q * (scaledShortcut 1)^[82 - t] z := calc
    _ = (scaledShortcut q)^[82 - t + t] 7 := by rw [Nat.sub_add_cancel (by omega : t ≤ 82)]
    _ = (scaledShortcut q)^[82 - t] (q * z) := by rw [Function.iterate_add_apply, hz]
    _ = _ := by
      simpa only [mul_one] using (iterate_scaledShortcut_mul (q := 1) (r := q) (by decide) (by decide) (82 - t) z)
  exact preceding (Int.emod_eq_zero_of_dvd ⟨_, reaches⟩)

#print axioms seven_over_three_power_fifty_six_first_integer

end CollatzResearch
