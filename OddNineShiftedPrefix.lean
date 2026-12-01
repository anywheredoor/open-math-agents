import OddNineTriplingPrefixes

namespace CollatzResearch

private theorem shifted_five_cofactor_walk (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (512 * t + 177) = label (81 * t + 29) :=
  (checkedPath_sound label halve odd_step (start := (512, 177)) (finish := (144, 50))
    (word := [.odd, .half, .odd, .half, .half]) (by decide) t).trans
    (checkedPath_sound label halve odd_step (start := (144, 50)) (finish := (81, 29))
      (word := [.half, .odd, .half, .odd]) (by decide) t)

private theorem shifted_five_prefix_walk (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (1536 * t + 531) = label (576 * t + 199) :=
  (checkedPath_sound label halve odd_step (start := (1536, 531)) (finish := (3456, 1196))
    (word := [.odd, .odd]) (by decide) t).trans
    (checkedPath_sound label halve odd_step (start := (3456, 1196)) (finish := (576, 199))
      (word := [.half, .half, .inverseOdd]) (by decide) t)

private theorem shifted_five_rebase {w : Nat} (depth : 32 ∣ w) (bits : w % 81 = 5) :
    w / 32 = 81 * ((w / 32) / 81) + 28 := by
  let v := w / 32
  have w_form : w = 32 * v := by
    have clean := Nat.mod_eq_zero_of_dvd depth
    omega
  have image : 32 * v ≡ 5 [MOD 81] := by
    rw [← w_form]
    exact bits
  have inverse : 38 * 32 ≡ 1 [MOD 81] := by decide
  have reduced := image.mul_left 38
  rw [← Nat.mul_assoc] at reduced
  have rem : v ≡ 28 [MOD 81] := by
    have check : 38 * 5 ≡ 28 [MOD 81] := by decide
    simpa only [Nat.one_mul] using ((inverse.mul_right v).symm.trans (reduced.trans check))
  change v % 81 = 28 at rem
  omega

/-- The depth-five prefix compares with the triple of a partner on a smaller shifted arm. -/
theorem odd_nine_triple_depth_five_comparison (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {p w : Nat}
    (scale : 9 * p + 23 = 64 * w) (depth : 32 ∣ w) (bits : w % 81 = 5) :
    ∃ q, q % 2 = 1 ∧ 81 * q = 16 * w + 1 ∧
      label (3 * q) = label (p / 32) ∧ label q = label (w / 32 + 1) := by
  let t := (w / 32) / 81
  have core : w / 32 = 81 * t + 28 := shifted_five_rebase depth bits
  have w_form : w = 2592 * t + 896 := calc
    _ = 32 * (w / 32) := (Nat.div_mul_cancel depth).symm.trans (Nat.mul_comm _ _)
    _ = _ := by rw [core]; ring
  have p_exact : p = 32 * (576 * t + 199) + 1 := by
    have packed : 9 * (32 * (576 * t + 199) + 1) + 23 = 64 * (2592 * t + 896) := by ring
    rw [← w_form] at packed
    exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel (scale.trans packed.symm))
  have p_form : p / 32 = 576 * t + 199 := by
    rw [p_exact]
    simp [Nat.mul_add_div]
  have target : w / 32 + 1 = 81 * t + 29 := by rw [core]
  have parity : (512 * t + 177) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show 512 % 2 = 0 by decide]
    simp
  have size : 81 * (512 * t + 177) = 16 * w + 1 := by rw [w_form]; ring
  refine ⟨512 * t + 177, parity, size, ?_, ?_⟩
  · rw [p_form, show 3 * (512 * t + 177) = 1536 * t + 531 by ring]
    exact shifted_five_prefix_walk label halve odd_step t
  · rw [target]
    exact shifted_five_cofactor_walk label halve odd_step t

#print axioms odd_nine_triple_depth_five_comparison

end CollatzResearch
