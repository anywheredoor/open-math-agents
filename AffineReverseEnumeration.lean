import AffineNormalization

namespace CollatzResearch

/-- Reverse an odd shortcut on an affine branch of shifted constants. -/
def undoAffineOdd (branch : AffineBranch) : Option AffineBranch :=
  if branch.1 % 3 = 0 ∧ branch.2 % 3 = 0 then
    some (2 * (branch.1 / 3), 2 * (branch.2 / 3))
  else none

def undoAffineHalf (branch : AffineBranch) : AffineBranch :=
  (2 * branch.1, 2 * branch.2 - 1)

/-- Enumerate affine preimages under prescribed numbers of odd shortcuts
and halvings. The extra fuel makes the computation structurally recursive. -/
def reverseShiftBranches (seed : AffineBranch) : Nat → Nat → Nat → List AffineBranch
  | 0, odds, halves => if odds + halves = 0 then [seed] else []
  | fuel + 1, odds, halves =>
    if odds + halves = 0 then [seed] else
      (match odds with
       | 0 => []
       | s + 1 => (reverseShiftBranches seed fuel s halves).filterMap undoAffineOdd) ++
      (match halves with
       | 0 => []
       | h + 1 => (reverseShiftBranches seed fuel odds h).map undoAffineHalf)

private theorem shifted_value_mod_three {b : AffineBranch} (t : Nat) (slope : b.1 % 3 = 0) :
    affineValue b t % 3 = b.2 % 3 := by
  rw [affineValue, Nat.add_mod, Nat.mul_mod, slope, Nat.zero_mul]
  simp

/-- Reverse enumeration tracks the slope multiplier of every path. -/
theorem reverse_shift_branch_slope {seed b : AffineBranch} {fuel s h : Nat}
    (member : b ∈ reverseShiftBranches seed fuel s h) :
    b.1 * 3 ^ s = seed.1 * 2 ^ (s + h) := by
  induction fuel generalizing s h b with
  | zero =>
    by_cases empty : s + h = 0
    · obtain ⟨rfl, rfl⟩ : s = 0 ∧ h = 0 := by omega
      have same : b = seed := by simpa [reverseShiftBranches] using member
      simp [same]
    · simp [reverseShiftBranches] at member
      omega
  | succ fuel ih =>
    by_cases empty : s + h = 0
    · obtain ⟨rfl, rfl⟩ : s = 0 ∧ h = 0 := by omega
      have same : b = seed := by simpa [reverseShiftBranches] using member
      simp [same]
    · rw [reverseShiftBranches.eq_def] at member
      dsimp only at member
      rw [if_neg empty] at member
      rcases List.mem_append.mp member with odd | half
      · cases s with
        | zero => simp at odd
        | succ s =>
          obtain ⟨p, before, step⟩ := List.mem_filterMap.mp odd
          by_cases valid : p.1 % 3 = 0 ∧ p.2 % 3 = 0
          · have first : b.1 = 2 * (p.1 / 3) := by
              simp [undoAffineOdd, valid] at step
              rw [← step]
            have recover : p.1 / 3 * 3 = p.1 := by omega
            calc
              b.1 * 3 ^ (s + 1) = 2 * (p.1 * 3 ^ s) := by
                rw [first, pow_succ' (3 : Nat), ← Nat.mul_assoc, Nat.mul_assoc 2, recover, Nat.mul_assoc]
              _ = seed.1 * 2 ^ (s + 1 + h) := by
                rw [ih before, show s + 1 + h = s + h + 1 by omega, pow_succ' (2 : Nat), Nat.mul_left_comm]
          · simp [undoAffineOdd, valid] at step
      · cases h with
        | zero => simp at half
        | succ h =>
          obtain ⟨p, before, rfl⟩ := List.mem_map.mp half
          calc
            (undoAffineHalf p).1 * 3 ^ s = 2 * (p.1 * 3 ^ s) := Nat.mul_assoc ..
            _ = seed.1 * 2 ^ (s + (h + 1)) := by
              rw [ih before, ← Nat.add_assoc, pow_succ' (2 : Nat), Nat.mul_left_comm]

/-- Every numeric trace ending in an affine seed is covered by the reverse
enumeration when the seed slope has all ternary factors needed for the
inverse odd steps. Positive seed constants keep all affine inverses natural. -/
theorem reverse_shift_branches_complete {seed : AffineBranch} {t x y s h : Nat}
    (trace : AffineShiftSteps x y s h) (at_seed : affineValue seed t = y) (positive : 0 < seed.2)
    {fuel r : Nat} (enough : s + h ≤ fuel) (reserves : 3 ^ (s + r) ∣ seed.1) :
    ∃ b ∈ reverseShiftBranches seed fuel s h,
      affineValue b t = x ∧ 0 < b.2 ∧ 3 ^ r ∣ b.1 := by
  induction trace generalizing fuel r with
  | done x =>
    refine ⟨seed, ?_, at_seed, positive, by simpa only [Nat.zero_add] using reserves⟩
    cases fuel <;> simp [reverseShiftBranches]
  | @odd x y z s h step rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have more : 3 ^ (s + (r + 1)) ∣ seed.1 := by rw [show s + (r + 1) = s + 1 + r by omega]; exact reserves
      obtain ⟨b, member, value, bp, spare⟩ := ih at_seed (fuel := fuel) (by omega) more
      have multiple : 3 ∣ b.1 := by
        have first : (3 : Nat) ^ 1 ∣ 3 ^ (r + 1) := (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr (by omega)
        exact first.trans spare
      have slope : b.1 % 3 = 0 := by omega
      have bm : b.2 % 3 = 0 := by
        have fit := shifted_value_mod_three t slope
        rw [value] at fit
        omega
      let p : AffineBranch := (2 * (b.1 / 3), 2 * (b.2 / 3))
      have decoded : undoAffineOdd b = some p := by
        simp only [undoAffineOdd, if_pos (show b.1 % 3 = 0 ∧ b.2 % 3 = 0 from ⟨slope, bm⟩), p]
      have slope_recover : 3 * (b.1 / 3) = b.1 := by omega
      have base_recover : 3 * (b.2 / 3) = b.2 := by omega
      have first : 3 * affineValue p t = 2 * y := by
        calc
          3 * affineValue p t = 2 * ((3 * (b.1 / 3)) * t + 3 * (b.2 / 3)) := by
            simp only [p, affineValue, Nat.mul_add]
            ac_rfl
          _ = 2 * y := by rw [slope_recover, base_recover, ← affineValue, value]
      have spare_div : 3 ^ r ∣ b.1 / 3 := by
        rw [pow_succ' (3 : Nat), ← slope_recover,
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at spare
        exact spare
      refine ⟨p, ?_, by omega, ?_, Nat.dvd_mul_left_of_dvd spare_div _⟩
      · rw [reverseShiftBranches.eq_def]
        dsimp only
        rw [if_neg (by omega : s + 1 + h ≠ 0)]
        exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨b, member, decoded⟩)
      · change 0 < 2 * (b.2 / 3)
        omega
  | @half x y z s h step rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨b, member, value, bp, spare⟩ := ih at_seed (fuel := fuel) (by omega) reserves
      have fit : affineValue (undoAffineHalf b) t = x := by
        change 2 * b.1 * t + (2 * b.2 - 1) = x
        change b.1 * t + b.2 = y at value
        rw [Nat.mul_assoc]
        omega
      refine ⟨undoAffineHalf b, ?_, fit, ?_, Nat.dvd_mul_left_of_dvd spare _⟩
      · rw [reverseShiftBranches.eq_def]
        dsimp only
        rw [if_neg (by omega : s + (h + 1) ≠ 0)]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨b, member, rfl⟩)
      · change 0 < 2 * b.2 - 1
        omega

end CollatzResearch

#print axioms CollatzResearch.reverse_shift_branches_complete
#print axioms CollatzResearch.reverse_shift_branch_slope
