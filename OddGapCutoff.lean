import EvenOppositeOffsetCriterion
import OddNineOffsetCriterion
import OddGapDirectReduction

namespace CollatzResearch

/-- Every gap-three input used to compare an odd triple against its
successor lies below a uniform linear cutoff in that triple. -/
theorem rising_boundary_converges_from_bounded_odd_gap (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat)
    (ranked : ∀ x, x % 18 = 17 → x ≤ 65208 * (6 * k + 3) → label (x + 3) = true → label x = true)
    (good : label (6 * k + 4) = true) : label (6 * k + 3) = true := by
  refine rising_boundary_converges_from_bounded_even_offsets label halve odd_step k ?_ good
  intro a positive even bound upper
  let j := a / 2
  have form : a = 2 * j := by omega
  have j_pos : 0 < j := by omega
  have cap : 9 * (j - 1) + 8 ≤ 143 * (6 * k + 3) := by omega
  have top := odd_step (3 * j)
  rw [show 2 * (3 * j) + 1 = 3 * a + 1 by omega, show 3 * (3 * j) + 2 = 9 * (j - 1) + 11 by omega] at top
  have bottom := odd_step (3 * j - 1)
  rw [show 2 * (3 * j - 1) + 1 = 3 * a - 1 by omega,
    show 3 * (3 * j - 1) + 2 = 9 * (j - 1) + 8 by omega] at bottom
  apply bottom.trans
  refine offset_nine_transfer_from_odd_bounded label halve odd_step (j - 1) ?_ (top.symm.trans upper)
  intro x residue local_bound
  exact ranked x residue (by omega)

/-- The direct gap comparison and the rising-boundary induction give an exact linear rank. -/
theorem all_true_through_of_direct_gap_rank (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true) (m : Nat)
    (ranked : ∀ x, x % 18 = 17 → 3 * x ≤ 229 * (8 * m + 1) → label (x + 3) = true → label x = true) :
    ∀ x, 0 < x → x ≤ m → label x = true := by
  apply all_true_through_of_no_rising_boundary label halve odd_step base m
  intro q odd bound ⟨bad, good⟩
  let k := (3 * q) / 6
  have form : 3 * q = 6 * k + 3 := by omega
  rw [form] at good bad
  have known := rising_boundary_converges_from_direct_odd_gap label halve odd_step k
    (fun x residue within => ranked x residue (by omega)) good
  rw [known] at bad
  contradiction

/-- The rounded rank is convenient when bounding coefficient ratios. -/
theorem all_true_through_of_bounded_odd_gap (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true) (m : Nat)
    (ranked : ∀ x, x % 18 = 17 → x ≤ 687 * m → label (x + 3) = true → label x = true) :
    ∀ x, 0 < x → x ≤ m → label x = true := by
  intro x positive cap
  exact all_true_through_of_direct_gap_rank label halve odd_step base m
    (fun y residue within => ranked y residue (by omega)) x positive cap

#print axioms rising_boundary_converges_from_bounded_odd_gap
#print axioms all_true_through_of_direct_gap_rank
#print axioms all_true_through_of_bounded_odd_gap

end CollatzResearch
