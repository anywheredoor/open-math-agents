import UnitTripling
import Mathlib.Tactic.Ring

namespace CollatzResearch

def signedAffineValue (branch : AffineBranch) (t : ℤ) : ℤ :=
  (branch.1 : ℤ) * t + branch.2

/-- The guards and equalities of a checked ordinary move also hold at an
integer parameter, including a negative one. -/
theorem checked_move_signed_sound (label : ℤ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {start finish : AffineBranch} {move : OrbitMove}
    (accepted : checkedMove start move = some finish) (t : ℤ) :
    label (signedAffineValue start t) = label (signedAffineValue finish t) := by
  obtain ⟨a, b⟩ := start
  cases move with
  | half =>
    by_cases guard : a % 2 = 0 ∧ b % 2 = 0
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change label ((a : ℤ) * t + b) = label ((↑(a / 2) : ℤ) * t + ↑(b / 2))
      have ha : (a : ℤ) = 2 * ↑(a / 2) := by omega
      have hb : (b : ℤ) = 2 * ↑(b / 2) := by omega
      rw [ha, hb, show 2 * ↑(a / 2) * t + 2 * ↑(b / 2) =
        2 * (↑(a / 2) * t + ↑(b / 2)) by ring, halve]
    · simp [checkedMove, guard] at accepted
  | odd =>
    by_cases guard : a % 2 = 0 ∧ b % 2 = 1
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change label ((a : ℤ) * t + b) = label ((↑(3 * a / 2) : ℤ) * t + ↑((3 * b + 1) / 2))
      have ha : (a : ℤ) = 2 * ↑(a / 2) := by omega
      have hb : (b : ℤ) = 2 * ↑(b / 2) + 1 := by omega
      have hc : (↑(3 * a / 2) : ℤ) = 3 * ↑(a / 2) := by omega
      have hd : (↑((3 * b + 1) / 2) : ℤ) = 3 * ↑(b / 2) + 2 := by omega
      calc
        _ = label (2 * (↑(a / 2) * t + ↑(b / 2)) + 1) := by congr 1; rw [ha, hb]; ring
        _ = label (3 * (↑(a / 2) * t + ↑(b / 2)) + 2) := odd _
        _ = _ := by congr 1; rw [hc, hd]; ring
    · simp [checkedMove, guard] at accepted
  | inverseOdd =>
    by_cases guard : a % 3 = 0 ∧ b % 3 = 2
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change label ((a : ℤ) * t + b) = label ((↑(2 * a / 3) : ℤ) * t + ↑((2 * b - 1) / 3))
      have ha : (a : ℤ) = 3 * ↑(a / 3) := by omega
      have hb : (b : ℤ) = 3 * ↑(b / 3) + 2 := by omega
      have hc : (↑(2 * a / 3) : ℤ) = 2 * ↑(a / 3) := by omega
      have hd : (↑((2 * b - 1) / 3) : ℤ) = 2 * ↑(b / 3) + 1 := by omega
      calc
        _ = label (3 * (↑(a / 3) * t + ↑(b / 3)) + 2) := by congr 1; rw [ha, hb]; ring
        _ = label (2 * (↑(a / 3) * t + ↑(b / 3)) + 1) := (odd _).symm
        _ = _ := by congr 1; rw [hc, hd]; ring
    · simp [checkedMove, guard] at accepted
  | double =>
    simp only [checkedMove, Option.some.injEq] at accepted
    subst finish
    have evaluate : signedAffineValue (2 * a, 2 * b) t = 2 * signedAffineValue (a, b) t := by
      simp only [signedAffineValue, Nat.cast_mul, Nat.cast_ofNat]
      ring
    exact (show label (2 * signedAffineValue (a, b) t) = _ from halve _).symm.trans
      (congrArg label evaluate.symm)

/-- If an affine comparison fails on a signed lift, one of its recorded
tripling comparisons fails in the same direction on that lift. -/
theorem checked_comparison_signed_failure (label : ℤ → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {start finish : AffineBranch} {word : String} {charges : List AffineBranch}
    (accepted : checkedComparisonWord start word = some (finish, charges)) (t : ℤ)
    (good : label (signedAffineValue start t) = true)
    (bad : label (signedAffineValue finish t) = false) :
    ∃ c ∈ charges, label (signedAffineValue c t) = true ∧
      label (3 * signedAffineValue c t) = false := by
  classical
  by_contra absent
  have preserve : label (signedAffineValue finish t) = true := by
    refine checked_comparison_word_invariant (· ∈ charges)
      (fun c => label (signedAffineValue c t) = true) ?_ ?_ accepted (fun _ m => m) good
    · intro a b move hop good_a
      exact (checked_move_signed_sound label halve odd hop t).symm.trans good_a
    · intro c member good_c
      have triple : signedAffineValue (3 * c.1, 3 * c.2) t = 3 * signedAffineValue c t := by
        simp only [signedAffineValue, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [triple]
      cases status : label (3 * signedAffineValue c t) with
      | true => rfl
      | false => exact False.elim (absent ⟨c, member, good_c, status⟩)
  rw [bad] at preserve
  contradiction

end CollatzResearch

#print axioms CollatzResearch.checked_move_signed_sound
#print axioms CollatzResearch.checked_comparison_signed_failure
