import BasinVariation
import Mathlib.Data.Nat.ModEq

namespace CollatzResearch

def triplingDisagreement (label : Nat → Bool) (q : Nat) : Prop := label q ≠ label (3 * q)

theorem mixed_zero_iff_four (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat) (agree : label k = label (3 * k)) :
    mixedTriple label (3 * k) ↔ mixedTriple label (4 * k) := by
  have left : label (4 * k) = label (3 * k) := by
    rw [show 4 * k = 2 * (2 * k) by omega, halve, halve, agree]
  have right : label (4 * k + 1) = label (3 * k + 1) := by
    rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, odd,
      show 3 * (2 * k) + 2 = 2 * (3 * k + 1) by omega, halve]
  have middle : label (3 * (4 * k) + 2) = label (3 * (3 * k) + 2) := by
    rw [show 3 * (4 * k) + 2 = 2 * (2 * (3 * k) + 1) by omega, halve, odd]
  unfold mixedTriple
  rw [left, right, middle]

theorem mixed_two_iff_odd (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat) (agree : label (k + 1) = label (3 * (k + 1))) :
    mixedTriple label (3 * k + 2) ↔ mixedTriple label (2 * k + 1) := by
  have right : label (2 * k + 1 + 1) = label (3 * k + 2 + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, halve, agree]
    exact congrArg label (by omega)
  have middle : label (3 * (2 * k + 1) + 2) = label (3 * (3 * k + 2) + 2) := by
    rw [show 3 * (2 * k + 1) + 2 = 2 * (3 * k + 2) + 1 by omega, odd]
  unfold mixedTriple
  rw [odd k, right, middle]

theorem mixed_one_has_tripling_disagreement (label : Nat → Bool)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat) (mixed : mixedTriple label (3 * k + 1)) : triplingDisagreement label (2 * k + 1) := by
  unfold triplingDisagreement
  rw [odd k, show 3 * (2 * k + 1) = 2 * (3 * k + 1) + 1 by omega, odd]
  rw [← show 3 * k + 1 + 1 = 3 * k + 2 by omega, ← mixed.1]
  exact mixed.2

/-- The mixed-index transfer with the residue-one exit omitted. -/
def mixedForward (n : Nat) : Option Nat :=
  if n % 3 = 0 then some (4 * (n / 3))
  else if n % 3 = 2 then some (2 * (n / 3) + 1)
  else none

/-- The inverse on the disjoint images of the two forward branches. -/
def mixedBackward (n : Nat) : Option Nat :=
  if n % 2 = 1 then some (3 * (n / 2) + 2)
  else if n % 4 = 0 then some (3 * (n / 4))
  else none

theorem mixed_backward_of_forward {n m : Nat} (step : mixedForward n = some m) :
    mixedBackward m = some n := by
  by_cases a : n % 3 = 0
  · have fit : m = 4 * (n / 3) := by
      symm
      simpa only [mixedForward, if_pos a, Option.some.injEq] using step
    have even : m % 2 ≠ 1 := by omega
    have four : m % 4 = 0 := by omega
    simp only [mixedBackward, if_neg even, if_pos four, Option.some.injEq]
    omega
  · by_cases b : n % 3 = 2
    · have fit : m = 2 * (n / 3) + 1 := by
        symm
        simpa only [mixedForward, if_neg a, if_pos b, Option.some.injEq] using step
      have odd : m % 2 = 1 := by omega
      simp only [mixedBackward, if_pos odd, Option.some.injEq]
      omega
    · simp [mixedForward, a, b] at step

theorem mixed_forward_of_backward {n m : Nat} (step : mixedBackward n = some m) :
    mixedForward m = some n := by
  by_cases a : n % 2 = 1
  · have fit : m = 3 * (n / 2) + 2 := by
      symm
      simpa only [mixedBackward, if_pos a, Option.some.injEq] using step
    have two : m % 3 = 2 := by omega
    simp only [mixedForward, if_neg (show m % 3 ≠ 0 by omega), if_pos two, Option.some.injEq]
    omega
  · by_cases b : n % 4 = 0
    · have fit : m = 3 * (n / 4) := by
        symm
        simpa only [mixedBackward, if_neg a, if_pos b, Option.some.injEq] using step
      have zero : m % 3 = 0 := by omega
      simp only [mixedForward, if_pos zero, Option.some.injEq]
      omega
    · simp [mixedBackward, a, b] at step

def mixedForwardCofactor (n : Nat) : Nat :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then 2 * (n / 3) + 1 else n / 3 + 1

def mixedBackwardCofactor (n : Nat) : Nat := if n % 2 = 1 then n / 2 + 1 else n / 4

theorem mixed_forward_or_conflict (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (n : Nat) (mixed : mixedTriple label n) :
    triplingDisagreement label (mixedForwardCofactor n) ∨
      ∃ m, mixedForward n = some m ∧ mixedTriple label m := by
  classical
  by_cases conflict : triplingDisagreement label (mixedForwardCofactor n)
  · exact Or.inl conflict
  · have agree : label (mixedForwardCofactor n) = label (3 * mixedForwardCofactor n) := not_not.mp conflict
    let k := n / 3
    by_cases zero : n % 3 = 0
    · have fit : n = 3 * k := by dsimp [k]; omega
      have cofactor : mixedForwardCofactor n = k := by simp [mixedForwardCofactor, zero, k]
      rw [cofactor] at agree
      exact Or.inr ⟨4 * k, by simp [mixedForward, zero, k],
        (mixed_zero_iff_four label halve odd k agree).mp (fit ▸ mixed)⟩
    · by_cases one : n % 3 = 1
      · have fit : n = 3 * k + 1 := by dsimp [k]; omega
        have cofactor : mixedForwardCofactor n = 2 * k + 1 := by simp [mixedForwardCofactor, one, k]
        exact (conflict (cofactor.symm ▸ mixed_one_has_tripling_disagreement label odd k (fit ▸ mixed))).elim
      · have two : n % 3 = 2 := by omega
        have fit : n = 3 * k + 2 := by dsimp [k]; omega
        have cofactor : mixedForwardCofactor n = k + 1 := by simp [mixedForwardCofactor, zero, one, k]
        rw [cofactor] at agree
        exact Or.inr ⟨2 * k + 1, by simp [mixedForward, two, k],
          (mixed_two_iff_odd label halve odd k agree).mp (fit ▸ mixed)⟩

theorem mixed_backward_or_conflict (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (n : Nat) (mixed : mixedTriple label n) :
    triplingDisagreement label (mixedBackwardCofactor n) ∨
      ∃ m, mixedBackward n = some m ∧ mixedTriple label m := by
  classical
  by_cases conflict : triplingDisagreement label (mixedBackwardCofactor n)
  · exact Or.inl conflict
  · have agree : label (mixedBackwardCofactor n) = label (3 * mixedBackwardCofactor n) := not_not.mp conflict
    by_cases parity : n % 2 = 1
    · let k := n / 2
      have fit : n = 2 * k + 1 := by dsimp [k]; omega
      have cofactor : mixedBackwardCofactor n = k + 1 := by simp [mixedBackwardCofactor, parity, k]
      rw [cofactor] at agree
      exact Or.inr ⟨3 * k + 2, by simp [mixedBackward, parity, k],
        (mixed_two_iff_odd label halve odd k agree).mpr (fit ▸ mixed)⟩
    · have even : n % 2 = 0 := by omega
      have shape := mixed_triple_boundary label halve odd mixed
      simp only [if_pos even] at shape
      let k := n / 4
      have fit : n = 4 * k := by have four := shape.1; dsimp [k]; omega
      have cofactor : mixedBackwardCofactor n = k := by simp [mixedBackwardCofactor, parity, k]
      rw [cofactor] at agree
      exact Or.inr ⟨3 * k, by simp [mixedBackward, parity, shape.1, k],
        (mixed_zero_iff_four label halve odd k agree).mpr (fit ▸ mixed)⟩

theorem forward_cofactor_injective_on_residue {n m : Nat} (residue : n % 3 = m % 3)
    (same : mixedForwardCofactor n = mixedForwardCofactor m) : n = m := by
  unfold mixedForwardCofactor at same
  rw [← residue] at same
  split at same
  · omega
  · split at same <;> omega

theorem backward_cofactor_injective_on_branch {n m : Nat}
    (branch : (n % 2 = 1 ∧ m % 2 = 1) ∨ (n % 4 = 0 ∧ m % 4 = 0))
    (same : mixedBackwardCofactor n = mixedBackwardCofactor m) : n = m := by
  rcases branch with ⟨h, he⟩ | ⟨h, he⟩
  · simp only [mixedBackwardCofactor, if_pos h, if_pos he] at same
    omega
  · have hn : n % 2 ≠ 1 := by omega
    have hm : m % 2 ≠ 1 := by omega
    simp only [mixedBackwardCofactor, if_neg hn, if_neg hm] at same
    omega

def partialIterate (step : Nat → Option Nat) (n : Nat) : Nat → Option Nat
  | 0 => some n
  | j + 1 => (step n).bind (fun m => partialIterate step m j)

theorem partial_iterate_injective {step : Nat → Option Nat} {j a b out : Nat}
    (injective : ∀ {x y z}, step x = some z → step y = some z → x = y)
    (first : partialIterate step a j = some out) (second : partialIterate step b j = some out) : a = b := by
  induction j generalizing a b with
  | zero => simp only [partialIterate, Option.some.injEq] at first second; exact first.trans second.symm
  | succ j ih =>
    cases ha : step a with
    | none => simp [partialIterate, ha] at first
    | some x =>
      cases hb : step b with
      | none => simp [partialIterate, hb] at second
      | some y =>
        have hx : partialIterate step x j = some out := by simpa [partialIterate, ha] using first
        have hy : partialIterate step y j = some out := by simpa [partialIterate, hb] using second
        rw [ih hx hy] at ha
        exact injective ha hb

/-- A truncated structural path that stops must have encountered an actual
label disagreement if its starting index was mixed. -/
theorem mixed_conflict_before_stop (label : Nat → Bool) (step : Nat → Option Nat) (cofactor : Nat → Nat)
    (rule : ∀ n, mixedTriple label n → triplingDisagreement label (cofactor n) ∨
      ∃ m, step n = some m ∧ mixedTriple label m)
    {n d : Nat} (mixed : mixedTriple label n) (stop : partialIterate step n d = none) :
    ∃ j < d, ∃ m, partialIterate step n j = some m ∧ triplingDisagreement label (cofactor m) := by
  induction d generalizing n with
  | zero => simp [partialIterate] at stop
  | succ d ih =>
    rcases rule n mixed with here | ⟨m, edge, next⟩
    · exact ⟨0, by omega, n, rfl, here⟩
    · have stopped : partialIterate step m d = none := by simpa [partialIterate, edge] using stop
      obtain ⟨j, small, x, trace, conflict⟩ := ih next stopped
      exact ⟨j + 1, by omega, x, by simpa [partialIterate, edge] using trace, conflict⟩

end CollatzResearch

#print axioms CollatzResearch.mixed_forward_or_conflict
#print axioms CollatzResearch.mixed_backward_or_conflict
#print axioms CollatzResearch.partial_iterate_injective
#print axioms CollatzResearch.mixed_conflict_before_stop
