import RoundedTernaryOrbit

namespace CollatzResearch

/-- A surviving ceiling offset is at least one. An odd shortcut then
increases it by at most a factor of two, and a halving divides it by two. -/
theorem rounded_survival_has_odd_majority {a d p : Nat}
    (anchor : DyadicTernaryRounded a d p) (first_odd : p % 2 = 1)
    (survives : ∀ t, 0 < t → t ≤ a → (2 : Nat) ^ t * 3 ^ d ≤
      3 ^ oddSteps t p * (3 ^ d * p - 2 ^ a) + 3 ^ d * shortcutAffineIntercept p t) :
    ∀ t, 0 < t → t ≤ a → t < 2 * oddSteps t p := by
  let D := (3 : Nat) ^ d
  let g := D * p - (2 : Nat) ^ a
  let offset (t : Nat) := (3 : Nat) ^ oddSteps t p * g + D * shortcutAffineIntercept p t
  have cap : D * p < 2 ^ a + D := anchor.1
  have Dpos : 0 < D := Nat.pow_pos (by decide)
  have g_small : g < D := by dsimp only [g]; omega
  have upper (j : Nat) (clock : j + 1 ≤ a) :
      offset (j + 1) < (4 : Nat) ^ oddSteps (j + 1) p * D := by
    induction j with
    | zero =>
      change (3 : Nat) ^ oddSteps 1 p * g + D * shortcutAffineIntercept p 1 <
        4 ^ oddSteps 1 p * D
      simp only [oddSteps, shortcutAffineIntercept, Function.iterate_zero_apply, first_odd,
        Nat.zero_add, Nat.reduceEqDiff, if_false, Nat.mul_zero, pow_zero, pow_one]
      rw [Nat.mul_one]
      omega
    | succ j ih =>
      let i := j + 1
      have prev : offset i < (4 : Nat) ^ oddSteps i p * D := ih (by omega)
      have live : (2 : Nat) ^ i * D ≤ offset i := survives i (by dsimp [i]; omega) (by omega)
      change offset (i + 1) < (4 : Nat) ^ oddSteps (i + 1) p * D
      by_cases even : ((shortcut^[i]) p) % 2 = 0
      · have count : oddSteps (i + 1) p = oddSteps i p := by simp only [oddSteps, even, Nat.add_zero]
        have same : shortcutAffineIntercept p (i + 1) = shortcutAffineIntercept p i := by
          simp only [shortcutAffineIntercept, even, if_true]
        simpa only [offset, count, same] using prev
      · have odd : ((shortcut^[i]) p) % 2 = 1 := by omega
        have count : oddSteps (i + 1) p = oddSteps i p + 1 := by simp only [oddSteps, odd]
        have moves : shortcutAffineIntercept p (i + 1) =
            3 * shortcutAffineIntercept p i + 2 ^ i := by
          simp only [shortcutAffineIntercept, if_neg even]
        have next : offset (i + 1) = 3 * offset i + (2 : Nat) ^ i * D := by
          dsimp only [offset]
          rw [count, moves, pow_succ]
          ring
        rw [next, count, pow_succ (4 : Nat) (oddSteps i p)]
        have bound : (4 : Nat) ^ oddSteps i p * 4 * D = 4 * (4 ^ oddSteps i p * D) := by ring
        rw [bound]
        omega
  intro t tick clock
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero tick.ne'
  have low : (2 : Nat) ^ (j + 1) * D ≤ offset (j + 1) := survives _ tick clock
  have high := upper j clock
  have high' : (2 : Nat) ^ (j + 1) * D < (4 : Nat) ^ oddSteps (j + 1) p * D := low.trans_lt high
  have power := Nat.lt_of_mul_lt_mul_right high'
  have binary : (4 : Nat) ^ oddSteps (j + 1) p = 2 ^ (2 * oddSteps (j + 1) p) := by rw [pow_mul]; rfl
  rw [binary] at power
  by_contra! not_majority
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) not_majority)) power

#print axioms rounded_survival_has_odd_majority

end CollatzResearch
