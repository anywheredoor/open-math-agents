import GrowingResidueTransport
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Positivity

namespace CollatzResearch

/-- Reverse arithmetic after halving the denominator. The second
coordinate is the number of odd inverses. -/
private def zeroShadowParents (halfDenominator : Int) (state : Int × Nat) : List (Int × Nat) :=
  let numerator := state.1 - halfDenominator
  if numerator % 3 = 0 then
    [state, (numerator / 3, state.2 + 1)]
  else [state]

private def zeroShadowReferenceSafe (initialOdd : Nat) (state : Int × Nat) : Bool :=
  let b := state.1
  let aNum := (3 : Int) ^ initialOdd
  let bNum := b * (3 : Int) ^ state.2
  decide (0 ≤ b ∧ (bNum ≤ aNum ∨ (2 < b ∧ bNum < 2 * aNum)))

private def zeroShadowSafeThrough (initialOdd : Nat)
    (states : List (Int × Nat)) : Nat → Bool
  | 0 => states.all (zeroShadowReferenceSafe initialOdd)
  | remaining + 1 =>
      let next := states.flatMap (zeroShadowParents (2 ^ remaining))
      next.all (fun state => decide
        ((2 : Int) ^ remaining * 3 ^ state.2 ≤ 3 ^ initialOdd)) &&
      zeroShadowSafeThrough initialOdd next remaining

def zeroShadowSafe (depth odd : Nat) (offset : Int) : Bool :=
  zeroShadowSafeThrough odd [(offset, 0)] depth

private theorem two_pow_le_three_pow_int (k : Nat) : (2 : Int) ^ k ≤ 3 ^ k :=
  pow_le_pow_left₀ (by decide) (by decide) k

private theorem zero_shadow_parent_bound {remaining count : Nat} {cap : Int} {z s : Int × Nat}
    (count_bound : z.2 ≤ count)
    (lower : (3 : Int) ^ (remaining + 1) ≤ z.1 + (2 : Int) ^ (remaining + 1))
    (upper : z.1 * (3 : Int) ^ z.2 ≤ cap)
    (edge : s ∈ zeroShadowParents (2 ^ remaining) z) :
    s.2 ≤ count + 1 ∧ (3 : Int) ^ remaining ≤ s.1 + 2 ^ remaining ∧
      s.1 * (3 : Int) ^ s.2 ≤ cap := by
  have same_parent : z.2 ≤ count + 1 ∧ (3 : Int) ^ remaining ≤ z.1 + 2 ^ remaining ∧
      z.1 * (3 : Int) ^ z.2 ≤ cap := by
    have scale := two_pow_le_three_pow_int remaining
    have nonnegative : 0 ≤ (3 : Int) ^ remaining := by positivity
    rw [pow_succ, pow_succ] at lower
    exact ⟨by omega, by omega, upper⟩
  by_cases legal : (z.1 - (2 : Int) ^ remaining) % 3 = 0
  · simp only [zeroShadowParents, if_pos legal, List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with same | inv
    · simpa [same] using same_parent
    · subst s
      let q := (z.1 - (2 : Int) ^ remaining) / 3
      have split : 3 * q = z.1 - (2 : Int) ^ remaining := by dsimp [q]; omega
      refine ⟨by change z.2 + 1 ≤ count + 1; omega, ?_, ?_⟩
      · change (3 : Int) ^ remaining ≤ q + 2 ^ remaining
        rw [pow_succ, pow_succ] at lower
        omega
      · change q * (3 : Int) ^ (z.2 + 1) ≤ cap
        have power_nonneg : 0 ≤ (3 : Int) ^ z.2 := by positivity
        calc
          _ = (3 * q) * (3 : Int) ^ z.2 := by rw [pow_succ]; ac_rfl
          _ ≤ z.1 * (3 : Int) ^ z.2 := mul_le_mul_of_nonneg_right (by
            rw [split]
            have pos : 0 ≤ (2 : Int) ^ remaining := by positivity
            omega) power_nonneg
          _ ≤ cap := upper
  · simp only [zeroShadowParents, if_neg legal, List.mem_singleton] at edge
    simpa [edge] using same_parent

private theorem zero_shadow_safe_all_odd_aux (depth remaining count : Nat) (cap : Int)
    (depth_eq : remaining + count = depth) (cap_le : cap ≤ (3 : Int) ^ depth)
    (states : List (Int × Nat))
    (bounded : ∀ s ∈ states, s.2 ≤ count ∧ (3 : Int) ^ remaining ≤ s.1 + 2 ^ remaining ∧
      s.1 * (3 : Int) ^ s.2 ≤ cap) :
    zeroShadowSafeThrough depth states remaining = true := by
  induction remaining generalizing count states with
  | zero =>
    apply List.all_eq_true.mpr
    intro s member
    obtain ⟨_, lower, upper⟩ := bounded s member
    unfold zeroShadowReferenceSafe
    simp only [pow_zero] at lower
    exact decide_eq_true ⟨by omega, Or.inl (upper.trans cap_le)⟩
  | succ remaining ih =>
    let next := states.flatMap (zeroShadowParents ((2 : Int) ^ remaining))
    have next_bounds (s : Int × Nat) (member : s ∈ next) :
        s.2 ≤ count + 1 ∧ (3 : Int) ^ remaining ≤ s.1 + 2 ^ remaining ∧
          s.1 * (3 : Int) ^ s.2 ≤ cap := by
      obtain ⟨z, earlier, edge⟩ := List.mem_flatMap.mp member
      obtain ⟨count_bound, lower, upper⟩ := bounded z earlier
      exact zero_shadow_parent_bound count_bound lower upper edge
    change (next.all _ && zeroShadowSafeThrough depth next remaining) = true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_, ih (count + 1) (by omega) next next_bounds⟩
    intro s member
    apply decide_eq_true
    have odd_bound := (next_bounds s member).1
    have odds : (3 : Int) ^ s.2 ≤ 3 ^ (count + 1) :=
      pow_le_pow_right₀ (by decide) odd_bound
    calc
      _ ≤ (3 : Int) ^ remaining * 3 ^ (count + 1) :=
        mul_le_mul (two_pow_le_three_pow_int remaining) odds (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, show remaining + (count + 1) = depth by omega]

/-- The zero ternary reference is protected at every site reached
by an initial stretch consisting exclusively of odd shortcuts. -/
theorem zero_ternary_shadow_all_odd (depth : Nat) :
    zeroShadowSafe depth depth ((3 : Int) ^ depth - 2 ^ depth) = true := by
  let cap : Int := 3 ^ depth - 2 ^ depth
  have cap_le : cap ≤ (3 : Int) ^ depth := by
    have nonneg : 0 ≤ (2 : Int) ^ depth := by positivity
    dsimp [cap]
    omega
  change zeroShadowSafeThrough depth [(cap, 0)] depth = true
  apply zero_shadow_safe_all_odd_aux depth depth 0 cap (by omega) cap_le
  intro s member
  simp only [List.mem_singleton] at member
  subst s
  simp [cap]

private def zeroShadowPrefixSafe (n : Nat) : Bool :=
  let rec visit (site depth odd : Nat) (offset : Int) : Nat → Bool
    | 0 => true
    | left + 1 =>
      let stepOdd := site % 2
      let nextOffset := if stepOdd = 0 then offset else 3 * offset + 2 ^ depth
      zeroShadowSafe (depth + 1) (odd + stepOdd) nextOffset &&
        visit (shortcut site) (depth + 1) (odd + stepOdd) nextOffset left
  visit n 0 0 0 6

/-- The exact scaled inverse arithmetic for the first six native sites
of the seven remaining binary classes passes the finite intercept test. -/
theorem zero_ternary_shadow_initial_sites_checked :
    [7, 27, 31, 39, 47, 59, 63].all zeroShadowPrefixSafe = true := by
  decide

#print axioms zero_ternary_shadow_initial_sites_checked
#print axioms zero_ternary_shadow_all_odd

end CollatzResearch
