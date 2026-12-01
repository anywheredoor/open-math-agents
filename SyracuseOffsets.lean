import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

def valuationTotal : List Nat → Nat
  | [] => 0
  | a :: word => a + valuationTotal word

/-- The integer numerator in the affine Syracuse formula, with the
valuation word read in chronological order. -/
def clearedSyracuseOffset : List Nat → Nat
  | [] => 0
  | a :: word => 3 ^ word.length + 2 ^ a * clearedSyracuseOffset word

private theorem three_power_odd (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem nonempty_offset_odd {word : List Nat} (nonempty : word ≠ [])
    (positive : ∀ a ∈ word, 0 < a) : clearedSyracuseOffset word % 2 = 1 := by
  cases word with
  | nil => exact (nonempty rfl).elim
  | cons a rest =>
    have ap := positive a List.mem_cons_self
    rw [clearedSyracuseOffset, Nat.add_mod, Nat.mul_mod, Nat.two_pow_mod_two_eq_zero.mpr ap,
      three_power_odd, Nat.zero_mul]

/-- A word of exact Syracuse clocks joining two odd integers. -/
def FollowsSyracuse : List Nat → Nat → Nat → Prop
  | [], start, finish => start = finish
  | a :: word, start, finish =>
    ∃ next, 2 ^ a * next = 3 * start + 1 ∧ next % 2 = 1 ∧ FollowsSyracuse word next finish

theorem syracuse_affine_relation {word : List Nat} {start finish : Nat}
    (follows : FollowsSyracuse word start finish) :
    2 ^ valuationTotal word * finish = 3 ^ word.length * start + clearedSyracuseOffset word := by
  induction word generalizing start with
  | nil =>
    change start = finish at follows
    simp [follows, valuationTotal, clearedSyracuseOffset]
  | cons a tail ih =>
    obtain ⟨next, step, _, followsTail⟩ := follows
    calc
      2 ^ valuationTotal (a :: tail) * finish =
          2 ^ a * (2 ^ valuationTotal tail * finish) := by
            rw [valuationTotal, pow_add, Nat.mul_assoc]
      _ = 3 ^ tail.length * (2 ^ a * next) + 2 ^ a * clearedSyracuseOffset tail := by
            rw [ih followsTail]
            ring
      _ = 3 ^ (a :: tail).length * start + clearedSyracuseOffset (a :: tail) := by
            rw [step, List.length_cons, pow_succ, clearedSyracuseOffset]
            ring

private theorem odd_part_valuation_unique {a b u v : Nat} (uo : u % 2 = 1) (vo : v % 2 = 1)
    (equal : 2 ^ a * u = 2 ^ b * v) : a = b := by
  have forbidden {i j x y : Nat} (odd : x % 2 = 1) (lt : i < j) (same : (2 : Nat) ^ i * x = 2 ^ j * y) : False := by
    let d := j - (i + 1)
    have form : j = i + (d + 1) := by dsimp [d]; omega
    rw [form, pow_add, pow_succ' (2 : Nat), Nat.mul_assoc] at same
    have rest : x = (2 * 2 ^ d) * y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) same
    have even : x % 2 = 0 := by rw [rest, Nat.mul_assoc, Nat.mul_mod_right]
    omega
  exact Nat.le_antisymm (Nat.not_lt.mp (fun gt => forbidden vo gt equal.symm))
    (Nat.not_lt.mp (fun lt => forbidden uo lt equal))

/-- At fixed length and total halving count, different positive valuation
words have different cleared offsets. -/
theorem syracuse_offset_injective {first last : List Nat}
    (positiveFirst : ∀ a ∈ first, 0 < a) (positiveLast : ∀ a ∈ last, 0 < a)
    (length : first.length = last.length) (total : valuationTotal first = valuationTotal last)
    (offset : clearedSyracuseOffset first = clearedSyracuseOffset last) : first = last := by
  induction first generalizing last with
  | nil => exact (List.length_eq_zero_iff.mp length.symm).symm
  | cons a rest ih =>
    cases last with
    | nil => simp at length
    | cons b tail =>
      have sizes : rest.length = tail.length := by simpa using length
      have allRest : ∀ x ∈ rest, 0 < x := fun x hx => positiveFirst x (List.mem_cons_of_mem _ hx)
      have allTail : ∀ x ∈ tail, 0 < x := fun x hx => positiveLast x (List.mem_cons_of_mem _ hx)
      by_cases empty : rest = []
      · have tailEmpty : tail = [] := List.length_eq_zero_iff.mp (by simpa [empty] using sizes.symm)
        subst rest
        subst tail
        have ab : a = b := by simpa [valuationTotal] using total
        rw [ab]
      · have tailNonempty : tail ≠ [] := by
          intro tailEmpty
          apply empty
          exact List.length_eq_zero_iff.mp (by simpa [tailEmpty] using sizes)
        simp only [clearedSyracuseOffset, sizes, Nat.add_left_cancel_iff] at offset
        have ab := odd_part_valuation_unique (nonempty_offset_odd empty allRest)
          (nonempty_offset_odd tailNonempty allTail) offset
        subst b
        have restTotal : valuationTotal rest = valuationTotal tail := by simpa [valuationTotal] using total
        have restOffset := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) offset
        rw [ih allRest allTail sizes restTotal restOffset]

/-- When both cleared offsets lie below the modulus, fixed-total words
can collide modulo that modulus only if their valuation lists agree. -/
theorem syracuse_offset_injective_mod {first last : List Nat} {modulus : Nat}
    (positiveFirst : ∀ a ∈ first, 0 < a) (positiveLast : ∀ a ∈ last, 0 < a)
    (length : first.length = last.length) (total : valuationTotal first = valuationTotal last)
    (smallFirst : clearedSyracuseOffset first < modulus) (smallLast : clearedSyracuseOffset last < modulus)
    (offset : clearedSyracuseOffset first ≡ clearedSyracuseOffset last [MOD modulus]) : first = last := by
  apply syracuse_offset_injective positiveFirst positiveLast length total
  change clearedSyracuseOffset first % modulus = clearedSyracuseOffset last % modulus at offset
  simpa only [Nat.mod_eq_of_lt smallFirst, Nat.mod_eq_of_lt smallLast] using offset

end CollatzResearch

#print axioms CollatzResearch.syracuse_offset_injective
#print axioms CollatzResearch.syracuse_offset_injective_mod
#print axioms CollatzResearch.syracuse_affine_relation
