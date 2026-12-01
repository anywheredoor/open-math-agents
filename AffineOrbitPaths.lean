import DirectedTripling
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

inductive OrbitMove where
  | half | odd | inverseOdd | double

abbrev AffineBranch := Nat × Nat

def affineValue (branch : AffineBranch) (t : Nat) : Nat :=
  branch.1 * t + branch.2

def checkedMove (branch : AffineBranch) : OrbitMove → Option AffineBranch
  | .half =>
    if branch.1 % 2 = 0 ∧ branch.2 % 2 = 0 then
      some (branch.1 / 2, branch.2 / 2)
    else none
  | .odd =>
    if branch.1 % 2 = 0 ∧ branch.2 % 2 = 1 then
      some (3 * branch.1 / 2, (3 * branch.2 + 1) / 2)
    else none
  | .inverseOdd =>
    if branch.1 % 3 = 0 ∧ branch.2 % 3 = 2 then
      some (2 * branch.1 / 3, (2 * branch.2 - 1) / 3)
    else none
  | .double => some (2 * branch.1, 2 * branch.2)

def checkedPath (start : AffineBranch) : List OrbitMove → Option AffineBranch
  | [] => some start
  | move :: rest => do
    let next ← checkedMove start move
    checkedPath next rest

theorem checked_paths_append {start middle finish : AffineBranch} {first second : List OrbitMove}
    (begin : checkedPath start first = some middle) (last : checkedPath middle second = some finish) :
    checkedPath start (first ++ second) = some finish := by
  induction first generalizing start with
  | nil =>
    have eq : start = middle := by simpa only [checkedPath, Option.some.injEq] using begin
    simpa only [List.nil_append, eq] using last
  | cons move rest ih =>
    cases step : checkedMove start move with
    | none => simp [checkedPath, step] at begin
    | some next =>
      have first_tail : checkedPath next rest = some middle := by simpa [checkedPath, step] using begin
      simpa [checkedPath, step] using ih first_tail

private theorem checkedMove_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {start finish : AffineBranch} {move : OrbitMove}
    (accepted : checkedMove start move = some finish) (t : Nat) :
    label (affineValue start t) = label (affineValue finish t) := by
  rcases start with ⟨a, b⟩
  cases move with
  | half =>
    by_cases guard : a % 2 = 0 ∧ b % 2 = 0
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change label (a * t + b) = label (a / 2 * t + b / 2)
      have split : a * t + b = 2 * (a / 2 * t + b / 2) := by
        calc
          _ = (2 * (a / 2)) * t + 2 * (b / 2) := by
            rw [show 2 * (a / 2) = a by omega, show 2 * (b / 2) = b by omega]
          _ = _ := by rw [Nat.mul_add, Nat.mul_assoc]
      rw [split, halve]
    · simp [checkedMove, guard] at accepted
  | odd =>
    by_cases guard : a % 2 = 0 ∧ b % 2 = 1
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change label (a * t + b) = label (3 * a / 2 * t + (3 * b + 1) / 2)
      have input : a * t + b = 2 * (a / 2 * t + b / 2) + 1 := by
        calc
          _ = (2 * (a / 2)) * t + (2 * (b / 2) + 1) := by
            rw [show 2 * (a / 2) = a by omega, show 2 * (b / 2) + 1 = b by omega]
          _ = _ := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have output : 3 * a / 2 * t + (3 * b + 1) / 2 = 3 * (a / 2 * t + b / 2) + 2 := by
        rw [show 3 * a / 2 = 3 * (a / 2) by omega,
          show (3 * b + 1) / 2 = 3 * (b / 2) + 2 by omega, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      rw [input, output, shortcutOdd]
    · simp [checkedMove, guard] at accepted
  | inverseOdd =>
    by_cases guard : a % 3 = 0 ∧ b % 3 = 2
    · simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
      subst finish
      change label (a * t + b) = label (2 * a / 3 * t + (2 * b - 1) / 3)
      have input : a * t + b = 3 * (a / 3 * t + b / 3) + 2 := by
        calc
          _ = (3 * (a / 3)) * t + (3 * (b / 3) + 2) := by
            rw [show 3 * (a / 3) = a by omega, show 3 * (b / 3) + 2 = b by omega]
          _ = _ := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have output : 2 * a / 3 * t + (2 * b - 1) / 3 = 2 * (a / 3 * t + b / 3) + 1 := by
        rw [show 2 * a / 3 = 2 * (a / 3) by omega,
          show (2 * b - 1) / 3 = 2 * (b / 3) + 1 by omega, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      rw [input, output, shortcutOdd]
    · simp [checkedMove, guard] at accepted
  | double =>
    simp only [checkedMove, Option.some.injEq] at accepted
    subst finish
    change label (a * t + b) = label ((2 * a) * t + 2 * b)
    rw [Nat.mul_assoc, ← Nat.mul_add, halve]

theorem checkedPath_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {start finish : AffineBranch} {word : List OrbitMove}
    (accepted : checkedPath start word = some finish) (t : Nat) :
    label (affineValue start t) = label (affineValue finish t) := by
  induction word generalizing start with
  | nil =>
    simp only [checkedPath, Option.some.injEq] at accepted
    subst finish
    rfl
  | cons move rest ih =>
    cases reached : checkedMove start move with
    | none => simp [checkedPath, reached] at accepted
    | some next =>
      have tail : checkedPath next rest = some finish := by
        simpa [checkedPath, reached] using accepted
      exact (checkedMove_sound label halve shortcutOdd reached t).trans (ih tail)

private def tripleBranch (branch : AffineBranch) : AffineBranch :=
  (3 * branch.1, 3 * branch.2)

private theorem checkedTriplingPair (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {start finish : AffineBranch} {left right : List OrbitMove}
    (first : checkedPath start left = some finish)
    (second : checkedPath (tripleBranch start) right = some (tripleBranch finish)) (t : Nat) :
    FailedTripling label (affineValue start t) ↔ FailedTripling label (affineValue finish t) := by
  have firstLabel := checkedPath_sound label halve shortcutOdd first t
  have tripleLabel := checkedPath_sound label halve shortcutOdd second t
  simp only [affineValue] at firstLabel
  simp only [affineValue, tripleBranch, Nat.mul_assoc, ← Nat.mul_add] at tripleLabel
  simp only [FailedTripling, affineValue, firstLabel, tripleLabel]

/-- Ordinary comparisons on both arms of two mixed binary-ternary
progressions whose cofactors are `7 mod 8`. -/
theorem failed_tripling_mixed_residue_compressions (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    (FailedTripling label (24 * t + 23) ↔ FailedTripling label (16 * t + 15)) ∧
    (FailedTripling label (72 * t + 31) ↔ FailedTripling label (64 * t + 27)) := by
  constructor
  · exact checkedTriplingPair label halve shortcutOdd (start := (24, 23)) (finish := (16, 15))
      (left := [.odd, .odd, .odd, .inverseOdd, .inverseOdd, .inverseOdd, .inverseOdd])
      (right := [.odd, .half, .half, .inverseOdd, .double, .double, .inverseOdd])
      (by decide) (by decide) t
  · exact checkedTriplingPair label halve shortcutOdd (start := (72, 31)) (finish := (64, 27))
      (left := [.odd, .odd, .odd, .inverseOdd, .inverseOdd, .inverseOdd, .double, .inverseOdd, .inverseOdd])
      (right := [.odd, .half, .half, .inverseOdd, .double, .double, .inverseOdd, .double, .inverseOdd])
      (by decide) (by decide) t

/-- These guarded words are checked on both affine arms. The two
families contract by factors 3/8 and 3/16, respectively. -/
theorem failed_tripling_two_small_cofactors (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (t : Nat) :
    (FailedTripling label (64 * t + 51) ↔ FailedTripling label (24 * t + 19)) ∧
    (FailedTripling label (128 * t + 17) ↔ FailedTripling label (24 * t + 3)) := by
  constructor
  · exact checkedTriplingPair label halve shortcutOdd (start := (64, 51)) (finish := (24, 19))
      (left := [.odd, .odd, .half, .half, .inverseOdd])
      (right := [.odd, .half, .odd, .odd, .half, .half, .inverseOdd, .double, .inverseOdd])
      (by decide) (by decide) t
  · exact checkedTriplingPair label halve shortcutOdd (start := (128, 17)) (finish := (24, 3))
      (left := [.odd, .half, .odd, .half, .half, .inverseOdd])
      (right := [.odd, .odd, .half, .half, .odd, .half, .half, .inverseOdd, .double, .inverseOdd])
      (by decide) (by decide) t

/-- Four odd shortcuts and two halvings connect the start and a smaller
odd predecessor to the same point. This uses no tripling assumption. -/
theorem ordinary_smaller_representative_sixtyfour_fifteen (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (t : Nat) :
    label (64 * t + 15) = label (54 * t + 13) :=
  checkedPath_sound label halve shortcutOdd (start := (64, 15)) (finish := (54, 13))
    (word := [.odd, .odd, .odd, .odd, .half, .half, .inverseOdd]) (by decide) t

/-- An ordinary comparison from the odd multiple of three `1458*t+273`
to the smaller start `1024*t+191`. -/
theorem ordinary_smaller_representative_273 (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (t : Nat) :
    label (1458 * t + 273) = label (1024 * t + 191) :=
  checkedPath_sound label halve shortcutOdd (start := (1458, 273)) (finish := (1024, 191))
    (word := [.odd, .double, .double, .inverseOdd, .double, .inverseOdd,
      .inverseOdd, .inverseOdd, .inverseOdd, .inverseOdd, .inverseOdd]) (by decide) t

/-- When the high part in `16*t+1` is divisible by four, both arms of a
tripling comparison survive replacing that factor of four by three. -/
theorem failed_tripling_one_plus_sixtyfour (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    FailedTripling label (1 + 64 * t) ↔ FailedTripling label (1 + 48 * t) := by
  simpa only [affineValue, Nat.add_comm] using checkedTriplingPair label halve odd_step
    (start := (64, 1)) (finish := (48, 1)) (left := [.odd, .half])
    (right := [.odd, .odd, .half, .half, .inverseOdd, .odd, .half, .odd,
      .double, .double, .inverseOdd, .inverseOdd]) (by decide) (by decide) t

theorem failed_tripling_near_one_high_part_compression (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (s a : Nat) :
    FailedTripling label (1 + 16 * 4 ^ s * a) ↔ FailedTripling label (1 + 16 * 3 ^ s * a) := by
  induction s generalizing a with
  | zero => simp
  | succ s ih =>
    have source : 16 * 4 ^ (s + 1) * a = 64 * (4 ^ s * a) := by
      calc
        _ = (16 * 4) * (4 ^ s * a) := by rw [Nat.pow_succ]; ac_rfl
        _ = _ := rfl
    have target : 48 * (4 ^ s * a) = 16 * 4 ^ s * (3 * a) := by
      calc
        _ = (16 * 3) * (4 ^ s * a) := rfl
        _ = _ := by ac_rfl
    have grouped : 16 * 3 ^ (s + 1) * a = 16 * 3 ^ s * (3 * a) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [source, failed_tripling_one_plus_sixtyfour label halve odd_step, target,
      ih (3 * a), grouped]

theorem triple_33_mod_64_has_smaller_triple (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (3 * (64 * t + 33)) = label (3 * (6 * t + 3)) := by
  rw [show 3 * (64 * t + 33) = 192 * t + 99 by omega,
    show 3 * (6 * t + 3) = 18 * t + 9 by omega]
  exact checkedPath_sound label halve odd_step (start := (192, 99)) (finish := (18, 9))
    (word := [.odd, .odd, .half, .half, .inverseOdd, .odd, .half, .half, .inverseOdd]) (by decide) t

/-- Both ordinary comparisons used by the near-one descent. -/
theorem one_mod_sixteen_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (t : Nat) :
    label (16 * t + 1) = label (12 * t + 1) ∧ label (3 * (16 * t + 1)) = label (18 * t + 1) := by
  constructor
  · exact checkedPath_sound label halve odd_step (start := (16, 1)) (finish := (12, 1))
      (word := [.odd, .half]) (by decide) t
  · rw [show 3 * (16 * t + 1) = 48 * t + 3 by omega]
    exact checkedPath_sound label halve odd_step (start := (48, 3)) (finish := (18, 1))
      (word := [.odd, .odd, .half, .half, .inverseOdd]) (by decide) t

end CollatzResearch

#print axioms CollatzResearch.checkedPath_sound
#print axioms CollatzResearch.failed_tripling_two_small_cofactors
#print axioms CollatzResearch.ordinary_smaller_representative_sixtyfour_fifteen
#print axioms CollatzResearch.ordinary_smaller_representative_273
#print axioms CollatzResearch.failed_tripling_near_one_high_part_compression
#print axioms CollatzResearch.triple_33_mod_64_has_smaller_triple
