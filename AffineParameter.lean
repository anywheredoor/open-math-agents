import AffineOrbitPaths

namespace CollatzResearch

/-- Restrict an affine branch to parameters of the form `scale * t + shift`. -/
def affineSubstitute (branch : AffineBranch) (scale shift : Nat) : AffineBranch :=
  (branch.1 * scale, branch.1 * shift + branch.2)

private theorem checked_half_form (a b : Nat) :
    checkedMove (2 * a, 2 * b) .half = some (a, b) := by
  simp only [checkedMove, if_pos (by omega : (2 * a) % 2 = 0 ∧ (2 * b) % 2 = 0), Option.some.injEq, Prod.mk.injEq]
  constructor <;> omega

private theorem checked_odd_form (a b : Nat) :
    checkedMove (2 * a, 2 * b + 1) .odd = some (3 * a, 3 * b + 2) := by
  simp only [checkedMove, if_pos (by omega : (2 * a) % 2 = 0 ∧ (2 * b + 1) % 2 = 1),
    Option.some.injEq, Prod.mk.injEq]
  constructor <;> omega

private theorem checked_inverse_form (a b : Nat) :
    checkedMove (3 * a, 3 * b + 2) .inverseOdd = some (2 * a, 2 * b + 1) := by
  simp only [checkedMove, if_pos (by omega : (3 * a) % 3 = 0 ∧ (3 * b + 2) % 3 = 2),
    Option.some.injEq, Prod.mk.injEq]
  constructor <;> omega

private theorem affine_substitute_form (d a b c scale shift : Nat) :
    affineSubstitute (d * a, d * b + c) scale shift = (d * (a * scale), d * (a * shift + b) + c) := by
  simp only [affineSubstitute, Nat.mul_assoc, Nat.add_assoc, Nat.mul_add]

private theorem checked_move_substitute {first last : AffineBranch} {move : OrbitMove}
    (accepted : checkedMove first move = some last) (scale shift : Nat) :
    checkedMove (affineSubstitute first scale shift) move = some (affineSubstitute last scale shift) := by
  rcases first with ⟨a, b⟩
  cases move with
  | half =>
    have guard : a % 2 = 0 ∧ b % 2 = 0 := by
      by_cases valid : a % 2 = 0 ∧ b % 2 = 0
      · exact valid
      · simp [checkedMove, valid] at accepted
    obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x := ⟨a / 2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = 2 * y := ⟨b / 2, by omega⟩
    rw [checked_half_form] at accepted
    cases accepted
    rw [show affineSubstitute (2 * x, 2 * y) scale shift = (2 * (x * scale), 2 * (x * shift + y)) by
      simpa only [Nat.add_zero] using affine_substitute_form 2 x y 0 scale shift, checked_half_form]
    rfl
  | odd =>
    have guard : a % 2 = 0 ∧ b % 2 = 1 := by
      by_cases valid : a % 2 = 0 ∧ b % 2 = 1
      · exact valid
      · simp [checkedMove, valid] at accepted
    obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x := ⟨a / 2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = 2 * y + 1 := ⟨b / 2, by omega⟩
    rw [checked_odd_form] at accepted
    cases accepted
    rw [affine_substitute_form, affine_substitute_form, checked_odd_form]
  | inverseOdd =>
    have guard : a % 3 = 0 ∧ b % 3 = 2 := by
      by_cases valid : a % 3 = 0 ∧ b % 3 = 2
      · exact valid
      · simp [checkedMove, valid] at accepted
    obtain ⟨x, rfl⟩ : ∃ x, a = 3 * x := ⟨a / 3, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = 3 * y + 2 := ⟨b / 3, by omega⟩
    rw [checked_inverse_form] at accepted
    cases accepted
    rw [affine_substitute_form, affine_substitute_form, checked_inverse_form]
  | double =>
    simp only [checkedMove, Option.some.injEq] at accepted
    subst last
    simp only [checkedMove, affineSubstitute, Nat.mul_assoc, Nat.mul_add]

theorem checked_path_substitute {first last : AffineBranch} {word : List OrbitMove}
    (accepted : checkedPath first word = some last) (scale shift : Nat) :
    checkedPath (affineSubstitute first scale shift) word = some (affineSubstitute last scale shift) := by
  induction word generalizing first with
  | nil =>
    cases accepted
    rfl
  | cons move tail ih =>
    cases step : checkedMove first move with
    | none => simp [checkedPath, step] at accepted
    | some next =>
      have rest : checkedPath next tail = some last := by simpa [checkedPath, step] using accepted
      simpa [checkedPath, checked_move_substitute step scale shift] using ih rest

theorem affine_substitute_triple (branch : AffineBranch) (scale shift : Nat) :
    affineSubstitute (3 * branch.1, 3 * branch.2) scale shift =
      (3 * (affineSubstitute branch scale shift).1, 3 * (affineSubstitute branch scale shift).2) := by
  rcases branch with ⟨a, b⟩
  change affineSubstitute (3 * a, 3 * b) scale shift = (3 * (a * scale), 3 * (a * shift + b))
  simpa only [Nat.add_zero] using affine_substitute_form 3 a b 0 scale shift

end CollatzResearch

#print axioms CollatzResearch.checked_path_substitute
