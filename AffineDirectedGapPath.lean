import AffineOrbitPaths

namespace CollatzResearch

structure DirectedLabelGap where
  modulus : Nat
  residue : Nat
  distance : Nat
  minimum : Nat

def scaledAffineBranch (scale : Nat) (start : AffineBranch) : AffineBranch :=
  (scale * start.1, scale * start.2)

theorem affineValue_scaled (scale : Nat) (start : AffineBranch) (k : Nat) :
    affineValue (scaledAffineBranch scale start) k = scale * affineValue start k := by
  simp only [affineValue, scaledAffineBranch, Nat.mul_add, Nat.mul_assoc]

private def gapFits (gap : DirectedLabelGap) (cap start : AffineBranch) : Prop :=
  start.1 % gap.modulus = 0 ∧ start.2 % gap.modulus = gap.residue ∧
    gap.minimum ≤ start.2 ∧ gap.distance ≤ start.2 ∧
    start.1 ≤ cap.1 ∧ start.2 - gap.distance ≤ cap.2

instance (gap : DirectedLabelGap) (cap start : AffineBranch) : Decidable (gapFits gap cap start) := by
  unfold gapFits
  infer_instance

private def gapMove (gap : DirectedLabelGap) (cap start : AffineBranch) (move : Option OrbitMove) : Option AffineBranch :=
  match move with
  | some ordinary => checkedMove start ordinary
  | none =>
    if gapFits gap cap start then
      some (start.1, start.2 - gap.distance)
    else none

private def gapPath (gap : DirectedLabelGap) (cap start : AffineBranch) : List (Option OrbitMove) → Option AffineBranch
  | [] => some start
  | move :: rest => (gapMove gap cap start move).bind (fun here => gapPath gap cap here rest)

private def decodeGapMove : Char → Option (Option OrbitMove)
  | 'D' => some (some .double)
  | 'H' => some (some .half)
  | 'O' => some (some .odd)
  | 'I' => some (some .inverseOdd)
  | 'R' => some none
  | _ => none

def checkedGapWord (gap : DirectedLabelGap) (cap start : AffineBranch) (word : String) : Option AffineBranch :=
  (word.toList.mapM decodeGapMove).bind (gapPath gap cap start)

private theorem gap_move_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {gap : DirectedLabelGap} {cap : AffineBranch} (k : Nat)
    (rule : ∀ n, n % gap.modulus = gap.residue → gap.minimum ≤ n → n - gap.distance ≤ affineValue cap k →
      label n = true → label (n - gap.distance) = true)
    {start finish : AffineBranch} {move : Option OrbitMove} (accepted : gapMove gap cap start move = some finish)
    (good : label (affineValue start k) = true) : label (affineValue finish k) = true := by
  cases move with
  | some ordinary =>
    have step : checkedMove start ordinary = some finish := accepted
    have word : checkedPath start [ordinary] = some finish := by simp [checkedPath, step]
    exact (checkedPath_sound label halve odd_step word k).symm.trans good
  | none =>
    by_cases fits : gapFits gap cap start
    · simp only [gapMove, if_pos fits, Option.some.injEq] at accepted
      subst finish
      obtain ⟨slope_mod, tail_mod, minimum, distance, slope_bound, tail_bound⟩ := fits
      have factor : gap.modulus ∣ start.1 := Nat.dvd_iff_mod_eq_zero.mpr slope_mod
      have residue : affineValue start k % gap.modulus = gap.residue := by
        dsimp only [affineValue]
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd factor _), Nat.zero_add, Nat.mod_mod, tail_mod]
      have bound : gap.minimum ≤ affineValue start k := Nat.le_trans minimum (Nat.le_add_left _ _)
      have output : affineValue (start.1, start.2 - gap.distance) k = affineValue start k - gap.distance := by
        dsimp only [affineValue]
        rw [Nat.add_sub_assoc distance]
      have controlled : affineValue (start.1, start.2 - gap.distance) k ≤ affineValue cap k :=
        Nat.add_le_add (Nat.mul_le_mul_right k slope_bound) tail_bound
      rw [output]
      exact rule _ residue bound (output ▸ controlled) good
    · simp [gapMove, fits] at accepted

private theorem gap_path_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {gap : DirectedLabelGap} {cap : AffineBranch} (k : Nat)
    (rule : ∀ n, n % gap.modulus = gap.residue → gap.minimum ≤ n → n - gap.distance ≤ affineValue cap k →
      label n = true → label (n - gap.distance) = true)
    {start finish : AffineBranch} {moves : List (Option OrbitMove)} (accepted : gapPath gap cap start moves = some finish)
    (good : label (affineValue start k) = true) : label (affineValue finish k) = true := by
  induction moves generalizing start with
  | nil =>
    simp only [gapPath, Option.some.injEq] at accepted
    rwa [← accepted]
  | cons move rest ih =>
    cases step : gapMove gap cap start move with
    | none => simp [gapPath, step] at accepted
    | some here =>
      have tail : gapPath gap cap here rest = some finish := by simpa [gapPath, step] using accepted
      exact ih tail (gap_move_sound label halve odd_step k rule step good)

theorem checked_gap_word_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {gap : DirectedLabelGap} {cap : AffineBranch} (k : Nat)
    (rule : ∀ n, n % gap.modulus = gap.residue → gap.minimum ≤ n → n - gap.distance ≤ affineValue cap k →
      label n = true → label (n - gap.distance) = true)
    {start finish : AffineBranch} {word : String} (accepted : checkedGapWord gap cap start word = some finish)
    (good : label (affineValue start k) = true) : label (affineValue finish k) = true := by
  unfold checkedGapWord at accepted
  cases decoded : word.toList.mapM decodeGapMove with
  | none => simp [decoded] at accepted
  | some moves => exact gap_path_sound label halve odd_step k rule (by simpa [decoded] using accepted) good

inductive GapPathCertificate (gap : DirectedLabelGap) (cap : AffineBranch) : AffineBranch → AffineBranch → Prop
  | segment {start finish} (word : String) (checked : checkedGapWord gap cap start word = some finish) :
      GapPathCertificate gap cap start finish
  | trans {start middle finish} : GapPathCertificate gap cap start middle → GapPathCertificate gap cap middle finish →
      GapPathCertificate gap cap start finish

theorem gap_path_certificate_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {gap : DirectedLabelGap} {cap : AffineBranch} (k : Nat)
    (rule : ∀ n, n % gap.modulus = gap.residue → gap.minimum ≤ n → n - gap.distance ≤ affineValue cap k →
      label n = true → label (n - gap.distance) = true)
    {start finish : AffineBranch} (path : GapPathCertificate gap cap start finish)
    (good : label (affineValue start k) = true) : label (affineValue finish k) = true := by
  induction path with
  | segment word checked => exact checked_gap_word_sound label halve odd_step k rule checked good
  | trans _ _ first second => exact second (first good)

end CollatzResearch
