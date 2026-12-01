import SeparatedHalvingContinuation

namespace CollatzResearch

private theorem canonical_separated_arithmetic {x : Nat} (positive : 0 < x)
    (residue : (x - 1) % 1944 = 1063 ∨ (x - 1) % 1944 = 1711) :
    ∃ u, 0 < u ∧ u % 8 = 1 ∧ (u % 3 = 0 ∨ u % 3 = 1) ∧ 8 * x = 81 * u + 7 := by
  let t := (x - 1) / 1944
  rcases residue with first | second
  · have form : x - 1 = 1944 * t + 1063 := by dsimp only [t]; omega
    exact ⟨192 * t + 105, by omega, by omega, Or.inl (by omega), by omega⟩
  · have form : x - 1 = 1944 * t + 1711 := by dsimp only [t]; omega
    exact ⟨192 * t + 169, by omega, by omega, Or.inr (by omega), by omega⟩

private theorem known_compression_of_earlier_residues {x : Nat} (positive : 0 < x)
    (residue : ((x - 1) % 72 = 47 ∨ (x - 1) % 72 = 71) ∨
      ((x - 1) % 216 = 103 ∨ (x - 1) % 216 = 175)) : HasKnownUnitCompression x := by
  rcases residue with first | second
  · let t := (x - 1) / 24
    have form : x - 1 = 24 * t + 23 := by dsimp only [t]; omega
    exact ⟨16 * t + 15, by dsimp only [t]; omega, Or.inl (by omega)⟩
  · let t := (x - 1) / 72
    have form : x - 1 = 72 * t + 31 := by dsimp only [t]; omega
    exact ⟨64 * t + 27, by dsimp only [t]; omega, Or.inr (by omega)⟩

private theorem canonical_separated_charge_of_residues (k v l : Nat) (vp : 0 < v) (deep : 5 ≤ l)
    (residue : (2 ^ k * v - 1) % 1944 = 1063 ∨ (2 ^ k * v - 1) % 1944 = 1711)
    (continuation : HasRankedUnitComparison (2 ^ k * 3 ^ l, 2 ^ k * v - 1)
      (2 ^ k * 3 ^ l / 9, (2 ^ k * v - 1) / 9) (3 * (2 ^ k * 3 ^ l), 3 * (2 ^ k * v - 1))) :
    HasSeparatedRankedContinuation k v l := by
  let x := 2 ^ k * v
  let s := k + 4
  let d := l - 4
  have xp : 0 < x := Nat.mul_pos (Nat.two_pow_pos _) vp
  obtain ⟨u, up, binary, unit, linear⟩ := canonical_separated_arithmetic xp residue
  let c : AffineBranch := (2 ^ (s + 2) * 3 ^ d, 8 * u - 1)
  refine ⟨c, s, d, by dsimp [s, d]; omega, rfl, ?_, ?_, ?_, ?_, ?_, ?_, continuation⟩
  · refine ⟨0, u, up, by simp [s], rfl, ?_, ?_, ?_⟩
    · change (9 * u) % 8 = 1
      omega
    · change 81 ∣ 8 * x - 7
      exact ⟨u, by omega⟩
    · change 8 * (8 * x - 7) = 81 * (8 * u - 1 + 1)
      omega
  · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0 < (3 : Nat)))
  · have sd : s + 2 = k + 6 := rfl
    have dp : 0 < d := by dsimp [d]; omega
    have ternary : (3 : Nat) ^ d = 3 * 3 ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    change (2 ^ (s + 2) * 3 ^ d) % 6 = 0
    rw [sd, pow_add (2 : Nat) k 6, ternary]
    have factor : 2 ^ k * 2 ^ 6 * (3 * 3 ^ (d - 1)) = 6 * (32 * (2 ^ k * 3 ^ (d - 1))) := by
      rw [show (2 : Nat) ^ 6 = 64 by decide, ← Nat.mul_assoc 6 32, show (6 : Nat) * 32 = 64 * 3 by decide]
      ac_rfl
    rw [factor, Nat.mul_mod_right]
  · change (8 * u - 1) % 6 = 1 ∨ (8 * u - 1) % 6 = 5
    omega
  · have sd : s + 2 = k + 6 := rfl
    have eq : (3 : Nat) ^ l = 3 ^ 4 * 3 ^ d := by rw [← pow_add]; congr 1; dsimp [d]; omega
    change 2 ^ (s + 2) * 3 ^ d ≤ 2 ^ k * 3 ^ l
    rw [sd, pow_add (2 : Nat) k 6, eq]
    calc
      (2 : Nat) ^ k * 2 ^ 6 * 3 ^ d = 64 * (2 ^ k * 3 ^ d) := by
        change 2 ^ k * 64 * 3 ^ d = 64 * (2 ^ k * 3 ^ d)
        ac_rfl
      _ ≤ 81 * (2 ^ k * 3 ^ d) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by change 81 * (2 ^ k * 3 ^ d) = 2 ^ k * (81 * 3 ^ d); ac_rfl
  · change 8 * u - 1 < x - 1
    omega

/-- At five or six ternary digits only an explicit residual comparison
remains in the two new classes. The first separated charge is determined
by the source and can always be taken with three initial odd shortcuts. -/
theorem five_or_six_digit_word_iff_residual (k v l : Nat) (vp : 0 < v) (lower : 5 ≤ l) (upper : l ≤ 6) :
    let q : AffineBranch := (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)
    HasSmallerUnitWord q ↔ HasKnownUnitCompression (q.2 + 1) ∨
      (q.2 % 1944 = 1063 ∨ q.2 % 1944 = 1711) ∧
        HasRankedUnitComparison q (q.1 / 9, q.2 / 9) (3 * q.1, 3 * q.2) := by
  dsimp only
  have xp : 0 < 2 ^ (k + 3) * v := Nat.mul_pos (Nat.two_pow_pos _) vp
  rw [show 2 ^ (k + 3) * v - 1 + 1 = 2 ^ (k + 3) * v by omega]
  have canonical := six_digit_word_iff_ranked_continuation k v l vp (by omega) upper
  constructor
  · intro word
    rcases canonical.mp word with known | comparison
    · exact Or.inl known
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ranked⟩ := comparison
      rcases six_digit_word_requires_known_residues k v l vp upper word with first | second | separated
      · exact Or.inl (known_compression_of_earlier_residues xp (Or.inl first))
      · exact Or.inl (known_compression_of_earlier_residues xp (Or.inr second))
      · exact Or.inr ⟨separated, ranked⟩
  · rintro (known | ⟨residue, comparison⟩)
    · exact canonical.mpr (Or.inl known)
    · exact canonical.mpr (Or.inr (canonical_separated_charge_of_residues (k + 3) v l vp lower residue comparison))

end CollatzResearch

#print axioms CollatzResearch.five_or_six_digit_word_iff_residual
