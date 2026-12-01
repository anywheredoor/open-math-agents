import TwoHalvingCharge

namespace CollatzResearch

private theorem invert_sixtyfour_mod_243 {x r : Nat} (residue : (64 * x) % 243 = r) :
    x % 243 = (19 * r) % 243 := by
  have below : r < 243 := residue ▸ Nat.mod_lt (64 * x) (by decide)
  calc
    x % 243 = (19 * (64 * x)) % 243 := by
      rw [show 19 * (64 * x) = x + 243 * (5 * x) by omega, Nat.add_mul_mod_self_left]
    _ = (19 * r) % 243 := by
      rw [Nat.mul_mod 19 (64 * x), residue, Nat.mul_mod 19 r, Nat.mod_eq_of_lt below]

private theorem negative_eighth_unit_residues {x c : Nat} (positive : 0 < x) (unit : c % 3 ≠ 0)
    (relation : 8 * (8 * x - 7) = 81 * (c + 1)) : (8 * x) % 243 = 7 ∨ (8 * x) % 243 = 88 := by
  let y := (c + 1) / 8
  have factor : c + 1 = 8 * y := by dsimp [y]; omega
  have shift : 8 * x = 81 * y + 7 := by omega
  rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with zero | one
  · apply Or.inl
    have linear : 8 * x = 7 + 243 * (y / 3) := by omega
    rw [linear, Nat.add_mul_mod_self_left]
  · apply Or.inr
    have linear : 8 * x = 88 + 243 * (y / 3) := by omega
    rw [linear, Nat.add_mul_mod_self_left]

private theorem negative_eighth_merge_residues {x : Nat} (eight : 8 ∣ x)
    (ternary : (8 * x) % 243 = 7 ∨ (8 * x) % 243 = 88) : (x - 1) % 1944 = 1063 ∨ (x - 1) % 1944 = 1711 := by
  obtain ⟨u, rfl⟩ := eight
  simp only [← Nat.mul_assoc] at ternary
  change (64 * u) % 243 = 7 ∨ (64 * u) % 243 = 88 at ternary
  rcases ternary with first | second
  · have rem := invert_sixtyfour_mod_243 first
    change u % 243 = 133 at rem
    have shape := Nat.mod_add_div u 243
    rw [rem] at shape
    have linear : 8 * u - 1 = 1063 + 1944 * (u / 243) := by omega
    exact Or.inl (by rw [linear, Nat.add_mul_mod_self_left])
  · have rem := invert_sixtyfour_mod_243 second
    change u % 243 = 214 at rem
    have shape := Nat.mod_add_div u 243
    rw [rem] at shape
    have linear : 8 * u - 1 = 1711 + 1944 * (u / 243) := by omega
    exact Or.inr (by rw [linear, Nat.add_mul_mod_self_left])

/-- Through six ternary digits, only two residue classes of the separated
halving case can supply a unit charge beyond the four known classes. -/
theorem six_digit_word_requires_known_residues (k v l : Nat) (vp : 0 < v) (precision : l ≤ 6)
    (word : HasSmallerUnitWord (2 ^ (k + 3) * 3 ^ l, 2 ^ (k + 3) * v - 1)) :
    let q := 2 ^ (k + 3) * v - 1
    (q % 72 = 47 ∨ q % 72 = 71) ∨ (q % 216 = 103 ∨ q % 216 = 175) ∨ (q % 1944 = 1063 ∨ q % 1944 = 1711) := by
  let x := 2 ^ (k + 3) * v
  have positive : 0 < x := Nat.mul_pos (Nat.two_pow_pos _) vp
  have form : x = 8 * (2 ^ k * v) := by
    dsimp only [x]
    rw [pow_add (2 : Nat) k 3]
    change (2 ^ k * 8) * v = 8 * (2 ^ k * v)
    exact (Nat.mul_assoc _ _ _).trans (Nat.mul_left_comm _ _ _)
  change ((x - 1) % 72 = 47 ∨ (x - 1) % 72 = 71) ∨
    ((x - 1) % 216 = 103 ∨ (x - 1) % 216 = 175) ∨ ((x - 1) % 1944 = 1063 ∨ (x - 1) % 1944 = 1711)
  rcases six_digit_word_requires_separated_halves k v l vp precision word with known | more
  · obtain ⟨p, unit, first | second⟩ := known
    · let t := (x - 1) / 24
      have q_form : x - 1 = 24 * t + 23 := by dsimp only [t]; omega
      have p_form : p = 16 * t + 15 := by omega
      exact Or.inl (by omega)
    · let t := (x - 1) / 72
      have q_form : x - 1 = 72 * t + 31 := by dsimp only [t]; omega
      have p_form : p = 64 * t + 27 := by omega
      exact Or.inr (Or.inl (by omega))
  · obtain ⟨c, s, d, extra, total, _, unit, _, a, u, up, count, _, _, power, relation⟩ := more
    change 3 ^ (a + 4) ∣ 8 * x - 7 at power
    change 2 ^ (a + 3) * (8 * x - 7) = 3 ^ (a + 4) * (c.2 + 1) at relation
    apply Or.inr
    apply Or.inr
    apply negative_eighth_merge_residues (show 8 ∣ x from ⟨_, form⟩)
    rcases (show a = 0 ∨ a = 1 by omega) with zero | one
    · rw [zero] at relation
      change 8 * (8 * x - 7) = 81 * (c.2 + 1) at relation
      exact negative_eighth_unit_residues positive unit relation
    · rw [one] at power
      change 243 ∣ 8 * x - 7 at power
      have rem : (8 * x) % 243 = 7 := by omega
      exact Or.inl rem

end CollatzResearch

#print axioms CollatzResearch.six_digit_word_requires_known_residues
