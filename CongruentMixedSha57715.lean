import Mathlib

open scoped BigOperators

namespace BSD.CongruentMixedSha57715

/-- The first-order directions on both axes contribute only when both
characters are nontrivial, after removing the Mordell-Weil summand. -/
def mixedLength (p m n : ℕ) : ℕ :=
  8 * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n, (p - 1) * p ^ min j k

theorem cyclic_lengths (p m n : ℕ) : mixedLength p m 0 = 0 ∧ mixedLength p 0 n = 0 := by
  simp [mixedLength]

theorem first_layer_lengths :
    mixedLength 13 1 1 = 96 ∧ mixedLength 13 2 1 = 192 ∧
    mixedLength 13 2 2 = 1536 ∧ mixedLength 13 3 3 = 20448 := by
  decide

theorem splitting_character_counts (p : ℕ) (j k : ℕ) :
    ((p - 1) * p ^ j) * ((p - 1) * p ^ k) =
      ((p - 1) * p ^ max j k) * ((p - 1) * p ^ min j k) := by
  rcases le_total j k with h | h
  · rw [max_eq_right h, min_eq_left h, mul_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- Multiplicities of the diagonal cyclic factors, indexed by depth from
the largest layer. -/
def diagonalMultiplicity (p n depth : ℕ) : ℕ :=
  8 * (p - 1) * p ^ (n - 1 - depth)

theorem second_diagonal_group_check :
    diagonalMultiplicity 13 2 0 = 1248 ∧
    diagonalMultiplicity 13 2 1 = 96 ∧
    mixedLength 13 2 2 =
      diagonalMultiplicity 13 2 0 + 3 * diagonalMultiplicity 13 2 1 := by
  decide

end BSD.CongruentMixedSha57715

#print axioms BSD.CongruentMixedSha57715.first_layer_lengths
#print axioms BSD.CongruentMixedSha57715.splitting_character_counts
#print axioms BSD.CongruentMixedSha57715.second_diagonal_group_check
