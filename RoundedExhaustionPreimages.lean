import RoundedTernaryOrbit

namespace CollatzResearch

/-- The affine equation for a shortcut word determines a rounded
preimage of a binary lift whenever its positive solution is integral
and within one unit of the corresponding dyadic-ternary anchor. -/
theorem rounded_lift_has_preimage {b B l r : Nat} (residue : r < (2 : Nat) ^ l)
    (positive : shortcutAffineIntercept r l < (2 : Nat) ^ l * (2 ^ b + B))
    (integral : (3 : Nat) ^ oddSteps l r ∣ (2 : Nat) ^ l * (2 ^ b + B) - shortcutAffineIntercept r l)
    (upper : (2 : Nat) ^ l * B < shortcutAffineIntercept r l + 3 ^ oddSteps l r)
    (lower : shortcutAffineIntercept r l < (2 : Nat) ^ l * B + 3 ^ oddSteps l r) :
    ∃ q, 0 < q ∧ DyadicTernaryRounded (b + l) (oddSteps l r) q ∧ (shortcut^[l]) q = 2 ^ b + B := by
  let E := (2 : Nat) ^ l
  let D := (3 : Nat) ^ oddSteps l r
  let A := shortcutAffineIntercept r l
  let n := (2 : Nat) ^ b + B
  change A < E * n at positive
  change D ∣ E * n - A at integral
  change E * B < A + D at upper
  change A < E * B + D at lower
  obtain ⟨q, factor⟩ := integral
  have q_pos : 0 < q := by
    by_contra! zero
    rw [show q = 0 by omega, Nat.mul_zero] at factor
    omega
  have affine_q : D * q + A = E * n := by omega
  have affine_r : D * r + A = E * (shortcut^[l]) r := (shortcut_affine_intercept_identity r l).symm
  have mod_q : D * q + A ≡ 0 [MOD E] := by
    rw [affine_q, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right E n
  have mod_r : D * r + A ≡ 0 [MOD E] := by
    rw [affine_r, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right E _
  have coprime : Nat.Coprime E D :=
    ((show Nat.Coprime 2 3 by decide).pow_left l).pow_right (oddSteps l r)
  have mod_qr : q ≡ r [MOD E] := Nat.ModEq.cancel_left_of_coprime coprime
    (Nat.ModEq.add_right_cancel' A (mod_q.trans mod_r.symm))
  have representative : q % (2 : Nat) ^ l = r := by
    change q % E = r % E at mod_qr
    rwa [Nat.mod_eq_of_lt residue] at mod_qr
  obtain ⟨count, intercept⟩ := shortcut_residue_affine_data representative
  have walk : E * (shortcut^[l]) q = E * n := by
    have data := shortcut_affine_intercept_identity q l
    rw [count, intercept] at data
    exact data.trans affine_q
  have binary : E * n = (2 : Nat) ^ (b + l) + E * B := by
    dsimp only [n, E]
    rw [Nat.mul_add, ← pow_add, Nat.add_comm l b]
  have rounded : DyadicTernaryRounded (b + l) (oddSteps l r) q := by
    rw [binary] at affine_q
    change D * q < (2 : Nat) ^ (b + l) + D ∧ (2 : Nat) ^ (b + l) < D * (q + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨q, q_pos, rounded, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos l) walk⟩

/-- Any orbit point of a least-rank rounded counterexample has no
certificate reaching it from a smaller-rank rounded anchor. -/
def RoundedRankPreimageEscape (d n : Nat) : Prop :=
  ∀ b B l r, n = (2 : Nat) ^ b + B → r < (2 : Nat) ^ l → oddSteps l r < d →
    shortcutAffineIntercept r l < (2 : Nat) ^ l * n →
    (2 : Nat) ^ l * B < shortcutAffineIntercept r l + 3 ^ oddSteps l r →
    shortcutAffineIntercept r l < (2 : Nat) ^ l * B + 3 ^ oddSteps l r →
    ¬ ((3 : Nat) ^ oddSteps l r ∣ (2 : Nat) ^ l * n - shortcutAffineIntercept r l)

#print axioms rounded_lift_has_preimage

end CollatzResearch
