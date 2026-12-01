import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators

namespace HodgeResearch

/-- This is the ring identity for the primitive lift from X to X × ℙ^r.
The two hypotheses model the primitive vanishing on X and the top-degree
vanishing on the projective factor. -/
theorem primitiveMiddleLift {R : Type*} [CommRing R] (x h a : R) (r : ℕ)
    (hx : x ^ (r + 1) * a = 0) (hh : h ^ (r + 1) = 0) :
    (x + h) * ((∑ i ∈ Finset.range (r + 1), (-x) ^ i * h ^ (r - i)) * a) = 0 := by
  let s := ∑ i ∈ Finset.range (r + 1), (-x) ^ i * h ^ (r - i)
  have hsign : -x - h = -(x + h) := by
    simp [sub_eq_add_neg, neg_add_rev, add_comm]
  have telescope : s * (-(x + h)) = (-x) ^ (r + 1) - h ^ (r + 1) := by
    simpa only [s, Nat.add_sub_cancel, hsign] using geom_sum₂_mul (-x) h (r + 1)
  have vanish : (s * (-(x + h))) * a = 0 := by
    rw [telescope, hh, sub_zero, neg_pow, mul_assoc, hx, mul_zero]
  simpa only [s, mul_neg, neg_mul, neg_eq_zero, mul_left_comm, mul_assoc] using vanish

#print axioms HodgeResearch.primitiveMiddleLift

end HodgeResearch
