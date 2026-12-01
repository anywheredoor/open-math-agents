import Mathlib

namespace BSD.CongruentTwistAverages

/-- A prescribed squareclass of a value of the cubic gives a point on the twist. -/
theorem prescribed_twist_point {R : Type*} [CommRing R] (d x e u : R)
    (h : x ^ 3 - d ^ 2 * x = e * u ^ 2) :
    (e ^ 2 * u) ^ 2 = (e * x) ^ 3 - (d * e) ^ 2 * (e * x) := by
  linear_combination -(e ^ 3) * h

/-- The split and nonsplit Euler factors combine by the sum and difference
of their probabilities. -/
theorem split_euler_mean {F : Type*} [Field F] (x a u v : F)
    (hPlus : 1 - a * x + x ^ 2 ≠ 0) (hMinus : 1 + a * x + x ^ 2 ≠ 0) :
    u / (1 - a * x + x ^ 2) + v / (1 + a * x + x ^ 2) =
      ((u + v) * (1 + x ^ 2) + (u - v) * a * x) /
        ((1 - a * x + x ^ 2) * (1 + a * x + x ^ 2)) := by
  field_simp
  ring

/-- The odd term of the fourth-power count supplies the leading split bias. -/
theorem fourth_count_difference {R : Type*} [CommRing R] (q a : R) :
    (q - a) ^ 4 - (q + a) ^ 4 = -8 * q * a * (q ^ 2 + a ^ 2) := by
  ring

end BSD.CongruentTwistAverages

#print axioms BSD.CongruentTwistAverages.prescribed_twist_point
#print axioms BSD.CongruentTwistAverages.split_euler_mean
#print axioms BSD.CongruentTwistAverages.fourth_count_difference
