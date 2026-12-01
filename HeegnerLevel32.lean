import Mathlib

namespace BSD.HeegnerLevel32

/-- The quotient by the point \((0,0)\) on a cubic with a rational 2-torsion point. -/
theorem two_isogeny_equation {K : Type*} [Field K] (a b x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    let X := x + a + b / x
    let Y := y * (1 - b / x ^ 2)
    Y ^ 2 = X * (X ^ 2 - 2 * a * X + a ^ 2 - 4 * b) := by
  dsimp only
  rw [mul_pow, h]
  field_simp
  ring

/-- Shift the chosen non-dual kernel to the origin after a 2-isogeny. -/
theorem forward_kernel_shift {R : Type*} [CommRing R] (a r x : R) :
    let k := a + 2 * r
    (x + k) * ((x + k) ^ 2 - 2 * a * (x + k) + a ^ 2 - 4 * r ^ 2) =
      x * (x ^ 2 + (a + 6 * r) * x + 4 * r * (a + 2 * r)) := by
  dsimp only
  ring

/-- Coordinates from the successive signed ratios in a cyclic 32-isogeny. -/
theorem level32_coordinates {K : Type*} [Field K] (u v w : K)
    (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : v ^ 2 = (u + 2) ^ 2 / (2 * u))
    (hvw : w ^ 2 = (v + 2) ^ 2 / (2 * v)) :
    let x := (u + 2) / v
    let y := x * ((v + 2) / w)
    x ^ 2 = 2 * u ∧ y ^ 2 = x ^ 3 + 4 * x := by
  dsimp only
  set x := (u + 2) / v with hx
  set t := (v + 2) / w with ht
  have hx_sq : x ^ 2 = 2 * u := by
    rw [hx, div_pow, div_eq_iff (pow_ne_zero _ hv)]
    simpa [mul_comm] using ((eq_div_iff (mul_ne_zero h2 hu)).mp huv).symm
  have ht_sq : t ^ 2 = 2 * v := by
    rw [ht, div_pow, div_eq_iff (pow_ne_zero _ hw)]
    simpa [mul_comm] using ((eq_div_iff (mul_ne_zero h2 hv)).mp hvw).symm
  have hxv : x * v = u + 2 := by
    rw [hx, div_mul_cancel₀ _ hv]
  refine ⟨hx_sq, ?_⟩
  calc
    (x * t) ^ 2 = x ^ 2 * (2 * v) := by rw [mul_pow, ht_sq]
    _ = 2 * x * (u + 2) := by rw [← hxv]; ring
    _ = x ^ 3 + 4 * x := by linear_combination -x * hx_sq

/-- Numerator and denominator of the forgetful \(j\)-map in the level-32 model. -/
theorem j_map_polynomials {R : Type*} [CommRing R] (x t : R) (h : 4 * t = x ^ 4 - 8) :
    16 * (t ^ 2 - 3) = x ^ 8 - 16 * x ^ 4 + 16 ∧
      16 * (t ^ 2 - 4) = x ^ 4 * (x ^ 4 - 16) := by
  constructor <;> linear_combination (4 * t + x ^ 4 - 8) * h

/-- The contribution of a pair of opposite kernel points to Vélu's x-coordinate. -/
theorem velu_paired_x_coordinate {K : Type*} [Field K] (a b x c : K) (h : x ≠ c) :
    let f : K → K := fun z => z ^ 3 + a * z + b
    2 * (f x + f c) / (x - c) ^ 2 - 2 * x - 4 * c =
      2 * (3 * c ^ 2 + a) / (x - c) + 4 * f c / (x - c) ^ 2 := by
  dsimp only
  field_simp [sub_ne_zero.mpr h]
  ring

/-- Rewrite each kernel contribution as a logarithmic derivative of the kernel polynomial. -/
theorem velu_kernel_logarithm {K : Type*} [Field K] (a b x c : K) (h : x ≠ c) :
    let f : K → K := fun z => z ^ 3 + a * z + b
    2 * (3 * c ^ 2 + a) / (x - c) + 4 * f c / (x - c) ^ 2 =
      4 * f x / (x - c) ^ 2 - 2 * (3 * x ^ 2 + a) / (x - c) + 2 * (x - c) := by
  dsimp only
  field_simp [sub_ne_zero.mpr h]
  ring

/-- The two eigenvalues used to select the 32-level subgroups are distinct modulo two. -/
theorem cm_level32_eigenvalues (t : ZMod 32) :
    t ^ 2 - t + 2548 = (t - 4) * (t - 29) := by
  revert t
  decide

#print axioms two_isogeny_equation
#print axioms forward_kernel_shift
#print axioms level32_coordinates
#print axioms j_map_polynomials
#print axioms velu_paired_x_coordinate
#print axioms velu_kernel_logarithm
#print axioms cm_level32_eigenvalues

end BSD.HeegnerLevel32
