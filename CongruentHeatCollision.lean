import Mathlib

/-! Real estimates used in the local heat deformation of the deflated completed L-function. -/

namespace BSD.CongruentHeatCollision

open Set

/-- A positive slope gives a unique collision in the time window. The value at
time zero bounds the distance of the collision from time zero. -/
theorem unique_collision {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {window slope radius : ℝ} (hr : 0 < radius) (hrw : radius ≤ window)
    (hs : 0 < slope) (hderiv : ∀ t ∈ Icc (-window) window, slope ≤ deriv f t)
    (hcenter : |f 0| < slope * radius) :
    ∃ t ∈ Icc (-window) window, f t = 0 ∧ |t| < radius ∧
      ∀ y ∈ Icc (-window) window, f y = 0 → y = t := by
  have hsmall : Icc (-radius) radius ⊆ Icc (-window) window :=
    Icc_subset_Icc (neg_le_neg hrw) hrw
  have hleft : -radius ∈ Icc (-window) window :=
    hsmall ⟨le_rfl, by linarith⟩
  have hmid : 0 ∈ Icc (-window) window := hsmall ⟨by linarith, hr.le⟩
  have hright : radius ∈ Icc (-window) window := hsmall ⟨by linarith, le_rfl⟩
  have hinc {x y : ℝ} (hx : x ∈ Icc (-window) window) (hy : y ∈ Icc (-window) window)
      (hxy : x ≤ y) : slope * (y - x) ≤ f y - f x :=
    (convex_Icc (-window) window).mul_sub_le_image_sub_of_le_deriv
      hf.continuous.continuousOn hf.differentiableOn
      (fun t ht => hderiv t (interior_subset ht)) x hx y hy hxy
  have hneg : f (-radius) < 0 := by
    linarith [hinc hleft hmid (show -radius ≤ 0 by linarith), (abs_lt.mp hcenter).2]
  have hpos : 0 < f radius := by
    linarith [hinc hmid hright hr.le, (abs_lt.mp hcenter).1]
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (show -radius ≤ radius by linarith)
    hf.continuous.continuousOn ⟨hneg.le, hpos.le⟩
  have hlt : |t| < radius := abs_lt.mpr ⟨
    lt_of_le_of_ne ht.1 (fun h => hneg.ne (by rw [h, heq])),
    lt_of_le_of_ne ht.2 (fun h => hpos.ne' (by rw [← h, heq]))⟩
  refine ⟨t, hsmall ht, heq, hlt, ?_⟩
  intro y hy hyzero
  rcases lt_trichotomy y t with h | h | h
  · have hi := hinc hy (hsmall ht) h.le
    rw [heq, hyzero, sub_self] at hi
    exact (not_le_of_gt (mul_pos hs (sub_pos.mpr h)) hi).elim
  · exact h
  · have hi := hinc (hsmall ht) hy h.le
    rw [heq, hyzero, sub_self] at hi
    exact (not_le_of_gt (mul_pos hs (sub_pos.mpr h)) hi).elim

/-- The quantitative collision bound for the congruent-number curve. -/
theorem collision_57715 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : ∀ t ∈ Icc (-(1 / 10 ^ 8) : ℝ) (1 / 10 ^ 8), 966 ≤ deriv f t)
    (hcenter : |f 0| < 1 / (2 * 10 ^ 20)) :
    ∃ t ∈ Icc (-(1 / 10 ^ 8) : ℝ) (1 / 10 ^ 8), f t = 0 ∧ |t| < 6 / 10 ^ 24 ∧
      ∀ y ∈ Icc (-(1 / 10 ^ 8) : ℝ) (1 / 10 ^ 8), f y = 0 → y = t := by
  refine unique_collision hf (by norm_num) (by norm_num) (by norm_num) hderiv ?_
  exact hcenter.trans (by norm_num)

/-- The heat equation constrains the local zero in the squared coordinate. -/
theorem squared_zero_speed {w velocity first second : ℝ}
    (hw : |w| ≤ 1 / 10 ^ 7) (hfirst : 482 ≤ first) (hsecond : |second| ≤ 960010)
    (heat : first * velocity + (2 * first + 4 * w * second) = 0) :
    |velocity + 2| < 1 / 1000 := by
  have hprod : first * (velocity + 2) = -(4 * w * second) := by linarith [heat]
  have hfirst' : 0 ≤ first := by linarith
  have habs := congrArg abs hprod
  simp only [abs_mul, abs_neg, abs_of_nonneg hfirst', abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
  have hright : |w| * |second| ≤ (1 / (10 : ℝ) ^ 7) * 960010 :=
    mul_le_mul hw hsecond (abs_nonneg _) (by positivity)
  have hleft := mul_le_mul_of_nonneg_right hfirst (abs_nonneg (velocity + 2))
  linarith only [habs, hright, hleft]

/-- The same linear coefficient dominates on the inner and outer disks. -/
theorem rouche_margin {r : ℝ} (hr : r = 1 / 10 ^ 7 ∨ r = 1 / 1600) :
    1 / 10 ^ 5 + 480000 * r ^ 2 / (1 - r) < 483 * r := by
  rcases hr with rfl | rfl <;> norm_num

theorem center_pair_radius : (5 / (10 : ℝ) ^ 21) / 482 < (33 / 10 ^ 13) ^ 2 := by
  norm_num

#print axioms collision_57715
#print axioms squared_zero_speed
#print axioms rouche_margin
#print axioms center_pair_radius

end BSD.CongruentHeatCollision
