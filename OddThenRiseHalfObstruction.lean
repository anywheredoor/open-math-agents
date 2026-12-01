import AffineNormalization
import AffineParameter
import Mathlib.Tactic.NormNum

namespace CollatzResearch

private theorem affine_normalization_after_odd_refinement {start finish : AffineBranch}
    (normal : AffineNormalizes start finish) {scale : Nat} (odd : scale % 2 = 1) (shift : Nat) :
    AffineNormalizes (affineSubstitute start scale shift) (affineSubstitute finish scale shift) := by
  induction normal with
  | @done branch branch_odd =>
    apply AffineNormalizes.done
    change (branch.1 * scale) % 2 = 1
    rw [Nat.mul_mod, branch_odd, odd]
  | @step branch next finish first _ ih =>
    let move := if branch.2 % 2 = 0 then OrbitMove.half else .odd
    have accepted : checkedMove branch move = some next := first
    have path : checkedPath branch [move] = some next := by simp [checkedPath, accepted]
    exact (affine_normalizes_along_path (checked_path_substitute path scale shift)).mpr ih

/-- An odd restriction of the affine parameter preserves and reflects
the existence of a uniform ordinary orbit path between two branches. -/
theorem affine_path_after_odd_refinement_iff {a b : AffineBranch}
    (a_pos : 0 < a.1) (b_pos : 0 < b.1) {scale : Nat} (odd : scale % 2 = 1) (shift : Nat) :
    (∃ word, checkedPath (affineSubstitute a scale shift) word = some (affineSubstitute b scale shift)) ↔
      ∃ word, checkedPath a word = some b := by
  constructor
  · intro restricted
    have scale_pos : 0 < scale := by omega
    have refined_pos : 0 < (affineSubstitute a scale shift).1 := Nat.mul_pos a_pos scale_pos
    obtain ⟨common, left, right⟩ := (affine_path_iff_same_normal_form refined_pos).mp restricted
    obtain ⟨left_end, left_normal⟩ := affine_normal_form_exists a_pos
    obtain ⟨right_end, right_normal⟩ := affine_normal_form_exists b_pos
    have left_refined := affine_normalization_after_odd_refinement left_normal odd shift
    have right_refined := affine_normalization_after_odd_refinement right_normal odd shift
    have equal := (affine_normal_form_unique left_refined left).trans (affine_normal_form_unique right right_refined)
    have slopes : left_end.1 * scale = right_end.1 * scale := congrArg Prod.fst equal
    have same_slope := Nat.eq_of_mul_eq_mul_right scale_pos slopes
    have offsets : left_end.1 * shift + left_end.2 = right_end.1 * shift + right_end.2 := congrArg Prod.snd equal
    rw [same_slope] at offsets
    have same_offset := Nat.add_left_cancel offsets
    have same : left_end = right_end := Prod.ext same_slope same_offset
    exact (affine_path_iff_same_normal_form a_pos).mpr ⟨left_end, left_normal, same.symm ▸ right_normal⟩
  · rintro ⟨word, accepted⟩
    exact ⟨word, checked_path_substitute accepted scale shift⟩

/-- The earlier comparison from the aligned half has a different
normal form on the full binary progression of this certificate. -/
theorem half_comparison_has_no_affine_join_on_eighth_prefix_class :
    ¬ ∃ word, checkedPath (32768, 12629) word = some (16384, 6316) := by
  rw [affine_path_iff_same_normal_form (by decide : 0 < ((32768, 12629) : AffineBranch).1)]
  rintro ⟨endpoint, from_exit, from_half⟩
  have exit_path : checkedPath (32768, 12629)
      [.odd, .half, .half, .half, .half, .half, .half, .half, .half, .half, .odd, .half, .half, .half, .odd]
      = some (27, 11) := by norm_num [checkedPath, checkedMove, Option.bind]
  have half_path : checkedPath (16384, 6316)
      [.half, .half, .odd, .odd, .half, .odd, .half, .odd, .half, .half, .half, .half, .odd, .half]
      = some (243, 94) := by norm_num [checkedPath, checkedMove, Option.bind]
  have exit_normal := (affine_normalizes_along_path exit_path).mpr
    (AffineNormalizes.done (branch := (27, 11)) (by decide))
  have half_normal := (affine_normalizes_along_path half_path).mpr
    (AffineNormalizes.done (branch := (243, 94)) (by decide))
  have conflict := (affine_normal_form_unique exit_normal from_exit).trans
    (affine_normal_form_unique from_half half_normal)
  exact (by decide : (27, 11) ≠ (243, 94)) conflict

theorem half_comparison_has_no_affine_join_on_odd_refinement_of_eighth_prefix_class
    {scale : Nat} (odd : scale % 2 = 1) (shift : Nat) :
    ¬ ∃ word, checkedPath (affineSubstitute (32768, 12629) scale shift) word =
      some (affineSubstitute (16384, 6316) scale shift) := by
  intro path
  exact half_comparison_has_no_affine_join_on_eighth_prefix_class
    ((affine_path_after_odd_refinement_iff (by decide) (by decide) odd shift).mp path)

#print axioms affine_path_after_odd_refinement_iff
#print axioms half_comparison_has_no_affine_join_on_eighth_prefix_class
#print axioms half_comparison_has_no_affine_join_on_odd_refinement_of_eighth_prefix_class

end CollatzResearch
