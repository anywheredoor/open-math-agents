import DyadicMixing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring

namespace CollatzResearch

open scoped BigOperators

/-- A dyadic source class fixes the odd count at its full depth, and its
shortcut image has progression period three to exactly that count. -/
theorem shortcut_translate_odd_count (k n t : Nat) :
    oddSteps k (n + 2 ^ k * t) = oddSteps k n ∧
      (shortcut^[k]) (n + 2 ^ k * t) = (shortcut^[k]) n + 3 ^ oddSteps k n * t := by
  induction k generalizing n t with
  | zero => simp [oddSteps]
  | succ k ih =>
    let y := (shortcut^[k]) n
    have source : n + 2 ^ (k + 1) * t = n + 2 ^ k * (2 * t) := by
      rw [pow_succ, Nat.mul_assoc]
    obtain ⟨count, translation⟩ := ih n (2 * t)
    have image : (shortcut^[k]) (n + 2 ^ (k + 1) * t) = y + 2 * (3 ^ oddSteps k n * t) := by
      rw [source, translation]
      dsimp [y]
      ac_rfl
    have same_parity : (y + 2 * (3 ^ oddSteps k n * t)) % 2 = y % 2 := by omega
    constructor
    · simp only [oddSteps, source, count]
      rw [← source, image, same_parity]
    · simp only [Function.iterate_succ_apply', oddSteps, image]
      rw [shortcut_translate]
      change shortcut y + (if y % 2 = 0 then 1 else 3) * (3 ^ oddSteps k n * t) =
        shortcut y + 3 ^ (oddSteps k n + y % 2) * t
      by_cases even : y % 2 = 0
      · simp [even]
      · have odd : y % 2 = 1 := by omega
        simp only [odd, Nat.reduceEqDiff, if_false, pow_succ, Nat.mul_assoc, Nat.mul_left_comm]

/-- The odd counts over a complete binary block have the exact binomial
moment, with no distributional assumption on the label being transported. -/
theorem shortcut_odd_count_moment (k : Nat) (weight : ℚ) :
    (∑ r ∈ Finset.range (2 ^ k), weight ^ oddSteps k r) = (1 + weight) ^ k := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    have pair (r : Nat) :
        weight ^ oddSteps (k + 1) r + weight ^ oddSteps (k + 1) (2 ^ k + r) =
          (1 + weight) * weight ^ oddSteps k r := by
      have shifted : 2 ^ k + r = r + 2 ^ k * 1 := by rw [Nat.mul_one, Nat.add_comm]
      obtain ⟨count, image⟩ := shortcut_translate_odd_count k r 1
      have added_odd : 3 ^ oddSteps k r % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
      simp only [Nat.mul_one] at count image
      simp only [oddSteps, shifted, Nat.mul_one, count, image]
      by_cases even : (shortcut^[k]) r % 2 = 0
      · have flip : ((shortcut^[k]) r + 3 ^ oddSteps k r) % 2 = 1 := by omega
        rw [even, flip, Nat.add_zero, pow_succ]
        ring
      · have odd : (shortcut^[k]) r % 2 = 1 := by omega
        have flip : ((shortcut^[k]) r + 3 ^ oddSteps k r) % 2 = 0 := by omega
        rw [odd, flip, Nat.add_zero, pow_succ]
        ring
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega, Finset.sum_range_add,
      ← Finset.sum_add_distrib]
    simp_rw [pair]
    rw [← Finset.mul_sum, ih, pow_succ']

/-- A block with zero odd steps consists entirely of exact halvings. -/
theorem shortcut_no_odd_steps (k n : Nat) (no_odds : oddSteps k n = 0) :
    2 ^ k * (shortcut^[k]) n = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := (shortcut^[k]) n
    have counts : oddSteps k n + y % 2 = 0 := no_odds
    have even : y % 2 = 0 := by omega
    have half : 2 * shortcut y = y := by simp only [shortcut, if_pos even]; omega
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_assoc]
    change 2 ^ k * (2 * shortcut y) = n
    rw [half]
    exact ih (by omega)

theorem shortcut_zero_odd_residue (k r : Nat) (below : r < 2 ^ k)
    (no_odds : oddSteps k r = 0) : r = 0 := by
  have fit := shortcut_no_odd_steps k r no_odds
  by_contra! positive
  have landed : 1 ≤ (shortcut^[k]) r := by
    by_contra! small
    rw [show (shortcut^[k]) r = 0 by omega, Nat.mul_zero] at fit
    omega
  have outside := Nat.mul_le_mul_left (2 ^ k) landed
  omega

private theorem shortcut_odd_count_le_clock (k n : Nat) : oddSteps k n ≤ k := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    change oddSteps k n + (shortcut^[k]) n % 2 ≤ k + 1
    omega

/-- At fixed numbers of even and odd steps, delaying the odd steps
maximizes the additive term. This is the corresponding integer envelope. -/
theorem shortcut_shifted_envelope (k n : Nat) :
    2 ^ k * ((shortcut^[k]) n + 1) ≤ 3 ^ oddSteps k n * (n + 2 ^ (k - oddSteps k n)) := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    let y := (shortcut^[k]) n
    let o := oddSteps k n
    have count_bound : o ≤ k := shortcut_odd_count_le_clock k n
    change 2 ^ k * (y + 1) ≤ 3 ^ o * (n + 2 ^ (k - o)) at ih
    rw [Function.iterate_succ_apply']
    change 2 ^ (k + 1) * (shortcut y + 1) ≤ 3 ^ (o + y % 2) * (n + 2 ^ (k + 1 - (o + y % 2)))
    by_cases even : y % 2 = 0
    · simp only [even, Nat.add_zero]
      rw [show k + 1 - o = (k - o) + 1 by omega]
      have step : 2 * (shortcut y + 1) = y + 1 + 1 := by simp only [shortcut, if_pos even]; omega
      have spare : 2 ^ k ≤ 3 ^ o * 2 ^ (k - o) := by
        have split : 2 ^ k = 2 ^ o * 2 ^ (k - o) := by rw [← pow_add, Nat.add_sub_of_le count_bound]
        rw [split]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) o)
      calc
        _ = 2 ^ k * (y + 1) + 2 ^ k := by
          rw [pow_succ, Nat.mul_assoc, step, Nat.mul_add, Nat.mul_one]
        _ ≤ 3 ^ o * (n + 2 ^ (k - o)) + 3 ^ o * 2 ^ (k - o) := Nat.add_le_add ih spare
        _ = _ := by rw [← Nat.mul_add, pow_succ, Nat.mul_two, Nat.add_assoc]
    · have odd : y % 2 = 1 := by omega
      rw [odd, show k + 1 - (o + 1) = k - o by omega]
      have step : 2 * (shortcut y + 1) = 3 * (y + 1) := by simp only [shortcut, if_neg even]; omega
      calc
        _ = 3 * (2 ^ k * (y + 1)) := by rw [pow_succ, Nat.mul_assoc, step]; ac_rfl
        _ ≤ 3 * (3 ^ o * (n + 2 ^ (k - o))) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ac_rfl

def shortcutBranchCutoff (k r X : Nat) : Nat :=
  (shortcut^[k]) r + 3 ^ oddSteps k r * ((X - r) / 2 ^ k)

private theorem last_branch_source_le (k : Nat) {r X : Nat} (below : r ≤ X) :
    r + 2 ^ k * ((X - r) / 2 ^ k) ≤ X := by
  have quotient : 2 ^ k * ((X - r) / 2 ^ k) ≤ X - r := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self ..
  omega

/-- The affine envelope applies at the last member of the residue class
below the source cutoff. -/
theorem shortcut_branch_cutoff_bound (k : Nat) {r X : Nat} (below : r ≤ X) :
    3 * (2 ^ k * shortcutBranchCutoff k r X) ≤ 3 ^ oddSteps k r * (3 * X + 2 ^ k) := by
  let t := (X - r) / 2 ^ k
  let n := r + 2 ^ k * t
  have step_le : n ≤ X := last_branch_source_le k below
  obtain ⟨count, image⟩ := shortcut_translate_odd_count k r t
  have transport := (affine_envelope k n).2
  change oddSteps k n = oddSteps k r at count
  change (shortcut^[k]) n = shortcutBranchCutoff k r X at image
  rw [count, image] at transport
  exact transport.trans (Nat.mul_le_mul_left _ (by omega))

theorem shortcut_branch_shifted_cutoff_bound (k : Nat) {r X : Nat} (below : r ≤ X) :
    2 ^ k * (shortcutBranchCutoff k r X + 1) ≤
      3 ^ oddSteps k r * (X + 2 ^ (k - oddSteps k r)) := by
  let t := (X - r) / 2 ^ k
  let n := r + 2 ^ k * t
  have step_le : n ≤ X := last_branch_source_le k below
  obtain ⟨count, image⟩ := shortcut_translate_odd_count k r t
  have transport := shortcut_shifted_envelope k n
  change oddSteps k n = oddSteps k r at count
  change (shortcut^[k]) n = shortcutBranchCutoff k r X at image
  rw [count, image] at transport
  exact transport.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right step_le _))

theorem shortcut_branch_cutoff_has_width (k r X : Nat) (below : r < 2 ^ k)
    (room : 8 * 2 ^ k ≤ X) : 7 * 3 ^ oddSteps k r ≤ shortcutBranchCutoff k r X := by
  have many : 7 ≤ (X - r) / 2 ^ k :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
  unfold shortcutBranchCutoff
  exact (Nat.mul_comm 7 _).le.trans ((Nat.mul_le_mul_left _ many).trans (Nat.le_add_left _ _))

/-- Along any actual source class, the shortcut image lies in the
corresponding residue class at the full ternary slope. -/
theorem shortcut_image_modEq (k n : Nat) :
    let r := n % 2 ^ k
    (shortcut^[k]) n ≡ (shortcut^[k]) r [MOD 3 ^ oddSteps k r] := by
  dsimp only
  let r := n % 2 ^ k
  have split : r + 2 ^ k * (n / 2 ^ k) = n := Nat.mod_add_div n (2 ^ k)
  have image := (shortcut_translate_odd_count k r (n / 2 ^ k)).2
  rw [split] at image
  rw [image, Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add

/-- The fixed-clock shortcut map is injective within any fixed input
residue class, even though distinct classes can have common images. -/
theorem shortcut_injOn_residue (k r : Nat) :
    Set.InjOn (shortcut^[k]) {n | n % 2 ^ k = r} := by
  intro n hn m hm equal
  change n % 2 ^ k = r at hn
  change m % 2 ^ k = r at hm
  have n_form : r + 2 ^ k * (n / 2 ^ k) = n := hn ▸ Nat.mod_add_div n (2 ^ k)
  have m_form : r + 2 ^ k * (m / 2 ^ k) = m := hm ▸ Nat.mod_add_div m (2 ^ k)
  have first := (shortcut_translate_odd_count k r (n / 2 ^ k)).2
  have last := (shortcut_translate_odd_count k r (m / 2 ^ k)).2
  rw [n_form] at first
  rw [m_form] at last
  rw [first, last] at equal
  have quotient := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) (Nat.add_left_cancel equal)
  rw [← n_form, ← m_form, quotient]

/-- Label mass on one dyadic prefix class is at most the label mass on
its ternary output class with the corresponding affine cutoff. -/
theorem shortcut_residue_prefix_count_le (label : Nat → ℚ) (nonneg : ∀ n, 0 ≤ label n)
    (stable : ∀ n, label (shortcut n) = label n) (k r X : Nat) :
    let period := 3 ^ oddSteps k r
    let intercept := (shortcut^[k]) r
    let Y := intercept + period * ((X - r) / 2 ^ k)
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % 2 ^ k = r), label n) ≤
      ∑ m ∈ (Finset.range (Y + 1)).filter (fun m => m % period = intercept % period), label m := by
  dsimp only
  let f := shortcut^[k]
  let source := (Finset.range (X + 1)).filter (fun n => n % 2 ^ k = r)
  let target := (Finset.range ((shortcut^[k]) r + 3 ^ oddSteps k r * ((X - r) / 2 ^ k) + 1)).filter
    (fun m => m % 3 ^ oddSteps k r = (shortcut^[k]) r % 3 ^ oddSteps k r)
  have along (n : Nat) : label (f n) = label n := by
    dsimp [f]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', stable, ih]
  have injective : Set.InjOn f source := by
    apply (shortcut_injOn_residue k r).mono
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have subset : source.image f ⊆ target := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨before, residue⟩ := Finset.mem_filter.mp hn
    have leX := Nat.lt_succ_iff.mp (Finset.mem_range.mp before)
    have split : r + 2 ^ k * (n / 2 ^ k) = n := residue ▸ Nat.mod_add_div n (2 ^ k)
    have quotient : n / 2 ^ k ≤ (X - r) / 2 ^ k := by
      have shifted : n - r = 2 ^ k * (n / 2 ^ k) := by omega
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2
      rw [Nat.mul_comm, ← shifted]
      exact Nat.sub_le_sub_right leX r
    have image := (shortcut_translate_odd_count k r (n / 2 ^ k)).2
    rw [split] at image
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · dsimp [f]
      rw [image]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ quotient) _
    · have congruence := shortcut_image_modEq k n
      dsimp at congruence
      rw [residue] at congruence
      exact congruence
  calc
    (∑ n ∈ source, label n) = ∑ n ∈ source, label (f n) := Finset.sum_congr rfl (fun n _ => (along n).symm)
    _ = ∑ m ∈ source.image f, label m := (Finset.sum_image injective).symm
    _ ≤ ∑ m ∈ target, label m := Finset.sum_le_sum_of_subset_of_nonneg subset (fun n _ _ => nonneg n)

end CollatzResearch

#print axioms CollatzResearch.shortcut_translate_odd_count
#print axioms CollatzResearch.shortcut_odd_count_moment
#print axioms CollatzResearch.shortcut_zero_odd_residue
#print axioms CollatzResearch.shortcut_branch_cutoff_bound
#print axioms CollatzResearch.shortcut_branch_cutoff_has_width
#print axioms CollatzResearch.shortcut_shifted_envelope
#print axioms CollatzResearch.shortcut_branch_shifted_cutoff_bound
#print axioms CollatzResearch.shortcut_image_modEq
#print axioms CollatzResearch.shortcut_residue_prefix_count_le
