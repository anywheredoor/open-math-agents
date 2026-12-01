import TernaryAlternatingProjection
import AlternatingRiseLifts
import OddThenRisePrefixComparisons

namespace CollatzResearch

set_option maxHeartbeats 400000 in
private theorem three_rise_ranked_affine_bounds {a d p k u periods shift : Nat}
    (multiple : 2 ≤ periods) (shift_le : shift ≤ 1)
    (shape : p = dyadicTernaryFloor a d + shift) (start : p = 2 ^ (k + 3) * u - 1)
    (tail_odd : u % 2 = 1) (run : ElevenRiseRun (pureOddThenHalf k u) 3)
    (growth : (3 : Nat) ^ (k + 9) ≤ 2 ^ (k + 9 + 4 * periods)) :
    let x := (elevenRise^[3]) (pureOddThenHalf k u)
    2 ^ (k + 3) ≤ 2 * (3 : Nat) ^ d ∧
    (3 : Nat) ^ (k + 9) * 2 ^ a < 3 ^ d * (2 ^ (k + 13) * x) ∧
    (3 : Nat) ^ d * (2 ^ (k + 13) * x) ≤
      3 ^ (k + 9) * 2 ^ a + 3 ^ d * (2 ^ (k + 13) * 2 ^ (4 * periods - 1)) := by
  let x := (elevenRise^[3]) (pureOddThenHalf k u)
  let h := k + 3
  let G := (3 : Nat) ^ (k + 9)
  let D := (3 : Nat) ^ d
  let E := (2 : Nat) ^ (k + 13)
  let A := (2 : Nat) ^ a
  let H := (2 : Nat) ^ h
  let j := 4 * periods
  let L := (2 : Nat) ^ (j - 1)
  let rem := A % D
  let distance := (shift + 1) * D - rem
  have p_plus : p + 1 = H * u := by
    have pos : 0 < H * u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    change p = H * u - 1 at start
    omega
  have small : shift + 1 < 2 ^ (h - 1) := by
    have clock : 2 ≤ h - 1 := by dsimp [h]; omega
    have base : (2 : Nat) ^ 2 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by decide) clock
    omega
  have shifted : dyadicTernaryFloor a d + (shift + 1) = H * u := by rw [← Nat.add_assoc, ← shape, p_plus]
  obtain ⟨_, divides, distance_pos, distance_cap⟩ := shifted_ternary_floor_exact_remainder_multiple
    (by omega : 0 < shift + 1) (by dsimp [h]; omega : 0 < h) small ⟨u, shifted⟩
  change H ∣ distance at divides
  change (shift + 1 - 1) * D < distance at distance_pos
  change distance ≤ (shift + 1) * D at distance_cap
  have distance_le : distance ≤ 2 * D :=
    distance_cap.trans (Nat.mul_le_mul_right _ (by omega))
  have d_bound : H ≤ 2 * D := (Nat.le_of_dvd (by omega) divides).trans distance_le
  have power : E = 1024 * H := by
    dsimp [E, H, h]
    rw [show k + 13 = 10 + (k + 3) by omega, pow_add]
    rfl
  have affine := pure_odd_then_rise_affine_form tail_odd run
  change 1024 * (x + 5) = 6561 + 3 ^ (6 + k + 3) * u at affine
  rw [show 6 + k + 3 = k + 9 by omega] at affine
  change 1024 * (x + 5) = 6561 + G * u at affine
  have initial : E * x = G * (p + 1) + 1441 * H := by
    have expanded : E * (x + 5) = G * (p + 1) + 6561 * H := by
      rw [power, p_plus]
      calc
        _ = H * (1024 * (x + 5)) := by ring
        _ = H * (6561 + G * u) := congrArg (fun n => H * n) affine
        _ = _ := by ring
    rw [Nat.mul_add, show E * 5 = 5120 * H by rw [power]; ring] at expanded
    omega
  have remainder_small : rem < D := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have euclid : D * dyadicTernaryFloor a d + rem = A := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div A D
  have weighted : D * (p + 1) = A + distance := by
    rw [shape, Nat.add_assoc, Nat.mul_add, Nat.mul_comm D (shift + 1)]
    dsimp only [distance]
    omega
  have exact_offset : D * (E * x) = G * A + (G * distance + 1441 * D * H) := by
    rw [initial, Nat.mul_add, Nat.mul_left_comm D G, weighted]
    ring
  have growth_scaled : G ≤ H * (64 * 2 ^ j) := by
    dsimp [G, H, h, j]
    have split : (2 : Nat) ^ (k + 9 + 4 * periods) = 2 ^ (k + 3) * (64 * 2 ^ (4 * periods)) := by
      rw [show k + 9 + 4 * periods = (k + 3) + (6 + 4 * periods) by omega, pow_add, pow_add (2 : Nat) 6]
      rfl
    rwa [← split]
  have cap_constant : 128 * 2 ^ j + 1441 ≤ 1024 * L := by
    have big : 128 ≤ L := by
      change (2 : Nat) ^ 7 ≤ 2 ^ (j - 1)
      exact Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
    have twice : (2 : Nat) ^ j = 2 * L := by dsimp [L]; rw [← pow_succ']; congr; dsimp [j]; omega
    rw [twice]
    omega
  have offset_small : G * distance + 1441 * D * H ≤ D * (E * L) := by
    calc
      _ ≤ (H * (64 * 2 ^ j)) * (2 * D) + 1441 * D * H :=
        Nat.add_le_add_right (Nat.mul_le_mul growth_scaled distance_le) _
      _ = (D * H) * (128 * 2 ^ j + 1441) := by ring
      _ ≤ (D * H) * (1024 * L) := Nat.mul_le_mul_left _ cap_constant
      _ = _ := by rw [power]; ring
  refine ⟨d_bound, ?_, ?_⟩
  · change G * A < D * (E * x)
    rw [exact_offset]
    have correction := Nat.mul_pos (Nat.pow_pos (by decide) : 0 < G) (show 0 < distance by omega)
    exact Nat.lt_add_of_pos_right (correction.trans_le (Nat.le_add_right _ _))
  · change D * (E * x) ≤ G * A + D * (E * L)
    rw [exact_offset]
    exact Nat.add_le_add_left offset_small _

/-- With enough eleven-step periods relative to the initial odd run, a
smaller ternary denominator certifies the exit shifted by eighteen. -/
theorem ternary_rank_supplies_alternating_exit_plus_eighteen (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d p k u periods shift y : Nat} (multiple : 2 ≤ periods) (shift_le : shift ≤ 1)
    (shape : p = dyadicTernaryFloor a d + shift) (start : p = 2 ^ (k + 3) * u - 1)
    (tail_odd : u % 2 = 1) (run : ElevenRiseRun (pureOddThenHalf k u) 3)
    (step : AlternatingRiseStep ((elevenRise^[3]) (pureOddThenHalf k u)) periods y)
    (growth : (3 : Nat) ^ (k + 9) ≤ 2 ^ (k + 9 + 4 * periods))
    (previous : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    label (y + 18) = true := by
  obtain ⟨_, _, v, v_odd, source, finish⟩ := alternating_rise_step_iff_exponents.mp step
  obtain ⟨d_bound, lower, upper⟩ := three_rise_ranked_affine_bounds multiple shift_le shape start tail_odd run growth
  have v_pos : 0 < v := by omega
  have growth : (3 : Nat) ^ (k + 3 + 6) ≤ 2 ^ (k + 3 + 6 + 4 * periods) := growth
  have lower : (3 : Nat) ^ (k + 3 + 6) * 2 ^ a <
      3 ^ d * (2 ^ (k + 3 + 10) * (elevenRise^[3]) (pureOddThenHalf k u)) := lower
  have upper : (3 : Nat) ^ d * (2 ^ (k + 3 + 10) * (elevenRise^[3]) (pureOddThenHalf k u)) ≤
      3 ^ (k + 3 + 6) * 2 ^ a + 3 ^ d * (2 ^ (k + 3 + 10) * 2 ^ (4 * periods - 1)) := upper
  obtain ⟨_, rank, projection⟩ := alternating_entry_rank_projection multiple v_pos source d_bound growth lower upper
  have positive_prefix : 0 < 2 ^ (7 * periods + 2) * v - 1 := by
    have at_least : 2 ≤ (2 : Nat) ^ (7 * periods + 2) := by
      change (2 : Nat) ^ 1 ≤ 2 ^ (7 * periods + 2)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.sub_pos_of_lt (at_least.trans (Nat.le_mul_of_pos_right _ v_pos))
  have good := previous (d - (k + 3 + 6)) (by omega) (a - (k + 3 + 10 + 4 * periods))
    (projection.symm ▸ positive_prefix)
  rw [projection] at good
  have moved := shortcut_iterate_label label halve odd_step (7 * periods + 2) (2 ^ (7 * periods + 2) * v - 1)
  rw [all_odd_stretch v_pos, show 3 ^ (7 * periods + 2) * v - 1 = 2 * (y + 18) by omega, halve] at moved
  exact moved.trans good

#print axioms ternary_rank_supplies_alternating_exit_plus_eighteen

end CollatzResearch
