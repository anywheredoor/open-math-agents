import SeparatedHalvingContinuation

namespace CollatzResearch

private def powerBranch (i j n : Nat) : AffineBranch := (2 ^ i * 3 ^ j, n)

private def OrdinaryPair (a b : AffineBranch) : Prop :=
  (∃ path, checkedPath a path = some b) ∧ (∃ path, checkedPath b path = some a)

private theorem OrdinaryPair.refl (a : AffineBranch) : OrdinaryPair a a := ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩

private theorem OrdinaryPair.trans {a b c : AffineBranch} (ab : OrdinaryPair a b) (bc : OrdinaryPair b c) :
    OrdinaryPair a c := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ab
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := bc
  exact ⟨⟨x ++ u, checked_paths_append hx hu⟩, ⟨v ++ y, checked_paths_append hv hy⟩⟩

private theorem OrdinaryPair.scale {a b : AffineBranch} (ab : OrdinaryPair a b) (d : Nat) :
    OrdinaryPair (affineSubstitute a d 0) (affineSubstitute b d 0) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ab
  exact ⟨⟨x, checked_path_substitute hx d 0⟩, ⟨y, checked_path_substitute hy d 0⟩⟩

private theorem scaled_branch (a b d : Nat) : affineSubstitute (a, b) d 0 = (a * d, b) := by
  simp [affineSubstitute]

private theorem power_branch_even (i j n : Nat) : powerBranch (i + 1) j n = (2 * (2 ^ i * 3 ^ j), n) := by
  simp [powerBranch, pow_succ' (2 : Nat), Nat.mul_assoc]

private theorem power_branch_ternary (i j n : Nat) : powerBranch i (j + 1) n = (3 * (2 ^ i * 3 ^ j), n) := by
  simp [powerBranch, pow_succ' (3 : Nat), Nat.mul_left_comm]

private theorem lifted_shortcut (i j n : Nat) :
    OrdinaryPair (powerBranch (i + 1) j n)
      (powerBranch i (j + if n % 2 = 0 then 0 else 1) (shortcut n)) := by
  by_cases even : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have base : OrdinaryPair (2, 2 * m) (1, m) := by
      refine ⟨⟨[.half], ?_⟩, ⟨[.double], by simp [checkedPath, checkedMove]⟩⟩
      simp [checkedPath, checkedMove, even, show 2 * m / 2 = m by omega]
    have image : shortcut (2 * m) = m := by simp [shortcut, even, show 2 * m / 2 = m by omega]
    have scaled := base.scale (2 ^ i * 3 ^ j)
    rw [if_pos even, Nat.add_zero, image, power_branch_even]
    simpa only [scaled_branch, Nat.one_mul, Nat.add_zero, powerBranch] using scaled
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have base : OrdinaryPair (2, 2 * m + 1) (3, 3 * m + 2) := by
      refine ⟨⟨[.odd], ?_⟩, ⟨[.inverseOdd], ?_⟩⟩
      · simp [checkedPath, checkedMove, show (2 * m + 1) % 2 = 1 by omega,
          show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega]
      · simp [checkedPath, checkedMove, show (3 * m + 2) % 3 = 2 by omega,
          show (2 * (3 * m + 2) - 1) / 3 = 2 * m + 1 by omega]
    have image : shortcut (2 * m + 1) = 3 * m + 2 := by
      simp [shortcut, show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega]
    have scaled := base.scale (2 ^ i * 3 ^ j)
    rw [if_neg even, image, power_branch_even, power_branch_ternary]
    simpa only [scaled_branch] using scaled

private theorem lifted_shortcut_iterate (k n : Nat) :
    ∃ s, s ≤ k ∧ ∀ i j, OrdinaryPair (powerBranch (i + k) j n) (powerBranch i (j + s) ((shortcut^[k]) n)) := by
  induction k generalizing n with
  | zero => exact ⟨0, by omega, fun i j => OrdinaryPair.refl _⟩
  | succ k ih =>
    let first := if n % 2 = 0 then 0 else 1
    obtain ⟨s, hs, rest⟩ := ih (shortcut n)
    refine ⟨first + s, ?_, ?_⟩
    · have upper : first ≤ 1 := by dsimp [first]; split <;> omega
      omega
    · intro i j
      have joined := (lifted_shortcut (i + k) j n).trans (rest i (j + first))
      simpa only [Nat.add_assoc, Function.iterate_succ_apply] using joined

private theorem cycle_even_to_ternary (i j : Nat) :
    OrdinaryPair (powerBranch (i + 2) j 1) (powerBranch i (j + 1) 1) := by
  have base : OrdinaryPair (4, 1) (3, 1) :=
    ⟨⟨[.odd, .half], by decide⟩, ⟨[.double, .inverseOdd], by decide⟩⟩
  have scaled := base.scale (2 ^ i * 3 ^ j)
  rw [power_branch_ternary]
  have even : powerBranch (i + 2) j 1 = (4 * (2 ^ i * 3 ^ j), 1) := by
    simp [powerBranch, show i + 2 = 2 + i by omega, pow_add, Nat.mul_assoc]
  rw [even]
  simpa only [scaled_branch] using scaled

private theorem cycle_even_to_ternary_iterate (m i j : Nat) :
    OrdinaryPair (powerBranch (i + 2 * m) j 1) (powerBranch i (j + m) 1) := by
  induction m generalizing i j with
  | zero => exact OrdinaryPair.refl _
  | succ m ih =>
    have first := cycle_even_to_ternary (i + 2 * m) j
    have joined := first.trans (ih i (j + 1))
    simpa only [show i + 2 * (m + 1) = i + 2 * m + 2 by omega,
      show j + 1 + m = j + (m + 1) by omega] using joined

/-- Lifting an ordinary loop through 1 preserves the binary exponent plus twice the ternary exponent. -/
theorem one_cycle_exponents_join {i j k l : Nat} (balance : i + 2 * j = k + 2 * l) :
    (∃ path, checkedPath (powerBranch i j 1) path = some (powerBranch k l 1)) ∧
    (∃ path, checkedPath (powerBranch k l 1) path = some (powerBranch i j 1)) := by
  change OrdinaryPair (powerBranch i j 1) (powerBranch k l 1)
  by_cases ordered : j ≤ l
  · have p := cycle_even_to_ternary_iterate (l - j) k j
    simpa only [show k + 2 * (l - j) = i by omega, show j + (l - j) = l by omega] using p
  · have p := cycle_even_to_ternary_iterate (j - l) i l
    have flips := And.intro p.2 p.1
    simpa only [OrdinaryPair, show i + 2 * (j - l) = k by omega, show l + (j - l) = j by omega] using flips

private theorem check_cycle_charge {bound start charge finish : AffineBranch} {pre post : List OrbitMove}
    (first : checkedPath start pre = some charge)
    (last : checkedPath (3 * charge.1, 3 * charge.2) post = some finish)
    (guard : 0 < charge.1 ∧ charge.1 % 6 = 0 ∧ (charge.2 % 6 = 1 ∨ charge.2 % 6 = 5) ∧
      charge.1 ≤ bound.1 ∧ charge.2 < bound.2) : HasRankedUnitComparison bound start finish := by
  obtain ⟨word, checked⟩ := checked_comparison_word_of_two_paths first last
  refine ⟨word, [charge], ?_, checked⟩
  intro c member
  have same : c = charge := by simpa only [List.mem_singleton] using member
  exact same ▸ guard

/-- Tripling a positive cofactor with intercept 1 changes the clock by one. -/
theorem one_cycle_charge_one {A q x : Nat} (positive : 0 < x) (small : 96 * x ≤ A) (above : 1 < q) :
    HasRankedUnitComparison (A, q) (96 * x, 1) (81 * x, 1) := by
  have last : checkedPath (288, 3) [.odd, .odd, .half, .half, .half] = some (81, 1) := by decide
  have scaled := checked_path_substitute last x 0
  have bridge : checkedPath (3 * (96 * x), 3 * 1) [.odd, .odd, .half, .half, .half] = some (81 * x, 1) := by
    simpa only [scaled_branch, ← Nat.mul_assoc] using scaled
  exact check_cycle_charge (pre := []) rfl bridge ⟨by omega, by omega, Or.inl rfl, small, above⟩

/-- Tripling a positive cofactor with intercept 7 changes the clock by minus one. -/
theorem one_cycle_charge_seven {A q x : Nat} (positive : 0 < x) (small : 6144 * x ≤ A) (above : 7 < q) :
    HasRankedUnitComparison (A, q) (729 * x, 1) (864 * x, 1) := by
  have first : checkedPath (729, 1)
      [.double, .double, .double, .inverseOdd, .double, .double, .inverseOdd, .double, .inverseOdd,
        .inverseOdd, .inverseOdd] = some (6144, 7) := by decide
  have last : checkedPath (18432, 21) [.odd, .half, .half, .half, .half, .half] = some (864, 1) := by decide
  have first' := checked_path_substitute first x 0
  have last' := checked_path_substitute last x 0
  simp only [scaled_branch] at first' last'
  have bridge : checkedPath (3 * (6144 * x), 3 * 7) [.odd, .half, .half, .half, .half, .half] = some (864 * x, 1) := by
    simpa only [← Nat.mul_assoc] using last'
  exact check_cycle_charge first' bridge ⟨by omega, by omega, Or.inl (by change (7 : Nat) % 6 = 1; decide), small, above⟩

private theorem ranked_refl (bound branch : AffineBranch) : HasRankedUnitComparison bound branch branch :=
  ⟨"", [], by simp, rfl⟩

private theorem ranked_trans {bound a b c : AffineBranch} (first : HasRankedUnitComparison bound a b)
    (second : HasRankedUnitComparison bound b c) : HasRankedUnitComparison bound a c := by
  obtain ⟨left, xs, gx, hx⟩ := first
  obtain ⟨right, ys, gy, hy⟩ := second
  refine ⟨left ++ right, xs ++ ys, ?_, checked_comparison_word_append hx hy⟩
  intro charge member
  rcases List.mem_append.mp member with in_x | in_y
  · exact gx charge in_x
  · exact gy charge in_y

private theorem power_branch_scale (i j a b n : Nat) :
    powerBranch (i + a) (j + b) n = ((2 ^ a * 3 ^ b) * (2 ^ i * 3 ^ j), n) := by
  apply Prod.ext
  · simp only [powerBranch, pow_add]
    ac_rfl
  · rfl

private theorem plus_charge_step {A q : Nat} (above : 7 < q) (i j : Nat)
    (small : (powerBranch (i + 5) (j + 1) 1).1 ≤ A) :
    HasRankedUnitComparison (A, q) (powerBranch (i + 5) (j + 1) 1) (powerBranch i (j + 4) 1) ∧
    (powerBranch i (j + 4) 1).1 ≤ (powerBranch (i + 5) (j + 1) 1).1 := by
  rw [power_branch_scale i j 5 1] at small ⊢
  simp only [show (2 : Nat) ^ 5 * 3 ^ 1 = 96 by decide] at small ⊢
  rw [show powerBranch i (j + 4) 1 = (81 * (2 ^ i * 3 ^ j), 1) by
    simpa only [Nat.add_zero, pow_zero, Nat.one_mul, show (3 : Nat) ^ 4 = 81 by decide] using
      power_branch_scale i j 0 4 1]
  have pos : 0 < (2 : Nat) ^ i * 3 ^ j := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  refine ⟨one_cycle_charge_one pos small (by omega), ?_⟩
  exact Nat.mul_le_mul_right _ (by decide : 81 ≤ 96)

private theorem minus_charge_step {A q : Nat} (above : 7 < q) (i j : Nat)
    (small : 16 * (powerBranch (i + 5) (j + 3) 1).1 ≤ A) :
    HasRankedUnitComparison (A, q) (powerBranch i (j + 6) 1) (powerBranch (i + 5) (j + 3) 1) := by
  rw [power_branch_scale i j 5 3] at small ⊢
  simp only [show (2 : Nat) ^ 5 * 3 ^ 3 = 864 by decide] at small ⊢
  have shape : powerBranch i (j + 6) 1 = (729 * (2 ^ i * 3 ^ j), 1) := by
    simpa only [Nat.add_zero, pow_zero, Nat.one_mul, show (3 : Nat) ^ 6 = 729 by decide] using
      power_branch_scale i j 0 6 1
  rw [shape]
  have pos : 0 < (2 : Nat) ^ i * 3 ^ j := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have cap : 6144 * ((2 : Nat) ^ i * 3 ^ j) ≤ A := by
    apply Nat.le_trans _ small
    omega
  exact one_cycle_charge_seven pos cap above

private theorem plus_charge_chain {A q : Nat} (above : 7 < q) (m i j : Nat)
    (small : (powerBranch (i + 5 * m) (j + 1) 1).1 ≤ A) :
    HasRankedUnitComparison (A, q) (powerBranch (i + 5 * m) (j + 1) 1)
      (powerBranch i ((j + 1) + 3 * m) 1) := by
  induction m generalizing j with
  | zero => exact ranked_refl _ _
  | succ m ih =>
    rw [show i + 5 * (m + 1) = i + 5 * m + 5 by omega] at small ⊢
    obtain ⟨first, lower⟩ := plus_charge_step above (i + 5 * m) j small
    rw [show j + 4 = (j + 3) + 1 by omega] at first lower
    have rest := ih (j + 3) (lower.trans small)
    have joined := ranked_trans first rest
    simpa only [show (j + 3 + 1) + 3 * m = (j + 1) + 3 * (m + 1) by omega] using joined

private theorem minus_cycle_slope_le (i j m : Nat) :
    (powerBranch i ((j + 3) + 3 * m) 1).1 ≤ (powerBranch (i + 5 * m) (j + 3) 1).1 := by
  rw [show powerBranch i ((j + 3) + 3 * m) 1 =
      (3 ^ (3 * m) * (2 ^ i * 3 ^ (j + 3)), 1) by
    simpa only [Nat.add_zero, pow_zero, Nat.one_mul] using power_branch_scale i (j + 3) 0 (3 * m) 1]
  rw [show powerBranch (i + 5 * m) (j + 3) 1 =
      (2 ^ (5 * m) * (2 ^ i * 3 ^ (j + 3)), 1) by
    simpa only [Nat.add_zero, pow_zero, Nat.mul_one] using power_branch_scale i (j + 3) (5 * m) 0 1]
  apply Nat.mul_le_mul_right
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide : (3 : Nat) ^ 3 ≤ 2 ^ 5) _

private theorem minus_charge_chain {A q : Nat} (above : 7 < q) (m i j : Nat)
    (small : 16 * (powerBranch (i + 5 * m) (j + 3) 1).1 ≤ A) :
    HasRankedUnitComparison (A, q) (powerBranch i ((j + 3) + 3 * m) 1)
      (powerBranch (i + 5 * m) (j + 3) 1) := by
  induction m generalizing i with
  | zero => exact ranked_refl _ _
  | succ m ih =>
    rw [show i + 5 * (m + 1) = i + 5 + 5 * m by omega] at small ⊢
    have middle : 16 * (powerBranch (i + 5) ((j + 3) + 3 * m) 1).1 ≤ A :=
      (Nat.mul_le_mul_left 16 (minus_cycle_slope_le (i + 5) j m)).trans small
    rw [show j + 3 + 3 * m = (j + 3 * m) + 3 by omega] at middle
    have first := minus_charge_step above i (j + 3 * m) middle
    rw [show j + 3 * m + 3 = (j + 3) + 3 * m by omega] at first
    have joined := ranked_trans first (ih (i + 5) small)
    simpa only [show j + 3 * m + 6 = (j + 3) + 3 * (m + 1) by omega] using joined

private theorem cycle_shrink_bound {r p m H i : Nat} (odds : p ≤ r) (large : r + 5 * m + 4 ≤ H) :
    16 * (powerBranch (i + 5 * m) (p + 3 * H) 1).1 ≤ 2 ^ (i + 2 * (3 * H) + r) := by
  have initial : (3 : Nat) ^ p ≤ 2 ^ (2 * r) := calc
    3 ^ p ≤ (2 ^ 2) ^ p := Nat.pow_le_pow_left (by decide) p
    _ = 2 ^ (2 * p) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have loops : (3 : Nat) ^ (3 * H) ≤ 2 ^ (5 * H) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) H
  have room : (3 : Nat) ^ (p + 3 * H) ≤ 2 ^ (2 * r + 5 * H) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul initial loops
  change 16 * (2 ^ (i + 5 * m) * 3 ^ (p + 3 * H)) ≤ 2 ^ (i + 2 * (3 * H) + r)
  calc
    _ ≤ 16 * (2 ^ (i + 5 * m) * 2 ^ (2 * r + 5 * H)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ room)
    _ = 2 ^ (4 + (i + 5 * m + (2 * r + 5 * H))) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Two finite orbits that reach 1 lift to a smaller-unit comparison on a
purely dyadic progression. The proof uses directed charges at intercepts 1
and 7 to balance the two affine clocks. -/
theorem smaller_unit_word_from_two_hits {q r t : Nat} (above : 7 < q)
    (first : (shortcut^[r]) q = 1) (second : (shortcut^[t]) (3 * q) = 1) :
    ∃ K, HasSmallerUnitWord (2 ^ K, q) := by
  obtain ⟨p, hp, liftFirst⟩ := lifted_shortcut_iterate r q
  obtain ⟨s, _, liftSecond⟩ := lifted_shortcut_iterate t (3 * q)
  let a := r + 2 * (1 + s)
  let b := t + 2 * p
  let m := (a - b) + (b - a)
  let H := r + 5 * m + 6
  let M := 3 * H
  let i := t + 5 * m
  let j := p + M
  let K := i + 2 * M + r
  have start := liftFirst (i + 2 * M) 0
  have startShape : powerBranch (i + 2 * M + r) 0 q = (2 ^ K, q) := by simp [powerBranch, K]
  rw [startShape, first, Nat.zero_add] at start
  have incoming := start.trans (cycle_even_to_ternary_iterate M i p)
  have enough : t ≤ K := by dsimp only [K, i]; omega
  have target := liftSecond (K - t) 1
  have targetShape : powerBranch (K - t + t) 1 (3 * q) = (3 * 2 ^ K, 3 * q) := by
    rw [show K - t + t = K by omega]
    simp [powerBranch, Nat.mul_comm]
  rw [targetShape, second] at target
  let targetCycle := powerBranch (K - t) (1 + s) 1
  have shrink : 16 * (powerBranch (i + 5 * m) j 1).1 ≤ 2 ^ K := cycle_shrink_bound hp (by dsimp only [H]; omega)
  have clocks : i + 2 * j + a = (K - t + 2 * (1 + s)) + b := by
    dsimp only [K, j, a, b]
    omega
  have jRoom : 3 * m + 3 ≤ j := by dsimp only [j, M, H]; omega
  refine ⟨K, ?_⟩
  change HasRankedUnitComparison (2 ^ K, q) (2 ^ K, q) (3 * 2 ^ K, 3 * q)
  by_cases direction : b ≤ a
  · have mi : 5 * m ≤ i := by dsimp only [i]; omega
    have ma : m = a - b := by dsimp only [m]; omega
    have slopeLe : (powerBranch i j 1).1 ≤ (powerBranch (i + 5 * m) j 1).1 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have startBound : (powerBranch i j 1).1 ≤ 2 ^ K := by omega
    have chain := plus_charge_chain (A := 2 ^ K) above m (i - 5 * m) (j - 1)
    rw [show i - 5 * m + 5 * m = i by omega, show j - 1 + 1 = j by omega] at chain
    have balanced : i - 5 * m + 2 * (j + 3 * m) = (K - t) + 2 * (1 + s) := by omega
    have align : OrdinaryPair (powerBranch (i - 5 * m) (j + 3 * m) 1) targetCycle :=
      one_cycle_exponents_join balanced
    exact (chain startBound).rebase incoming.1 (align.trans ⟨target.2, target.1⟩).1
  · have mb : m = b - a := by dsimp only [m]; omega
    have slopeLe : (powerBranch (i + 5 * m) (j - 3 * m) 1).1 ≤ (powerBranch (i + 5 * m) j 1).1 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have endBound : 16 * (powerBranch (i + 5 * m) (j - 3 * m) 1).1 ≤ 2 ^ K := by omega
    have chain := minus_charge_chain (A := 2 ^ K) above m i (j - 3 * m - 3)
    rw [show j - 3 * m - 3 + 3 = j - 3 * m by omega, show j - 3 * m + 3 * m = j by omega] at chain
    have balanced : i + 5 * m + 2 * (j - 3 * m) = (K - t) + 2 * (1 + s) := by omega
    have align : OrdinaryPair (powerBranch (i + 5 * m) (j - 3 * m) 1) targetCycle :=
      one_cycle_exponents_join balanced
    exact (chain endBound).rebase incoming.1 (align.trans ⟨target.2, target.1⟩).1

/-- A purely dyadic comparison cannot span a progression whose entire
fixed binary prefix consists of odd shortcuts. -/
theorem no_dyadic_word_with_all_odd_prefix (k v : Nat) (vp : 0 < v) :
    ¬ HasSmallerUnitWord (2 ^ (k + 3), 2 ^ (k + 3) * v - 1) := by
  intro comparison
  obtain ⟨word, charges, allowed, checked⟩ := comparison
  have initial : AffineNormalizes (2 ^ (k + 3), 2 ^ (k + 3) * v - 1)
      (3 ^ (k + 3), 3 ^ (k + 3) * v - 1) := by
    simpa only [Nat.mul_one] using normalizes_all_odd_pair (k + 3) 1 v (by decide) vp
  have final : AffineNormalizes (3 * 2 ^ (k + 3), 3 * (2 ^ (k + 3) * v - 1))
      (3 ^ k * 9, 3 ^ k * (9 * v) - 1) := by
    simpa only [Nat.mul_one] using triple_all_odd_normal_form k 1 v (by decide) vp
  obtain ⟨a, endOrCharge, path, trace⟩ := checked_comparison_word_ordinary_prefix checked
  have normal := (affine_normalizes_along_path trace).mp initial
  rcases endOrCharge with same | member
  · subst a
    have slopes : (3 : Nat) ^ (k + 3) = 3 ^ k * 9 := congrArg Prod.fst (affine_normal_form_unique normal final)
    rw [pow_add, show (3 : Nat) ^ 3 = 27 by decide] at slopes
    have positive : 0 < (3 : Nat) ^ k := Nat.pow_pos (by decide)
    omega
  · obtain ⟨positive, sixth, _, cap, _⟩ := allowed a member
    obtain ⟨i, s, d, count, dp, split, slope, _, _⟩ :=
      unit_slope_decomposition positive (by omega) normal rfl
    have strict : (2 : Nat) ^ d < 3 ^ d := Nat.pow_lt_pow_left (by decide) (by omega)
    have high : (2 : Nat) ^ (k + 3) < a.1 := calc
      _ = 2 ^ s * 2 ^ d := by rw [← pow_add, split]
      _ < 2 ^ s * 3 ^ d := Nat.mul_lt_mul_of_pos_left strict (Nat.two_pow_pos s)
      _ ≤ 2 ^ i * 3 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) count)
      _ = a.1 := slope.symm
    exact Nat.not_lt_of_ge cap high

/-- Any fixed upper bound on dyadic precision leaves an odd unit outside
all comparison progressions of depth at least three within that bound. -/
theorem bounded_dyadic_depth_misses_unit (B : Nat) :
    ∃ q, 7 < q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 ∧
      ∀ K, 3 ≤ K → K ≤ B → ¬ HasSmallerUnitWord (2 ^ K, q) := by
  let e := 2 * B + 5
  let x := 2 ^ e
  have lower : 32 ≤ x := by
    change 2 ^ 5 ≤ 2 ^ e
    exact Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have shape : x = 32 * 4 ^ B := by
    dsimp only [x, e]
    rw [pow_add, pow_mul]
    exact Nat.mul_comm ..
  have mod_four (k : Nat) : (4 : Nat) ^ k % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have mod_three : x % 3 = 2 := by
    rw [shape, Nat.mul_mod, mod_four]
  refine ⟨x - 1, by omega, by omega, by omega, ?_⟩
  intro K depth cap
  let k := K - 3
  let v := (2 : Nat) ^ (e - K)
  have size : k + 3 = K := by dsimp [k]; omega
  have fit : x = 2 ^ (k + 3) * v := by
    dsimp only [x, v]
    rw [← pow_add, size, show K + (e - K) = e by dsimp [e]; omega]
  rw [fit, ← size]
  exact no_dyadic_word_with_all_odd_prefix k v (Nat.two_pow_pos _)

end CollatzResearch

#print axioms CollatzResearch.one_cycle_exponents_join
#print axioms CollatzResearch.one_cycle_charge_one
#print axioms CollatzResearch.one_cycle_charge_seven
#print axioms CollatzResearch.smaller_unit_word_from_two_hits
#print axioms CollatzResearch.bounded_dyadic_depth_misses_unit
