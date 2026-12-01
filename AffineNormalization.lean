import AffineOrbitPaths
import SharperTripling

namespace CollatzResearch

/-- Take a forward shortcut while the parity is fixed over the affine branch. -/
def affineForward (branch : AffineBranch) : Option AffineBranch :=
  checkedMove branch (if branch.2 % 2 = 0 then .half else .odd)

/-- Follow the forward shortcuts until the affine slope is odd. -/
inductive AffineNormalizes : AffineBranch → AffineBranch → Prop where
  | done {branch : AffineBranch} (odd : branch.1 % 2 = 1) : AffineNormalizes branch branch
  | step {branch next finish : AffineBranch} (edge : affineForward branch = some next)
      (rest : AffineNormalizes next finish) : AffineNormalizes branch finish

private theorem affineForward_none_of_odd {branch : AffineBranch} (odd : branch.1 % 2 = 1) :
    affineForward branch = none := by
  unfold affineForward
  split <;> simp [checkedMove, odd]

theorem affine_normal_form_unique {branch x y : AffineBranch}
    (first : AffineNormalizes branch x) (second : AffineNormalizes branch y) : x = y := by
  induction first generalizing y with
  | done odd =>
    cases second with
    | done => rfl
    | step edge _ => rw [affineForward_none_of_odd odd] at edge; contradiction
  | step edge tail ih =>
    cases second with
    | done odd => rw [affineForward_none_of_odd odd] at edge; contradiction
    | step other other_tail =>
      have same := Option.some.inj (edge.symm.trans other)
      subst same
      exact ih other_tail

private theorem affineForward_half {a b : Nat} (even : b % 2 = 0) :
    affineForward (2 * a, b) = some (a, b / 2) := by
  simp only [affineForward, if_pos even, checkedMove]
  have slope : 2 * a % 2 = 0 := by omega
  simp [slope, even]

private theorem affineForward_odd {a b : Nat} (odd : b % 2 = 1) :
    affineForward (2 * a, b) = some (3 * a, (3 * b + 1) / 2) := by
  simp only [affineForward, if_neg (by omega : b % 2 ≠ 0), checkedMove]
  have slope : 2 * a % 2 = 0 := by omega
  simp [slope, odd, show 3 * (2 * a) / 2 = 3 * a by omega]

private theorem normalizes_along_forward {start next endpt : AffineBranch}
    (edge : affineForward start = some next) :
    AffineNormalizes start endpt ↔ AffineNormalizes next endpt := by
  constructor
  · intro r
    cases r with
    | done odd => rw [affineForward_none_of_odd odd] at edge; contradiction
    | step other tail =>
      have same := Option.some.inj (edge.symm.trans other)
      subst same
      exact tail
  · exact AffineNormalizes.step edge

/-- An ordinary affine edge, in either direction, preserves the normal form. -/
theorem affine_normalizes_along_move {start next endpt : AffineBranch} {move : OrbitMove}
    (accepted : checkedMove start move = some next) :
    AffineNormalizes start endpt ↔ AffineNormalizes next endpt := by
  rcases start with ⟨a, b⟩
  cases move with
  | half =>
    have guard : a % 2 = 0 ∧ b % 2 = 0 := by
      by_contra no
      simp [checkedMove, no] at accepted
    apply normalizes_along_forward
    simpa only [affineForward, Prod.snd, if_pos guard.2] using accepted
  | odd =>
    have guard : a % 2 = 0 ∧ b % 2 = 1 := by
      by_contra no
      simp [checkedMove, no] at accepted
    apply normalizes_along_forward
    simpa only [affineForward, Prod.snd, if_neg (by omega : b % 2 ≠ 0)] using accepted
  | double =>
    simp only [checkedMove, Option.some.injEq] at accepted
    subst next
    apply (normalizes_along_forward ?_).symm
    simpa only [show 2 * b / 2 = b by omega] using
      (affineForward_half (a := a) (b := 2 * b) (by omega))
  | inverseOdd =>
    have guard : a % 3 = 0 ∧ b % 3 = 2 := by
      by_contra no
      simp [checkedMove, no] at accepted
    simp only [checkedMove, if_pos guard, Option.some.injEq] at accepted
    subst next
    have coefficient : 2 * a / 3 = 2 * (a / 3) := by omega
    have base_odd : ((2 * b - 1) / 3) % 2 = 1 := by omega
    have new_base : (3 * ((2 * b - 1) / 3) + 1) / 2 = b := by omega
    have new_slope : 3 * (a / 3) = a := by omega
    rw [coefficient]
    apply (normalizes_along_forward ?_).symm
    simpa only [new_base, new_slope] using affineForward_odd (a := a / 3) base_odd

theorem affine_normalizes_along_path {start finish endpt : AffineBranch} {word : List OrbitMove}
    (accepted : checkedPath start word = some finish) :
    AffineNormalizes start endpt ↔ AffineNormalizes finish endpt := by
  induction word generalizing start with
  | nil =>
    have same : start = finish := by simpa only [checkedPath, Option.some.injEq] using accepted
    rw [same]
  | cons move rest ih =>
    cases first : checkedMove start move with
    | none => simp [checkedPath, first] at accepted
    | some next =>
      have tail : checkedPath next rest = some finish := by simpa [checkedPath, first] using accepted
      exact (affine_normalizes_along_move first).trans (ih tail)

/-- The shifted constants along a normalizing path, with separate counts
for odd shortcuts and halvings. -/
inductive AffineShiftSteps : Nat → Nat → Nat → Nat → Prop where
  | done (x : Nat) : AffineShiftSteps x x 0 0
  | odd {x y z s h : Nat} (step : 2 * y = 3 * x) (tail : AffineShiftSteps y z s h) :
      AffineShiftSteps x z (s + 1) h
  | half {x y z s h : Nat} (step : 2 * y = x + 1) (tail : AffineShiftSteps y z s h) :
      AffineShiftSteps x z s (h + 1)

private theorem prepend_odd_shift {x y z a : Nat} (step : 2 * y = 3 * x)
    (tail : 2 ^ a * z = 3 ^ a * y) : 2 ^ (a + 1) * z = 3 ^ (a + 1) * x := by
  calc
    2 ^ (a + 1) * z = 2 * (2 ^ a * z) := by rw [pow_succ', Nat.mul_assoc]
    _ = 2 * (3 ^ a * y) := by rw [tail]
    _ = 3 ^ a * (2 * y) := Nat.mul_left_comm _ _ _
    _ = 3 ^ (a + 1) * x := by rw [step, pow_succ, Nat.mul_assoc]

theorem AffineShiftSteps.no_halves {x z s : Nat} (trace : AffineShiftSteps x z s 0) :
    2 ^ s * z = 3 ^ s * x := by
  generalize zero : (0 : Nat) = h at trace
  induction trace with
  | done => simp
  | odd step _ ih => exact prepend_odd_shift step (ih zero)
  | half _ _ _ => omega

theorem AffineShiftSteps.first_half {x z s h : Nat} (trace : AffineShiftSteps x z s (h + 1)) :
    ∃ a b y next, a + b = s ∧ 2 ^ a * y = 3 ^ a * x ∧ 2 * next = y + 1 ∧
      AffineShiftSteps next z b h := by
  generalize index : h + 1 = halves at trace
  induction trace with
  | done => omega
  | odd step _ ih =>
    obtain ⟨a, b, y, next, count, scaling, halve, remaining⟩ := ih index
    exact ⟨a + 1, b, y, next, by omega, prepend_odd_shift step scaling, halve, remaining⟩
  | @half x y z s rem step tail _ =>
    have same : rem = h := by omega
    subst rem
    exact ⟨0, s, x, y, by simp, by simp, step, tail⟩

/-- A path with two halves splits into three exact runs of odd shortcuts. -/
theorem AffineShiftSteps.two_halves {x z s : Nat} (trace : AffineShiftSteps x z s 2)
    (even : x % 2 = 0) :
    ∃ a m b u v w y, 0 < a ∧ a + m + b = s ∧
      2 ^ a * u = 3 ^ a * x ∧ 2 * v = u + 1 ∧
      2 ^ m * w = 3 ^ m * v ∧ 2 * y = w + 1 ∧ 2 ^ b * z = 3 ^ b * y := by
  obtain ⟨a, rest, u, v, count, first, left, afterFirst⟩ := trace.first_half (h := 1)
  obtain ⟨m, b, w, y, count', middle, right, afterSecond⟩ := afterFirst.first_half (h := 0)
  have odd_start : 0 < a := by
    by_contra none
    have zero : a = 0 := by omega
    simp only [zero, pow_zero, Nat.one_mul] at first
    omega
  exact ⟨a, m, b, u, v, w, y, odd_start, by omega, first, left, middle, right, afterSecond.no_halves⟩

def AffineOneHalfConstant (i s constant shiftedEnd : Nat) : Prop :=
  ∃ before after, before + after = s ∧ (constant % 2 = 1 → 0 < before) ∧
    2 ^ i * shiftedEnd = 3 ^ s * (constant + 1) + 2 ^ before * 3 ^ after ∧
    3 ^ after ∣ shiftedEnd ∧
    (0 < before ∨ 3 ∣ constant + 1 → ¬ 3 ^ (after + 1) ∣ shiftedEnd)

private theorem initial_half_constant {i c z : Nat} (even : c % 2 = 0)
    (all_odd : 2 ^ i * z = 3 ^ i * (c / 2 + 1)) : AffineOneHalfConstant (i + 1) i c z := by
  have scaled : 2 ^ (i + 1) * z = 3 ^ i * (c + 1 + 1) := by
    rw [pow_succ' (2 : Nat), Nat.mul_assoc, all_odd,
      show 2 * (3 ^ i * (c / 2 + 1)) = 3 ^ i * (2 * (c / 2 + 1)) by ac_rfl,
      show 2 * (c / 2 + 1) = c + 1 + 1 by omega]
  have common : 3 ^ i ∣ 2 ^ (i + 1) * z := by rw [scaled]; exact Nat.dvd_mul_right _ _
  have coprime : Nat.Coprime 3 2 := by decide
  refine ⟨0, i, by simp, by omega, ?_, ((coprime.pow_left i).pow_right (i + 1)).dvd_of_dvd_mul_left common, ?_⟩
  · simpa only [Nat.mul_add, Nat.mul_one, pow_zero, Nat.one_mul] using scaled
  · intro input extra
    have three_input : 3 ∣ c + 1 := by
      rcases input with no | yes
      · omega
      · exact yes
    have product : 3 ^ (i + 1) ∣ 3 ^ i * (c + 1 + 1) := by
      rw [← scaled]
      exact Nat.dvd_mul_left_of_dvd extra _
    rw [pow_succ (3 : Nat), Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3))] at product
    omega

/-- Count the odd shortcuts during affine normalization. With at most one
halving, also track how the shifted constant and its ternary valuation change. -/
theorem affine_normalization_slope (i u b : Nat) (odd : u % 2 = 1) :
    ∃ endpoint s, AffineNormalizes (2 ^ i * u, b) endpoint ∧ s ≤ i ∧ endpoint.1 = 3 ^ s * u ∧
      (s = i → 2 ^ i * (endpoint.2 + 1) = 3 ^ i * (b + 1)) ∧
      (s + 1 = i → AffineOneHalfConstant i s b (endpoint.2 + 1)) ∧
      AffineShiftSteps (b + 1) (endpoint.2 + 1) s (i - s) := by
  induction i generalizing u b with
  | zero =>
    exact ⟨(u, b), 0, by simpa only [pow_zero, Nat.one_mul] using AffineNormalizes.done (branch := (u, b)) odd,
      Nat.le_refl _, by simp, by simp, by omega, .done _⟩
  | succ i ih =>
    rw [pow_succ', Nat.mul_assoc]
    by_cases even : b % 2 = 0
    · obtain ⟨endpoint, s, tail, small, slope, constant, _, trace⟩ := ih u (b / 2) odd
      refine ⟨endpoint, s, .step (affineForward_half even) tail, by omega, slope, by omega, ?_, ?_⟩
      · intro clock
        have same : s = i := by omega
        subst s
        exact initial_half_constant even (constant rfl)
      · rw [show i + 1 - s = (i - s) + 1 by omega]
        exact .half (by omega) trace
    · obtain ⟨endpoint, s, tail, small, slope, constant, one_half, trace⟩ := ih (3 * u) ((3 * b + 1) / 2) (by omega)
      have first : affineForward (2 * (2 ^ i * u), b) = some (2 ^ i * (3 * u), (3 * b + 1) / 2) := by
        have reorder : 3 * (2 ^ i * u) = 2 ^ i * (3 * u) := by ac_rfl
        simpa only [reorder] using affineForward_odd (a := 2 ^ i * u) (by omega : b % 2 = 1)
      have end_slope : endpoint.1 = 3 ^ (s + 1) * u := by rw [slope, pow_succ, Nat.mul_assoc]
      have next_constant : 2 * ((3 * b + 1) / 2 + 1) = 3 * (b + 1) := by omega
      refine ⟨endpoint, s + 1, .step first tail, by omega, end_slope, ?_, ?_, ?_⟩
      · intro every_odd
        have translated := constant (Nat.succ.inj every_odd)
        calc
          2 * 2 ^ i * (endpoint.2 + 1) = 2 * (2 ^ i * (endpoint.2 + 1)) := by ac_rfl
          _ = 2 * (3 ^ i * ((3 * b + 1) / 2 + 1)) := by rw [translated]
          _ = 3 ^ i * (2 * ((3 * b + 1) / 2 + 1)) := by ac_rfl
          _ = 3 ^ i * (3 * (b + 1)) := by rw [next_constant]
          _ = 3 ^ (i + 1) * (b + 1) := by rw [pow_succ, Nat.mul_assoc]
      · intro clock
        obtain ⟨a, j, lengths, _, relation, divides, exact_power⟩ := one_half (by omega)
        refine ⟨a + 1, j, by omega, by omega, ?_, divides, ?_⟩
        · calc
            2 ^ (i + 1) * (endpoint.2 + 1) = 2 * (2 ^ i * (endpoint.2 + 1)) := by
              rw [pow_succ', Nat.mul_assoc]
            _ = 2 * (3 ^ s * ((3 * b + 1) / 2 + 1) + 2 ^ a * 3 ^ j) := by rw [relation]
            _ = 3 ^ s * (2 * ((3 * b + 1) / 2 + 1)) + (2 * 2 ^ a) * 3 ^ j := by
              rw [Nat.mul_add, Nat.mul_left_comm 2 (3 ^ s), Nat.mul_assoc 2 (2 ^ a)]
            _ = 3 ^ (s + 1) * (b + 1) + 2 ^ (a + 1) * 3 ^ j := by
              rw [next_constant, pow_succ (3 : Nat), pow_succ' (2 : Nat), Nat.mul_assoc (3 ^ s) 3]
        · intro _
          exact exact_power (Or.inr (by omega))
      · rw [show i + 1 - (s + 1) = i - s by omega]
        exact .odd next_constant trace

theorem affine_normal_form_exists {branch : AffineBranch} (positive : 0 < branch.1) :
    ∃ endpoint, AffineNormalizes branch endpoint := by
  rcases branch with ⟨a, b⟩
  obtain ⟨i, u, form, odd⟩ := power_two_odd_part a positive
  obtain ⟨endpoint, _, tail, _, _, _⟩ := affine_normalization_slope i u b odd
  exact ⟨endpoint, form.symm ▸ tail⟩

theorem affine_normalization_counted_trace {branch endpoint : AffineBranch} {i s d : Nat}
    (normal : AffineNormalizes branch endpoint) (initial : branch.1 = 2 ^ i * 3 ^ d)
    (final : endpoint.1 = 3 ^ (s + d)) :
    AffineShiftSteps (branch.2 + 1) (endpoint.2 + 1) s (i - s) := by
  have odd (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have source : branch = (2 ^ i * 3 ^ d, branch.2) := Prod.ext initial rfl
  obtain ⟨other, count, norm, _, slope, _, _, trace⟩ := affine_normalization_slope i (3 ^ d) branch.2 (odd d)
  have same := affine_normal_form_unique normal (source.symm ▸ norm)
  have eq : (3 : Nat) ^ count * 3 ^ d = 3 ^ s * 3 ^ d := by
    rw [← slope, ← same, final, pow_add]
  have pow_eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) eq
  have count_eq : count = s := by
    have right := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (Nat.le_of_eq pow_eq)
    have left := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (Nat.le_of_eq pow_eq.symm)
    omega
  simpa only [← same, count_eq] using trace

private theorem forward_has_reverse {start next : AffineBranch} (step : affineForward start = some next) :
    ∃ forward reverse, checkedMove start forward = some next ∧ checkedMove next reverse = some start := by
  rcases start with ⟨a, b⟩
  by_cases even : b % 2 = 0
  · have first : checkedMove (a, b) .half = some next := by
      simpa only [affineForward, if_pos even] using step
    refine ⟨.half, .double, first, ?_⟩
    have ae : a % 2 = 0 := by
      by_contra no
      simp [checkedMove, no] at first
    simp only [checkedMove, if_pos (And.intro ae even), Option.some.injEq] at first
    subst next
    simp only [checkedMove, show 2 * (a / 2) = a by omega, show 2 * (b / 2) = b by omega]
  · have first : checkedMove (a, b) .odd = some next := by
      simpa only [affineForward, if_neg even] using step
    refine ⟨.odd, .inverseOdd, first, ?_⟩
    have guard : a % 2 = 0 ∧ b % 2 = 1 := by
      by_contra no
      simp [checkedMove, no] at first
    simp only [checkedMove, if_pos guard, Option.some.injEq] at first
    subst next
    have charge : (3 * a / 2) % 3 = 0 ∧ ((3 * b + 1) / 2) % 3 = 2 := by omega
    simp only [checkedMove, if_pos charge, Option.some.injEq, Prod.mk.injEq]
    omega

private theorem ordinary_paths_to_and_from_normal_form {start endpt : AffineBranch}
    (reduction : AffineNormalizes start endpt) :
    (∃ forward, checkedPath start forward = some endpt) ∧ (∃ reverse, checkedPath endpt reverse = some start) := by
  induction reduction with
  | done _ => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | step edge tail ih =>
    obtain ⟨first, undo, first_checked, undo_checked⟩ := forward_has_reverse edge
    obtain ⟨⟨forward, f⟩, ⟨reverse, r⟩⟩ := ih
    refine ⟨⟨first :: forward, ?_⟩, ⟨reverse ++ [undo], ?_⟩⟩
    · simpa [checkedPath, first_checked] using f
    · exact checked_paths_append r (by simp [checkedPath, undo_checked])

/-- For positive slopes, a uniform ordinary affine path exists exactly
when the two branches have the same odd-slope normal form. -/
theorem affine_path_iff_same_normal_form {a b : AffineBranch} (ap : 0 < a.1) :
    (∃ word, checkedPath a word = some b) ↔
      ∃ endpoint, AffineNormalizes a endpoint ∧ AffineNormalizes b endpoint := by
  constructor
  · rintro ⟨word, correct⟩
    obtain ⟨e, normal⟩ := affine_normal_form_exists ap
    exact ⟨e, normal, (affine_normalizes_along_path correct).mp normal⟩
  · rintro ⟨e, left, right⟩
    obtain ⟨word, forward⟩ := (ordinary_paths_to_and_from_normal_form left).1
    obtain ⟨back, reverse⟩ := (ordinary_paths_to_and_from_normal_form right).2
    exact ⟨word ++ back, checked_paths_append forward reverse⟩

/-- Shifted all-odd prefixes preserve the endpoint of full normalization. -/
theorem affine_normalizes_after_all_odd_prefix {e : AffineBranch} (i u b : Nat) (positive : 0 < b) :
    AffineNormalizes (2 ^ i * u, 2 ^ i * b - 1) e ↔ AffineNormalizes (3 ^ i * u, 3 ^ i * b - 1) e := by
  induction i generalizing u b with
  | zero => simp only [pow_zero, Nat.one_mul]
  | succ i ih =>
    rw [pow_succ' (2 : Nat) i, Nat.mul_assoc, Nat.mul_assoc]
    have product_pos : 0 < 2 ^ i * b := Nat.mul_pos (Nat.two_pow_pos i) positive
    have odd_base : (2 * (2 ^ i * b) - 1) % 2 = 1 := by omega
    have slope : 3 * (2 ^ i * u) = 2 ^ i * (3 * u) := by ac_rfl
    have base_eq : (3 * (2 * (2 ^ i * b) - 1) + 1) / 2 = 2 ^ i * (3 * b) - 1 := by
      rw [show 2 ^ i * (3 * b) = 3 * (2 ^ i * b) by ac_rfl]
      omega
    have first : affineForward (2 * (2 ^ i * u), 2 * (2 ^ i * b) - 1) =
        some (2 ^ i * (3 * u), 2 ^ i * (3 * b) - 1) := by
      simpa only [slope, base_eq] using affineForward_odd (a := 2 ^ i * u) odd_base
    rw [normalizes_along_forward first]
    simpa only [pow_succ, Nat.mul_assoc] using ih (3 * u) (3 * b) (by omega)

private theorem three_power_odd (n : Nat) : (3 : Nat) ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem normalizes_all_odd_pair (i u b : Nat) (odd : u % 2 = 1) (positive : 0 < b) :
    AffineNormalizes (2 ^ i * u, 2 ^ i * b - 1) (3 ^ i * u, 3 ^ i * b - 1) := by
  apply (affine_normalizes_after_all_odd_prefix i u b positive).mpr
  apply AffineNormalizes.done
  change (3 ^ i * u) % 2 = 1
  rw [Nat.mul_mod, three_power_odd, odd]

private theorem three_steps_of_minus_three {m n : Nat} (positive : 0 < n) {e : AffineBranch} :
    AffineNormalizes (24 * m, 24 * n - 3) e ↔ AffineNormalizes (9 * m, 9 * n - 1) e := by
  have first : affineForward (24 * m, 24 * n - 3) = some (36 * m, 36 * n - 4) := by
    simpa only [show 2 * (12 * m) = 24 * m by omega, show 3 * (12 * m) = 36 * m by omega,
      show (3 * (24 * n - 3) + 1) / 2 = 36 * n - 4 by omega] using
      affineForward_odd (a := 12 * m) (by omega : (24 * n - 3) % 2 = 1)
  have second : affineForward (36 * m, 36 * n - 4) = some (18 * m, 18 * n - 2) := by
    simpa only [show 2 * (18 * m) = 36 * m by omega,
      show (36 * n - 4) / 2 = 18 * n - 2 by omega] using
      affineForward_half (a := 18 * m) (by omega : (36 * n - 4) % 2 = 0)
  have third : affineForward (18 * m, 18 * n - 2) = some (9 * m, 9 * n - 1) := by
    simpa only [show 2 * (9 * m) = 18 * m by omega,
      show (18 * n - 2) / 2 = 9 * n - 1 by omega] using
      affineForward_half (a := 9 * m) (by omega : (18 * n - 2) % 2 = 0)
  exact (normalizes_along_forward first).trans ((normalizes_along_forward second).trans (normalizes_along_forward third))

theorem affine_normalizes_after_odd_triple_prefix {e : AffineBranch} (k u b : Nat) (positive : 0 < b) :
    AffineNormalizes (3 * (2 ^ (k + 3) * u), 3 * (2 ^ (k + 3) * b - 1)) e ↔
      AffineNormalizes (3 ^ k * (9 * u), 3 ^ k * (9 * b) - 1) e := by
  have factor : (2 : Nat) ^ (k + 3) = 8 * 2 ^ k := by
    rw [pow_add]
    exact Nat.mul_comm _ _
  have slope : 3 * (2 ^ (k + 3) * u) = 24 * (2 ^ k * u) := by
    rw [factor, Nat.mul_assoc, ← Nat.mul_assoc 3 8]
  have base_eq : 3 * (2 ^ (k + 3) * b - 1) = 24 * (2 ^ k * b) - 3 := by
    rw [factor, Nat.mul_assoc]
    have base_pos := Nat.mul_pos (Nat.two_pow_pos k) positive
    omega
  rw [slope, base_eq, three_steps_of_minus_three (Nat.mul_pos (Nat.two_pow_pos k) positive),
    show 9 * (2 ^ k * u) = 2 ^ k * (9 * u) by ac_rfl,
    show 9 * (2 ^ k * b) = 2 ^ k * (9 * b) by ac_rfl]
  exact affine_normalizes_after_all_odd_prefix k (9 * u) (9 * b) (by omega)

theorem triple_all_odd_normal_form (k u b : Nat) (odd : u % 2 = 1) (positive : 0 < b) :
    AffineNormalizes (3 * (2 ^ (k + 3) * u), 3 * (2 ^ (k + 3) * b - 1))
      (3 ^ k * (9 * u), 3 ^ k * (9 * b) - 1) := by
  apply (affine_normalizes_after_odd_triple_prefix k u b positive).mpr
  apply AffineNormalizes.done
  change (3 ^ k * (9 * u)) % 2 = 1
  rw [Nat.mul_mod, three_power_odd, show (9 * u) % 2 = 1 by omega]

theorem triple_minus_one_normal_form (k : Nat) :
    AffineNormalizes (3 * 2 ^ (k + 3), 3 * (2 ^ (k + 3) - 1))
      (3 ^ k * 9, 3 ^ k * 9 - 1) := by
  simpa only [Nat.mul_one] using triple_all_odd_normal_form k 1 1 (by decide) (by decide)

end CollatzResearch

#print axioms CollatzResearch.affine_normal_form_unique
#print axioms CollatzResearch.affine_normalizes_along_path
#print axioms CollatzResearch.affine_normalization_slope
#print axioms CollatzResearch.affine_path_iff_same_normal_form
#print axioms CollatzResearch.triple_minus_one_normal_form
