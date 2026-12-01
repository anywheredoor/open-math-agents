import GrowingResidueTransport
import UnitTripling
import SharperTripling
import Mathlib.Tactic.FinCases

namespace CollatzResearch

private structure DescentRoute where
  period : Nat
  residue : Nat
  word : String
  fromUpper : Bool

private def descentStart (route : DescentRoute) : AffineBranch :=
  if route.fromUpper then (2 * route.period, 2 * route.residue + 1)
  else (route.period, route.residue)

private def checkedDescentRoute (route : DescentRoute) : Bool :=
  match checkedComparisonWord (descentStart route) route.word with
  | some (image, []) =>
    decide (0 < route.period ∧ 0 < image.2 ∧ image.2 < route.residue ∧ image.1 ≤ route.period ∧
      (route.fromUpper = true → route.period % 2 = 0 ∧ route.residue % 2 = 1 ∧ 1 < route.residue))
  | _ => false

private theorem checked_descent_route_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {route : DescentRoute} (accepted : checkedDescentRoute route = true)
    {n : Nat} (residue : n % route.period = route.residue) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n := by
  unfold checkedDescentRoute at accepted
  split at accepted
  next image trace =>
    obtain ⟨_, offset_pos, smaller_offset, smaller_slope, upper_guard⟩ :=
      of_decide_eq_true accepted
    obtain ⟨target, where_to, ordinary, path⟩ := checked_comparison_word_ordinary_prefix trace
    have finish : target = image := by simpa using where_to
    subst target
    let t := n / route.period
    have source : affineValue (route.period, route.residue) t = n := by
      change route.period * (n / route.period) + route.residue = n
      rw [← residue, Nat.add_comm, Nat.mod_add_div]
    have same := checkedPath_sound label halve odd path t
    have lower : 0 < affineValue image t := by unfold affineValue; omega
    have upper : affineValue image t < n := by
      rw [← source]
      unfold affineValue
      have slopes := Nat.mul_le_mul_right t smaller_slope
      exact Nat.add_lt_add_of_le_of_lt slopes smaller_offset
    cases from_upper : route.fromUpper with
    | false =>
      rw [descentStart, from_upper, if_neg (by decide), source] at same
      exact ⟨affineValue image t, lower, upper, same.symm⟩
    | true =>
      obtain ⟨even_period, odd_residue, residue_gt_one⟩ := upper_guard from_upper
      have form : route.period * t + route.residue = n := source
      have n_odd : n % 2 = 1 := by
        rw [← form, Nat.add_mod, Nat.mul_mod, even_period, zero_mul, Nat.zero_mod, zero_add, odd_residue]
      have n_gt_one : 1 < n := by omega
      rcases odd_run_label_split label halve odd n_odd with down | up
      · exact ⟨(n - 1) / 2, by omega, by omega, down.symm⟩
      · rw [descentStart, from_upper, if_pos rfl] at same
        have start : affineValue (2 * route.period, 2 * route.residue + 1) t = 2 * n + 1 := by
          rw [← form]
          unfold affineValue
          ring
        rw [start] at same
        exact ⟨affineValue image t, lower, upper, same.symm.trans up.symm⟩
  next => contradiction

private def binaryDescentRoutes : List DescentRoute := [
  ⟨64, 9, "OH", false⟩, ⟨64, 15, "OOOOHHIDIII", false⟩, ⟨64, 19, "OOHH", false⟩,
  ⟨64, 33, "OHOH", false⟩, ⟨64, 41, "OH", false⟩, ⟨64, 43, "OOHOH", false⟩,
  ⟨64, 55, "OOOHH", false⟩, ⟨64, 57, "OH", false⟩, ⟨64, 61, "OHH", false⟩]

private def directInverseRoutes : List DescentRoute :=
  [⟨3, 2, "I", false⟩, ⟨9, 4, "DII", false⟩]

private def firstStepDescentRoutes : List DescentRoute :=
  [⟨1458, 273, "ODDIDIIIIII", false⟩, ⟨1458, 1321, "ODDIIDIIIII", false⟩]

private def upperDescentRoutes : List DescentRoute := [
  ⟨162, 141, "DIIII", true⟩, ⟨1458, 1059, "DIIIDIII", true⟩,
  ⟨1458, 159, "DIIDIIII", true⟩, ⟨1458, 45, "DIDIIIII", true⟩]

private def expandingDescentRoutes : List DescentRoute :=
  binaryDescentRoutes ++ directInverseRoutes ++ firstStepDescentRoutes ++ upperDescentRoutes

private theorem binary_descent_routes_checked :
    binaryDescentRoutes.all checkedDescentRoute = true := by decide

private theorem direct_inverse_routes_checked :
    directInverseRoutes.all checkedDescentRoute = true := by decide

private theorem first_step_descent_routes_checked :
    firstStepDescentRoutes.all checkedDescentRoute = true := by decide

private theorem upper_descent_routes_checked :
    upperDescentRoutes.all checkedDescentRoute = true := by decide

private theorem expanding_descent_routes_checked :
    expandingDescentRoutes.all checkedDescentRoute = true := by
  simp only [expandingDescentRoutes, List.all_append, binary_descent_routes_checked,
    direct_inverse_routes_checked, first_step_descent_routes_checked, upper_descent_routes_checked, Bool.and_self]

def expandingBranchDescentCovered (n : Nat) : Bool :=
  expandingDescentRoutes.any (fun route => n % route.period == route.residue)

theorem expanding_branch_descent_covered_sound (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n : Nat}
    (covered : expandingBranchDescentCovered n = true) :
    ∃ m, 0 < m ∧ m < n ∧ label m = label n := by
  obtain ⟨route, member, residue⟩ := List.any_eq_true.mp covered
  exact checked_descent_route_sound label halve odd
    (List.all_eq_true.mp expanding_descent_routes_checked route member) (beq_iff_eq.mp residue)

def sixStepHardResidues : List Nat := [7, 27, 31, 39, 47, 59, 63]

private theorem binary_expanding_classification (r : Fin 64) :
    r.val % 2 = 1 → 4 ≤ oddSteps 6 r.val →
      r.val ∈ sixStepHardResidues ∨
        binaryDescentRoutes.any (fun route => (route.period == 64) && (route.residue == r.val)) = true := by
  fin_cases r <;> decide

theorem expanding_binary_residue_or_covered {n : Nat}
    (odd : n % 2 = 1) (expands : 4 ≤ oddSteps 6 n) :
    n % 64 ∈ sixStepHardResidues ∨ expandingBranchDescentCovered n = true := by
  have translated := (shortcut_translate_odd_count 6 (n % 64) (n / 64)).1
  change oddSteps 6 (n % 64 + 64 * (n / 64)) = oddSteps 6 (n % 64) at translated
  rw [Nat.mod_add_div] at translated
  have rem_odd : (n % 64) % 2 = 1 := by omega
  rcases binary_expanding_classification ⟨n % 64, Nat.mod_lt _ (by decide)⟩
    rem_odd (translated ▸ expands) with hard | found
  · exact Or.inl hard
  · obtain ⟨route, member, matching⟩ := List.any_eq_true.mp found
    obtain ⟨period, residue⟩ := Bool.and_eq_true_iff.mp matching
    have full : route ∈ expandingDescentRoutes := by
      simp only [expandingDescentRoutes, List.mem_append]
      exact Or.inl (Or.inl (Or.inl member))
    have period_eq := beq_iff_eq.mp period
    have residue_eq := beq_iff_eq.mp residue
    apply Or.inr
    refine List.any_eq_true.mpr ⟨route, full, beq_iff_eq.mpr ?_⟩
    rw [period_eq]
    exact residue_eq.symm

/-- Low six-step odd counts give a forward descent for the entire range
in which a least counterexample could lie. -/
theorem six_step_small_odd_count_descends {n : Nat} (large : 500 ≤ n)
    (light : oddSteps 6 n < 4) :
    0 < (shortcut^[6]) n ∧ (shortcut^[6]) n < n := by
  have step_positive (m : Nat) (positive : 0 < m) : 0 < shortcut m := by
    unfold shortcut
    split <;> omega
  have iterate_positive (k : Nat) : 0 < (shortcut^[k]) n := by
    induction k with
    | zero => simpa using (show 0 < n by omega)
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_positive _ ih
  refine ⟨iterate_positive 6, ?_⟩
  have a : 3 ^ oddSteps 6 n ≤ 27 := by
    have bound := Nat.pow_le_pow_right (show 0 < (3 : Nat) by decide)
      (show oddSteps 6 n ≤ 3 by omega)
    simpa using bound
  have b : 2 ^ (6 - oddSteps 6 n) ≤ 64 := by
    have bound := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide)
      (show 6 - oddSteps 6 n ≤ 6 by omega)
    simpa using bound
  have product := Nat.mul_le_mul a (Nat.add_le_add_left b n)
  have envelope := shortcut_shifted_envelope 6 n
  change 64 * ((shortcut^[6]) n + 1) ≤ 3 ^ oddSteps 6 n * (n + 2 ^ (6 - oddSteps 6 n)) at envelope
  omega

private theorem inverse_path_from_zero {a : Nat} {finish : AffineBranch} {word : List OrbitMove}
    (inverse_only : ∀ move ∈ word, move = .double ∨ move = .inverseOdd)
    (checked : checkedPath (a, 0) word = some finish) : a ≤ finish.1 ∧ finish.2 = 0 := by
  induction word generalizing a with
  | nil =>
    have eq : finish = (a, 0) := (Option.some.inj checked).symm
    simp [eq]
  | cons move tail ih =>
    have remaining := fun m hm => inverse_only m (List.mem_cons_of_mem _ hm)
    rcases inverse_only move (by simp) with rfl | rfl
    · have next : checkedPath (2 * a, 0) tail = some finish := by simpa [checkedPath, checkedMove] using checked
      obtain ⟨bound, zero⟩ := ih remaining next
      exact ⟨by omega, zero⟩
    · simp [checkedPath, checkedMove] at checked

private theorem inverse_path_positive_offset {num den a b : Nat} {finish : AffineBranch} {word : List OrbitMove}
    (inverse_only : ∀ move ∈ word, move = .double ∨ move = .inverseOdd)
    (pos : 0 < b) (ratio : num * b ≤ den * a)
    (checked : checkedPath (a, b) word = some finish) :
    0 < finish.2 ∧ num * finish.2 ≤ den * finish.1 := by
  induction word generalizing a b with
  | nil =>
    have eq : finish = (a, b) := (Option.some.inj checked).symm
    simpa [eq] using And.intro pos ratio
  | cons move tail ih =>
    have remaining := fun m hm => inverse_only m (List.mem_cons_of_mem _ hm)
    rcases inverse_only move (by simp) with rfl | rfl
    · have next : checkedPath (2 * a, 2 * b) tail = some finish := by simpa [checkedPath, checkedMove] using checked
      have scaled : num * (2 * b) ≤ den * (2 * a) := by
        rw [show num * (2 * b) = 2 * (num * b) by ac_rfl,
          show den * (2 * a) = 2 * (den * a) by ac_rfl]
        exact Nat.mul_le_mul_left _ ratio
      exact ih remaining (by omega) scaled next
    · by_cases guard : a % 3 = 0 ∧ b % 3 = 2
      · let b' := (2 * b - 1) / 3
        let a' := 2 * a / 3
        have next : checkedPath (a', b') tail = some finish := by
          simpa [checkedPath, checkedMove, guard, a', b'] using checked
        have a'scale : 3 * a' = 2 * a := by dsimp [a']; omega
        have b'scale : 3 * b' ≤ 2 * b := by dsimp [b']; omega
        have scaled : 3 * (num * b') ≤ 3 * (den * a') := by
          calc
            _ = num * (3 * b') := by ac_rfl
            _ ≤ num * (2 * b) := Nat.mul_le_mul_left _ b'scale
            _ = 2 * (num * b) := by ac_rfl
            _ ≤ 2 * (den * a) := Nat.mul_le_mul_left _ ratio
            _ = den * (2 * a) := by ac_rfl
            _ = den * (3 * a') := by rw [a'scale]
            _ = _ := by ac_rfl
        have positive : 0 < b' := by dsimp [b']; omega
        exact ih remaining positive (by omega) next
      · simp [checkedPath, checkedMove, guard] at checked

/-- On a progression through zero, pure inverse moves from the start
or from twice the start plus one cannot lower its affine slope. -/
theorem inverse_paths_at_zero_progression {period : Nat}
    {start_image upper_image : AffineBranch} {start_word upper_word : List OrbitMove}
    (start_inverse : ∀ move ∈ start_word, move = .double ∨ move = .inverseOdd)
    (upper_inverse : ∀ move ∈ upper_word, move = .double ∨ move = .inverseOdd)
    (start_checked : checkedPath (period, 0) start_word = some start_image)
    (upper_checked : checkedPath (2 * period, 1) upper_word = some upper_image) :
    period ≤ start_image.1 ∧ start_image.2 = 0 ∧ 2 * period ≤ upper_image.1 := by
  obtain ⟨slope, zero⟩ := inverse_path_from_zero start_inverse start_checked
  obtain ⟨pos, bound⟩ := inverse_path_positive_offset (num := 2 * period) (den := 1) upper_inverse
    (show 0 < (1 : Nat) by decide) (by simp) upper_checked
  have scale := Nat.mul_le_mul_left (2 * period) (show 1 ≤ upper_image.2 by omega)
  exact ⟨slope, zero, by simpa using scale.trans bound⟩

private theorem inverse_path_cycle_start {a b : Nat} {finish : AffineBranch} {word : List OrbitMove}
    (inverse_only : ∀ move ∈ word, move = .double ∨ move = .inverseOdd)
    (checked : checkedPath (a, b) word = some finish)
    (cycle : finish.2 = 1 ∨ finish.2 = 2) : b = 1 ∨ b = 2 := by
  induction word generalizing a b with
  | nil =>
    have eq : finish = (a, b) := (Option.some.inj checked).symm
    simpa [eq] using cycle
  | cons move tail ih =>
    have remaining := fun m hm => inverse_only m (List.mem_cons_of_mem _ hm)
    rcases inverse_only move (by simp) with rfl | rfl
    · have next : checkedPath (2 * a, 2 * b) tail = some finish := by simpa [checkedPath, checkedMove] using checked
      have state := ih remaining next
      omega
    · by_cases guard : a % 3 = 0 ∧ b % 3 = 2
      · have next : checkedPath (2 * a / 3, (2 * b - 1) / 3) tail = some finish := by
          simpa [checkedPath, checkedMove, guard] using checked
        have state := ih remaining next
        omega
      · simp [checkedPath, checkedMove, guard] at checked

/-- Once an affine inverse word reaches an integer reference, these
intercept bounds exclude a smaller slope after any number of further inverses. -/
theorem inverse_tail_slope_lower_bound {period a b : Nat} {finish : AffineBranch}
    {word : List OrbitMove} (a_pos : 0 < a)
    (offset : b ≤ a ∨ (2 < b ∧ b < 2 * a))
    (inverse_only : ∀ move ∈ word, move = .double ∨ move = .inverseOdd)
    (checked : checkedPath (a * period, b) word = some finish) : period ≤ finish.1 := by
  by_cases zero : b = 0
  · subst b
    obtain ⟨bound, _⟩ := inverse_path_from_zero inverse_only checked
    exact (by simpa using Nat.mul_le_mul_right period (show 1 ≤ a by omega) :
      period ≤ a * period).trans bound
  have b_pos : 0 < b := Nat.pos_of_ne_zero zero
  rcases offset with small | ⟨above_cycle, cut⟩
  · obtain ⟨pos, bound⟩ := inverse_path_positive_offset (num := period) (den := 1)
      inverse_only b_pos (by simpa [Nat.mul_comm period] using Nat.mul_le_mul_right period small) checked
    have from_one := Nat.mul_le_mul_left period (show 1 ≤ finish.2 by omega)
    simpa using from_one.trans bound
  · by_contra! shrinks
    obtain ⟨pos, bound⟩ := inverse_path_positive_offset (num := a * period) (den := b)
      inverse_only b_pos (Nat.mul_comm (a * period) b).le checked
    have first := Nat.mul_lt_mul_of_pos_left shrinks b_pos
    have second := Nat.mul_lt_mul_of_pos_right cut (show 0 < period by omega)
    have less : (a * period) * finish.2 < (a * period) * 2 := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound.trans_lt (first.trans second)
    have at_one : finish.2 = 1 := by
      have upper := Nat.lt_of_mul_lt_mul_left less
      omega
    have cycle := inverse_path_cycle_start inverse_only checked (Or.inl at_one)
    omega

#print axioms expanding_branch_descent_covered_sound
#print axioms inverse_paths_at_zero_progression
#print axioms inverse_tail_slope_lower_bound

end CollatzResearch
