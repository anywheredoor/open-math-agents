import Mathlib.Data.Nat.Init
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

private theorem halve_label_eq (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) {x y : Nat} (eq : x = 2 * y) :
    label x = label y :=
  eq ▸ halve y

private theorem shortcut_odd_label_eq (label : Nat → Bool)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {x y : Nat} (odd : x % 2 = 1) (eq : 2 * y = 3 * x + 1) :
    label x = label y := by
  calc
    _ = label (2 * (x / 2) + 1) := congrArg label (by omega)
    _ = label (3 * (x / 2) + 2) := shortcutOdd _
    _ = _ := congrArg label (by omega)

private theorem ordinary_odd_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (odd : n % 2 = 1) : label (3 * n + 1) = label n := by
  calc
    _ = label (2 * (3 * (n / 2) + 2)) := congrArg label (by omega)
    _ = label (3 * (n / 2) + 2) := halve _
    _ = label (2 * (n / 2) + 1) := (shortcutOdd _).symm
    _ = _ := congrArg label (by omega)

/-- The smaller-source routes of the directed tripling reduction, expressed
as an exact alternative for any binary label invariant along Collatz edges. -/
theorem smaller_false_or_failed_tripling (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (hn : 1 < n) (bad : label n = false) :
    (∃ m, 0 < m ∧ 9 * m ≤ 8 * n + 1 ∧ label m = false) ∨
      (∃ q, 0 < q ∧ q % 2 = 1 ∧ 9 * q ≤ 8 * n + 1 ∧
        label q = true ∧ label (3 * q) = false) := by
  have equalSmall {m : Nat} (positive : 0 < m) (size : 9 * m ≤ 8 * n + 1)
      (same : label m = label n) :
      (∃ a, 0 < a ∧ 9 * a ≤ 8 * n + 1 ∧ label a = false) ∨
        (∃ q, 0 < q ∧ q % 2 = 1 ∧ 9 * q ≤ 8 * n + 1 ∧
          label q = true ∧ label (3 * q) = false) :=
    Or.inl ⟨m, positive, size, same.trans bad⟩
  have chargedSmall {q : Nat} (positive : 0 < q) (odd : q % 2 = 1)
      (size : 9 * q ≤ 8 * n + 1) (same : label (3 * q) = label n) :
      (∃ a, 0 < a ∧ 9 * a ≤ 8 * n + 1 ∧ label a = false) ∨
        (∃ a, 0 < a ∧ a % 2 = 1 ∧ 9 * a ≤ 8 * n + 1 ∧
          label a = true ∧ label (3 * a) = false) := by
    cases color : label q with
    | false => exact Or.inl ⟨q, positive, size, color⟩
    | true => exact Or.inr ⟨q, positive, odd, size, color, same.trans bad⟩
  let half := @halve_label_eq label halve
  let oddStep := @shortcut_odd_label_eq label shortcutOdd
  by_cases even : n % 2 = 0
  · exact equalSmall (m := n / 2) (by omega) (by omega) (half (by omega)).symm
  by_cases three : n % 3 = 0
  · exact chargedSmall (q := n / 3) (by omega) (by omega) (by omega)
      (congrArg label (by omega))
  by_cases two : n % 3 = 2
  · exact equalSmall (m := 2 * (n / 3) + 1) (by omega) (by omega)
      (oddStep (by omega) (by omega))
  let t := n / 18
  by_cases thirteen : n % 18 = 13
  · have form : n = 18 * t + 13 := by dsimp [t]; omega
    apply equalSmall (m := 16 * t + 11) (by omega) (by omega)
    calc
      _ = label (24 * t + 17) := oddStep (by omega) (by omega)
      _ = label (36 * t + 26) := oddStep (by omega) (by omega)
      _ = _ := half (by omega)
  by_cases seven : n % 18 = 7
  · have form : n = 18 * t + 7 := by dsimp [t]; omega
    apply chargedSmall (q := 8 * t + 3) (by omega) (by omega) (by omega)
    calc
      _ = label (36 * t + 14) := oddStep (by omega) (by omega)
      _ = _ := half (by omega)
  have form : n = 18 * t + 1 := by dsimp [t]; omega
  apply chargedSmall (q := 16 * t + 1) (by omega) (by omega) (by omega)
  calc
    _ = label (72 * t + 5) := oddStep (by omega) (by omega)
    _ = label (108 * t + 8) := oddStep (by omega) (by omega)
    _ = label (54 * t + 4) := half (by omega)
    _ = label (27 * t + 2) := half (by omega)
    _ = _ := (oddStep (by omega) (by omega)).symm

/-- It suffices to exclude false-to-true adjacent transitions beginning
at an odd multiple of three, through the explicit cutoff for the target. -/
theorem all_true_through_of_no_rising_boundary (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) (N : Nat)
    (noRise : ∀ q, q % 2 = 1 → 9 * q ≤ 8 * N + 1 →
      ¬ (label (3 * q) = false ∧ label (3 * q + 1) = true)) :
    ∀ n, 0 < n → n ≤ N → label n = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro positive cap
    by_cases one : n = 1
    · simpa only [one] using base
    cases color : label n with
    | true => rfl
    | false =>
      rcases smaller_false_or_failed_tripling label halve shortcutOdd (by omega) color with
        ⟨m, pm, bound, bad⟩ | ⟨q, _, odd, bound, good, badTriple⟩
      · have good := ih m (by omega) pm (by omega)
        rw [good] at bad
        contradiction
      · have goodNext := (ordinary_odd_label label halve shortcutOdd odd).trans good
        exact (noRise q odd (by omega) ⟨badTriple, goodNext⟩).elim

/-- A least false label forces a rising boundary in one short, explicit
range. The boundary must start at an odd multiple of three. -/
theorem least_false_localizes_rising_boundary (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n : Nat} (hn : 1 < n) (bad : label n = false)
    (least : ∀ m, 0 < m → m < n → label m = true) :
    ∃ k, n ≤ k ∧ 3 * k ≤ 8 * n + 1 ∧ k % 6 = 3 ∧
      label k = false ∧ label (k + 1) = true := by
  rcases smaller_false_or_failed_tripling label halve shortcutOdd hn bad with
    ⟨m, pm, bound, badSmall⟩ | ⟨q, pq, odd, bound, good, badTriple⟩
  · rw [least m pm (by omega)] at badSmall
    contradiction
  · by_cases lower : n ≤ 3 * q
    · exact ⟨3 * q, lower, by omega, by omega, badTriple,
        (ordinary_odd_label label halve shortcutOdd odd).trans good⟩
    · rw [least (3 * q) (by omega) (by omega)] at badTriple
      contradiction

theorem all_true_iff_no_rising_boundary (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (base : label 1 = true) :
    (∀ n, 0 < n → label n = true) ↔
      ∀ k, k % 6 = 3 → ¬ (label k = false ∧ label (k + 1) = true) := by
  constructor
  · intro all k residue ⟨at_k, _⟩
    rw [all k (by omega)] at at_k
    contradiction
  · intro noRise n positive
    apply all_true_through_of_no_rising_boundary label halve shortcutOdd base n _ n positive (Nat.le_refl n)
    intro q odd _
    exact noRise (3 * q) (by omega)

private theorem one_two_recycle (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {endpt : Nat} (small : endpt = 1 ∨ endpt = 2) (s z : Nat) :
    label (endpt + 4 ^ s * z) = label (endpt + 3 ^ s * z) := by
  let half := @halve_label_eq label halve
  let oddStep := @shortcut_odd_label_eq label shortcutOdd
  have recycle (w : Nat) : label (endpt + 4 * w) = label (endpt + 3 * w) := by
    rcases small with rfl | rfl
    · calc
        _ = label (2 + 6 * w) := oddStep (by omega) (by omega)
        _ = _ := half (by omega)
    · calc
        _ = label (1 + 2 * w) := half (by omega)
        _ = _ := oddStep (by omega) (by omega)
  induction s generalizing z with
  | zero => rfl
  | succ s ih =>
    calc
      _ = label (endpt + 4 * (4 ^ s * z)) := congrArg label (by rw [Nat.pow_succ]; ac_rfl)
      _ = label (endpt + 3 * (4 ^ s * z)) := recycle _
      _ = label (endpt + 4 ^ s * (3 * z)) := congrArg label (by ac_rfl)
      _ = label (endpt + 3 ^ s * (3 * z)) := ih _
      _ = _ := congrArg label (by rw [Nat.pow_succ, Nat.mul_assoc])

/-- On nested near-one cofactor classes, every failed directed tripling
is exactly the rising boundary of an explicitly smaller affine pair. -/
theorem near_one_tripling_crossing (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (s z : Nat) :
    let q := 1 + 128 * 4 ^ s * z
    let k := 1 + 81 * 3 ^ s * z
    (label q = true ∧ label (3 * q) = false) ↔
      (label k = false ∧ label (k + 1) = true) := by
  let half := @halve_label_eq label halve
  let oddStep := @shortcut_odd_label_eq label shortcutOdd
  have left (w : Nat) : label (1 + 128 * w) = label (2 + 81 * w) := by
    calc
      _ = label (2 + 192 * w) := oddStep (by omega) (by omega)
      _ = label (1 + 96 * w) := half (by omega)
      _ = label (2 + 144 * w) := oddStep (by omega) (by omega)
      _ = label (1 + 72 * w) := half (by omega)
      _ = label (2 + 108 * w) := oddStep (by omega) (by omega)
      _ = label (1 + 54 * w) := half (by omega)
      _ = _ := oddStep (by omega) (by omega)
  have right (w : Nat) : label (3 + 384 * w) = label (1 + 81 * w) := by
    calc
      _ = label (5 + 576 * w) := oddStep (by omega) (by omega)
      _ = label (8 + 864 * w) := oddStep (by omega) (by omega)
      _ = label (4 + 432 * w) := half (by omega)
      _ = label (2 + 216 * w) := half (by omega)
      _ = label (1 + 108 * w) := half (by omega)
      _ = label (2 + 162 * w) := oddStep (by omega) (by omega)
      _ = _ := half (by omega)
  let q := 1 + 128 * 4 ^ s * z
  let t := 81 * 3 ^ s * z
  change (label q = true ∧ label (3 * q) = false) ↔
    (label (1 + t) = false ∧ label (1 + t + 1) = true)
  have at_q : label q = label (1 + t + 1) := by
    calc
      _ = label (2 + 81 * (4 ^ s * z)) := by
        simpa only [q, Nat.mul_assoc] using left (4 ^ s * z)
      _ = label (2 + 4 ^ s * (81 * z)) := congrArg label (by ac_rfl)
      _ = label (2 + 3 ^ s * (81 * z)) :=
        one_two_recycle label halve shortcutOdd (Or.inr rfl) s _
      _ = _ := congrArg label (by
        rw [show 1 + t + 1 = 2 + t by omega]
        dsimp [t]
        ac_rfl)
  have at_triple : label (3 * q) = label (1 + t) := by
    calc
      _ = label (3 + 384 * (4 ^ s * z)) := by
        congr 1
        dsimp [q]
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 384]
      _ = label (1 + 81 * (4 ^ s * z)) := right _
      _ = label (1 + 4 ^ s * (81 * z)) := congrArg label (by ac_rfl)
      _ = label (1 + 3 ^ s * (81 * z)) :=
        one_two_recycle label halve shortcutOdd (Or.inl rfl) s _
      _ = _ := congrArg label (by dsimp [t]; ac_rfl)
  rw [at_q, at_triple, and_comm]

def FailedTripling (label : Nat → Bool) (q : Nat) : Prop :=
  label q = true ∧ label (3 * q) = false

/-- Ordinary orbit paths transfer a directed tripling failure to a
strictly smaller odd cofactor on each of these three progressions. -/
theorem failed_tripling_affine_descents (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (t : Nat) :
    (FailedTripling label (24 * t + 23) ↔ FailedTripling label (16 * t + 15)) ∧
    (FailedTripling label (64 * t + 25) ↔ FailedTripling label (18 * t + 7)) ∧
    (FailedTripling label (128 * t + 93) ↔ FailedTripling label (18 * t + 13)) := by
  let half := @halve_label_eq label halve
  let oddStep := @shortcut_odd_label_eq label shortcutOdd
  have transfer {q p : Nat} (first : label q = label p) (second : label (3 * q) = label (3 * p)) :
      FailedTripling label q ↔ FailedTripling label p := by
    simp only [FailedTripling, first, second]
  refine ⟨transfer ?_ ?_, transfer ?_ ?_, transfer ?_ ?_⟩
  · exact (oddStep (by omega) (by omega)).symm
  · calc
      _ = label (108 * t + 104) := oddStep (by omega) (by omega)
      _ = label (54 * t + 52) := half (by omega)
      _ = label (27 * t + 26) := half (by omega)
      _ = label (18 * t + 17) := (oddStep (by omega) (by omega)).symm
      _ = label (36 * t + 34) := (half (by omega)).symm
      _ = label (72 * t + 68) := (half (by omega)).symm
      _ = _ := (oddStep (by omega) (by omega)).symm
  · calc
      _ = label (96 * t + 38) := oddStep (by omega) (by omega)
      _ = label (48 * t + 19) := half (by omega)
      _ = label (72 * t + 29) := oddStep (by omega) (by omega)
      _ = label (108 * t + 44) := oddStep (by omega) (by omega)
      _ = label (54 * t + 22) := half (by omega)
      _ = label (27 * t + 11) := half (by omega)
      _ = _ := (oddStep (by omega) (by omega)).symm
  · calc
      _ = label (288 * t + 113) := oddStep (by omega) (by omega)
      _ = label (432 * t + 170) := oddStep (by omega) (by omega)
      _ = label (216 * t + 85) := half (by omega)
      _ = label (324 * t + 128) := oddStep (by omega) (by omega)
      _ = label (162 * t + 64) := half (by omega)
      _ = label (81 * t + 32) := half (by omega)
      _ = _ := (oddStep (by omega) (by omega)).symm
  · calc
      _ = label (192 * t + 140) := oddStep (by omega) (by omega)
      _ = label (96 * t + 70) := half (by omega)
      _ = label (48 * t + 35) := half (by omega)
      _ = label (72 * t + 53) := oddStep (by omega) (by omega)
      _ = label (108 * t + 80) := oddStep (by omega) (by omega)
      _ = label (54 * t + 40) := half (by omega)
      _ = label (27 * t + 20) := half (by omega)
      _ = _ := (oddStep (by omega) (by omega)).symm
  · calc
      _ = label (576 * t + 419) := oddStep (by omega) (by omega)
      _ = label (864 * t + 629) := oddStep (by omega) (by omega)
      _ = label (1296 * t + 944) := oddStep (by omega) (by omega)
      _ = label (648 * t + 472) := half (by omega)
      _ = label (324 * t + 236) := half (by omega)
      _ = label (162 * t + 118) := half (by omega)
      _ = label (81 * t + 59) := half (by omega)
      _ = _ := (oddStep (by omega) (by omega)).symm

/-- A cofactor in the deeper near-one class can be reduced without
leaving the sufficient class of cofactors congruent to one modulo 128. -/
theorem failed_tripling_near_one_descends (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (z : Nat) :
    FailedTripling label (1 + 512 * z) ↔ FailedTripling label (1 + 384 * z) := by
  have first := near_one_tripling_crossing label halve shortcutOdd 1 z
  have second := near_one_tripling_crossing label halve shortcutOdd 0 (3 * z)
  simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one, ← Nat.mul_assoc] at first second
  exact first.trans second.symm

/-- For the minus-one progression, each ternary factor of the high
part can be replaced by a binary factor without changing either label. -/
theorem failed_tripling_minus_one_compression (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (s a : Nat) (positive : 0 < a) :
    FailedTripling label (8 * 3 ^ s * a - 1) ↔
      FailedTripling label (8 * 2 ^ s * a - 1) := by
  induction s generalizing a with
  | zero => simp
  | succ s ih =>
    let v := 3 ^ s * a
    have pv : 0 < v := Nat.mul_pos (Nat.pow_pos (by decide)) positive
    have input : 8 * 3 ^ (s + 1) * a - 1 = 24 * (v - 1) + 23 := by
      have factor : 8 * 3 ^ (s + 1) * a = 24 * v := by
        calc
          _ = (8 * 3) * (3 ^ s * a) := by rw [Nat.pow_succ]; ac_rfl
          _ = _ := rfl
      rw [factor]
      omega
    have output : 16 * (v - 1) + 15 = 8 * 3 ^ s * (2 * a) - 1 := by
      have factor : 8 * 3 ^ s * (2 * a) = 16 * v := by
        calc
          _ = (8 * 2) * (3 ^ s * a) := by ac_rfl
          _ = _ := rfl
      rw [factor]
      omega
    have same : 8 * 2 ^ s * (2 * a) = 8 * (2 ^ s * 2) * a := by ac_rfl
    rw [input, (failed_tripling_affine_descents label halve shortcutOdd (v - 1)).1, output,
      ih (2 * a) (by omega), Nat.pow_succ, same]

theorem least_false_witness_avoids_deep_minus_one (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n q : Nat} (least : ∀ m, 0 < m → m < n → label m = true)
    (range : 9 * q ≤ 8 * n + 1) (failure : FailedTripling label q) :
    q % 216 ≠ 215 := by
  intro residue
  let a := q / 216 + 1
  have as_written : q = 8 * 3 ^ 3 * a - 1 := by dsimp [a]; omega
  have smaller_failure : FailedTripling label (8 * 2 ^ 3 * a - 1) :=
    (failed_tripling_minus_one_compression label halve shortcutOdd 3 a (by dsimp [a]; omega)).mp
      (as_written ▸ failure)
  have gone := smaller_failure.2
  rw [least _ (by dsimp [a]; omega) (by omega)] at gone
  contradiction

end CollatzResearch

#print axioms CollatzResearch.smaller_false_or_failed_tripling
#print axioms CollatzResearch.all_true_through_of_no_rising_boundary
#print axioms CollatzResearch.least_false_localizes_rising_boundary
#print axioms CollatzResearch.all_true_iff_no_rising_boundary
#print axioms CollatzResearch.near_one_tripling_crossing
#print axioms CollatzResearch.failed_tripling_affine_descents
#print axioms CollatzResearch.failed_tripling_near_one_descends
#print axioms CollatzResearch.failed_tripling_minus_one_compression
#print axioms CollatzResearch.least_false_witness_avoids_deep_minus_one
