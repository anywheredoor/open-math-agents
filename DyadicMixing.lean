import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

namespace CollatzResearch

/-- The ordinary step on even inputs, and the ordinary odd step followed by a halving. -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem shortcut_translate (n t : ℕ) :
    shortcut (n + 2 * t) = shortcut n + (if n % 2 = 0 then 1 else 3) * t := by
  have rem : (n + 2 * t) % 2 = n % 2 := by omega
  by_cases even : n % 2 = 0 <;> simp only [shortcut, rem, even, if_true, if_false, one_mul] <;> omega

theorem shortcut_prime_to_three {n : ℕ} (h : n % 2 ≠ 0 ∨ n % 3 ≠ 0) :
    shortcut n % 3 ≠ 0 := by
  rcases h with odd | unit
  · simp only [shortcut, if_neg odd]
    omega
  · by_cases even : n % 2 = 0
    · simp only [shortcut, if_pos even]
      omega
    · simp only [shortcut, if_neg even]
      omega

theorem iterate_prime_to_three (k : ℕ) {n : ℕ} (unit : n % 3 ≠ 0) :
    (shortcut^[k]) n % 3 ≠ 0 := by
  induction k with
  | zero => exact unit
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shortcut_prime_to_three (Or.inr ih)

/-- Along a fixed input residue modulo `2^k`, the `k`-step shortcut map has
slope `3^s`. When `s` is positive, the image residue is prime to three. -/
theorem iterate_translate_pow (k n : ℕ) :
    ∃ s : ℕ, (s = 0 ∨ (shortcut^[k]) n % 3 ≠ 0) ∧ ∀ t : ℕ,
      (shortcut^[k]) (n + 2 ^ k * t) = (shortcut^[k]) n + 3 ^ s * t := by
  induction k generalizing n with
  | zero => exact ⟨0, Or.inl rfl, by simp⟩
  | succ k ih =>
    obtain ⟨s, unit_or_zero, translate⟩ := ih (shortcut n)
    have factor (t : ℕ) : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by rw [pow_succ']; ac_rfl
    by_cases even : n % 2 = 0
    · refine ⟨s, ?_, fun t => ?_⟩
      · simpa only [Function.iterate_succ_apply] using unit_or_zero
      · rw [factor, Function.iterate_succ_apply, shortcut_translate, if_pos even, one_mul,
          translate, Function.iterate_succ_apply]
    · refine ⟨s + 1, Or.inr ?_, fun t => ?_⟩
      · rw [Function.iterate_succ_apply]
        exact iterate_prime_to_three k (shortcut_prime_to_three (Or.inl even))
      · rw [factor, Function.iterate_succ_apply, shortcut_translate, if_neg even,
          show 3 * (2 ^ k * t) = 2 ^ k * (3 * t) by ac_rfl, translate,
          Function.iterate_succ_apply, pow_succ, Nat.mul_assoc]

/-- The affine slope is odd, so it is invertible modulo any power of two. -/
theorem iterate_translate (k n : ℕ) :
    ∃ a : ℕ, Odd a ∧ ∀ t : ℕ,
      (shortcut^[k]) (n + 2 ^ k * t) = (shortcut^[k]) n + a * t := by
  obtain ⟨s, _, translate⟩ := iterate_translate_pow k n
  exact ⟨3 ^ s, (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow, translate⟩

def fiberAt (k l r : ℕ) (t : Fin (2 ^ l)) : Fin (2 ^ l) :=
  ⟨(shortcut^[k]) (r + 2 ^ k * t.val) % 2 ^ l, Nat.mod_lt _ (Nat.two_pow_pos l)⟩

/-- Varying the next `l` bits above any fixed `k`-bit prefix produces each
residue of the `k`-th iterate modulo `2^l` exactly once. -/
theorem uniform_fiber (k l r : ℕ) : Function.Bijective (fiberAt k l r) := by
  apply Finite.injective_iff_bijective.mp
  intro t u equal
  obtain ⟨a, odd, translate⟩ := iterate_translate k r
  have eq : (shortcut^[k]) (r + 2 ^ k * t.val) ≡
      (shortcut^[k]) (r + 2 ^ k * u.val) [MOD 2 ^ l] := congrArg Fin.val equal
  rw [translate, translate] at eq
  have eq' := Nat.ModEq.add_left_cancel' _ eq
  have coprime : (2 ^ l).Coprime a := ((Nat.coprime_two_right.mpr odd).pow_right l).symm
  have residues := Nat.ModEq.cancel_left_of_coprime coprime eq'
  apply Fin.ext
  change t.val % 2 ^ l = u.val % 2 ^ l at residues
  simpa only [Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt u.isLt] using residues

/-- The initial low bits and the low bits after `k` steps are jointly uniform
over a complete `k + l` bit input block. -/
theorem joint_residues (k l : ℕ) : Function.Bijective
    (fun p : Fin (2 ^ k) × Fin (2 ^ l) => (p.1, fiberAt k l p.1.val p.2)) := by
  apply Finite.surjective_iff_bijective.mp
  intro ⟨r, y⟩
  obtain ⟨t, solved⟩ := (uniform_fiber k l r.val).2 y
  exact ⟨(r, t), Prod.ext rfl solved⟩

private theorem odd_mul_two_pow_exp {a b i j : ℕ} (ha : Odd a) (hb : Odd b)
    (equal : a * 2 ^ i = b * 2 ^ j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨w, hw⟩ := ha
      rw [pow_zero, Nat.mul_one, pow_succ, ← Nat.mul_assoc, hw] at equal
      omega
  | succ i ih =>
    cases j with
    | zero =>
      obtain ⟨w, hw⟩ := hb
      rw [pow_zero, Nat.mul_one, pow_succ, ← Nat.mul_assoc, hw] at equal
      omega
    | succ j =>
      rw [pow_succ, pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at equal
      exact congrArg Nat.succ (ih (Nat.mul_right_cancel (by decide) equal))

/-- For an odd initial slope and a whole source class, the translated
coefficient after i shortcut steps has precisely H - i powers of two. -/
theorem source_translate {H i : ℕ} (h : i ≤ H) {u : ℕ} (odd : Odd u) (r a : ℕ) :
    ∃ c : ℕ, Odd c ∧ ∀ t : ℕ,
      (shortcut^[i]) (u * (r + 2 ^ H * t) + a) =
        (shortcut^[i]) (u * r + a) + c * 2 ^ (H - i) * t := by
  obtain ⟨s, odd_slope, translate⟩ := iterate_translate i (u * r + a)
  refine ⟨s * u, odd_slope.mul odd, fun t => ?_⟩
  have power : (2 : ℕ) ^ H = 2 ^ i * 2 ^ (H - i) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have source : u * (r + 2 ^ H * t) + a =
      (u * r + a) + 2 ^ i * (u * 2 ^ (H - i) * t) := by
    rw [power, Nat.mul_add]
    ac_rfl
  rw [source, translate]
  ac_rfl

private theorem slope_eq_of_two_hits {p q a b s t : ℕ} (lt : s < t)
    (first : p + a * s = q + b * s) (second : p + a * t = q + b * t) : a = b := by
  have decompose : t = s + (t - s) := by omega
  have left : a * t = a * s + a * (t - s) := by rw [← Nat.mul_add, ← decompose]
  have right : b * t = b * s + b * (t - s) := by rw [← Nat.mul_add, ← decompose]
  rw [left, right, ← Nat.add_assoc, ← Nat.add_assoc, first] at second
  exact Nat.mul_right_cancel (by omega) (Nat.add_left_cancel second)

/-- Two distinct lifts of a fixed residue cannot both yield a merger at the
same prescribed unequal shortcut times for starts affine in the source. -/
theorem repeated_meeting_forces_same_time {H i j r u v a b s t : ℕ}
    (hi : i ≤ H) (hj : j ≤ H) (hu : Odd u) (hv : Odd v) (different : s ≠ t)
    (first : (shortcut^[i]) (u * (r + 2 ^ H * s) + a) =
      (shortcut^[j]) (v * (r + 2 ^ H * s) + b))
    (second : (shortcut^[i]) (u * (r + 2 ^ H * t) + a) =
      (shortcut^[j]) (v * (r + 2 ^ H * t) + b)) :
    i = j := by
  obtain ⟨c, hc, left⟩ := source_translate hi hu r a
  obtain ⟨d, hd, right⟩ := source_translate hj hv r b
  rw [left, right] at first second
  have same_slope : c * 2 ^ (H - i) = d * 2 ^ (H - j) := by
    rcases lt_or_gt_of_ne different with earlier | later
    · exact slope_eq_of_two_hits earlier first second
    · exact slope_eq_of_two_hits later second first
  have same_power := odd_mul_two_pow_exp hc hd same_slope
  omega

open scoped Classical in
/-- The number of starts with an unequal-time meeting by H is bounded
uniformly in the source cutoff N. -/
theorem unequal_meetings_card_le (N H u v a b : ℕ) (hu : Odd u) (hv : Odd v) :
    ((Finset.range N).filter (fun n => ∃ p : Fin (H + 1) × Fin (H + 1),
      p.1 ≠ p.2 ∧ (shortcut^[p.1.val]) (u * n + a) =
        (shortcut^[p.2.val]) (v * n + b))).card ≤ 2 ^ H * ((H + 1) * (H + 1)) := by
  let meets (n : ℕ) (p : Fin (H + 1) × Fin (H + 1)) :=
    p.1 ≠ p.2 ∧ (shortcut^[p.1.val]) (u * n + a) = (shortcut^[p.2.val]) (v * n + b)
  let hits := (Finset.range N).filter (fun n => ∃ p, meets n p)
  let pick (n : ↥hits) := Classical.choose (Finset.mem_filter.mp n.property).2
  have picked (n : ↥hits) : meets n.val (pick n) :=
    Classical.choose_spec (Finset.mem_filter.mp n.property).2
  let encode (n : ↥hits) : Fin (2 ^ H) × (Fin (H + 1) × Fin (H + 1)) :=
    (⟨n.val % 2 ^ H, Nat.mod_lt _ (Nat.two_pow_pos H)⟩, pick n)
  have injective : Function.Injective encode := by
    intro x y equal
    have residues : x.val % 2 ^ H = y.val % 2 ^ H :=
      congrArg (fun p => p.1.val) equal
    have same_pair : pick x = pick y := congrArg Prod.snd equal
    obtain ⟨unequal, at_x⟩ := picked x
    have at_y := (picked y).2
    rw [← same_pair] at at_y
    let r := x.val % 2 ^ H
    let s := x.val / 2 ^ H
    let t := y.val / 2 ^ H
    have eq_x : x.val = r + 2 ^ H * s := (Nat.mod_add_div x.val (2 ^ H)).symm
    have eq_y : y.val = r + 2 ^ H * t := by
      dsimp [r, t]
      rw [residues, Nat.mod_add_div]
    apply Subtype.ext
    by_contra distinct
    have distinct_lifts : s ≠ t := by
      intro equal_lifts
      exact distinct (by rw [eq_x, eq_y, equal_lifts])
    rw [eq_x] at at_x
    rw [eq_y] at at_y
    have same_time := repeated_meeting_forces_same_time
      (Nat.lt_succ_iff.mp (pick x).1.isLt) (Nat.lt_succ_iff.mp (pick x).2.isLt)
      hu hv distinct_lifts at_x at_y
    exact unequal (Fin.ext same_time)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective encode injective

def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddSteps k n + (shortcut^[k]) n % 2

/-- Bounds the additive error in the shortcut iterate after rescaling
by the powers of two and three contributed by its parity word. -/
theorem affine_envelope (k n : ℕ) :
    3 ^ oddSteps k n * n ≤ 2 ^ k * (shortcut^[k]) n ∧
      3 * (2 ^ k * (shortcut^[k]) n) ≤ 3 ^ oddSteps k n * (3 * n + 2 ^ k) := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    let y := (shortcut^[k]) n
    have half_even (even : y % 2 = 0) : 2 * shortcut y = y := by
      simp only [shortcut, if_pos even]
      omega
    have half_odd (odd : y % 2 ≠ 0) : 2 * shortcut y = 3 * y + 1 := by
      simp only [shortcut, if_neg odd]
      omega
    rw [Function.iterate_succ_apply']
    change 3 ^ (oddSteps k n + y % 2) * n ≤ 2 ^ (k + 1) * shortcut y ∧
      3 * (2 ^ (k + 1) * shortcut y) ≤ 3 ^ (oddSteps k n + y % 2) * (3 * n + 2 ^ (k + 1))
    change 3 ^ oddSteps k n * n ≤ 2 ^ k * y ∧
      3 * (2 ^ k * y) ≤ 3 ^ oddSteps k n * (3 * n + 2 ^ k) at ih
    by_cases even : y % 2 = 0
    · have next : 2 ^ (k + 1) * shortcut y = 2 ^ k * y := by
        rw [pow_succ, Nat.mul_assoc, half_even even]
      rw [even, Nat.add_zero, next]
      refine ⟨ih.1, ih.2.trans ?_⟩
      apply Nat.mul_le_mul_left
      rw [pow_succ]
      omega
    · have rem : y % 2 = 1 := by omega
      have next : 2 ^ (k + 1) * shortcut y = 3 * (2 ^ k * y) + 2 ^ k := by
        rw [pow_succ, Nat.mul_assoc, half_odd even, Nat.mul_add, Nat.mul_one]
        ac_rfl
      rw [rem, next, pow_succ, pow_succ]
      constructor
      · calc
          3 ^ oddSteps k n * 3 * n = 3 * (3 ^ oddSteps k n * n) := by ac_rfl
          _ ≤ 3 * (2 ^ k * y) := Nat.mul_le_mul_left _ ih.1
          _ ≤ _ := Nat.le_add_right _ _
      · have positive : 1 ≤ (3 : ℕ) ^ oddSteps k n :=
          Nat.pow_pos (by decide)
        have term : 3 * 2 ^ k ≤ 3 * (3 ^ oddSteps k n * 2 ^ k) := by
          simpa only [Nat.one_mul] using
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (2 ^ k) positive)
        calc
          3 * (3 * (2 ^ k * y) + 2 ^ k) = 3 * (3 * (2 ^ k * y)) + 3 * 2 ^ k :=
            Nat.mul_add ..
          _ ≤ 3 * (3 ^ oddSteps k n * (3 * n + 2 ^ k)) +
                3 * (3 ^ oddSteps k n * 2 ^ k) :=
            Nat.add_le_add (Nat.mul_le_mul_left 3 ih.2) term
          _ = 3 ^ oddSteps k n * 3 * (3 * n + 2 ^ k * 2) := by
            rw [show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega]
            simp only [Nat.mul_add]
            ac_rfl

private theorem close_factors {A B V E D : ℕ}
    (left : A * V ≤ B * (V + E)) (right : B * V ≤ A * (V + E))
    (small : min A B ≤ D) (large : D * E < V) : A = B := by
  have no_increase {a b : ℕ} (lt : a < b) (bound : a ≤ D)
      (reverse : b * V ≤ a * (V + E)) : False := by
    have next : (a + 1) * V ≤ b * V := Nat.mul_le_mul_right V lt
    have error : a * E ≤ D * E := Nat.mul_le_mul_right E bound
    rw [Nat.add_mul, Nat.one_mul] at next
    rw [Nat.mul_add] at reverse
    omega
  rcases lt_trichotomy A B with lt | equal | gt
  · exact (no_increase lt (by simpa [Nat.min_eq_left lt.le] using small) right).elim
  · exact equal
  · exact (no_increase gt (by simpa [Nat.min_eq_right gt.le] using small) left).elim

private theorem close_powers {p q d V E D : ℕ}
    (left : 3 ^ p * V ≤ (2 ^ d * 3 ^ q) * (V + E))
    (right : (2 ^ d * 3 ^ q) * V ≤ 3 ^ p * (V + E))
    (bound : 2 ^ d ≤ D) (large : D * E < V) : d = 0 ∧ p = q := by
  have reduce {c a b : ℕ} (positive : 0 < c) (ineq : c * a ≤ c * b) : a ≤ b :=
    Nat.le_of_mul_le_mul_left ineq positive
  by_cases order : q ≤ p
  · have split : (3 : ℕ) ^ p = 3 ^ q * 3 ^ (p - q) := by
      rw [← pow_add, Nat.add_sub_of_le order]
    have left' : (3 : ℕ) ^ (p - q) * V ≤ 2 ^ d * (V + E) := by
      apply reduce (c := 3 ^ q) (Nat.pow_pos (by decide))
      simpa only [split, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using left
    have right' : (2 : ℕ) ^ d * V ≤ 3 ^ (p - q) * (V + E) := by
      apply reduce (c := 3 ^ q) (Nat.pow_pos (by decide))
      simpa only [split, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using right
    have factors := close_factors left' right' ((Nat.min_le_right _ _).trans bound) large
    have odd : Odd ((3 : ℕ) ^ (p - q)) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
    have time : 0 = d := odd_mul_two_pow_exp odd odd_one (by simpa using factors)
    rw [← time, pow_zero] at factors
    have same : p - q = 0 := (Nat.pow_right_inj (by decide : 1 < (3 : ℕ))).mp
      (factors.trans (pow_zero 3).symm)
    exact ⟨time.symm, by omega⟩
  · have split : (3 : ℕ) ^ q = 3 ^ p * 3 ^ (q - p) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : p ≤ q)]
    have left' : 1 * V ≤ (2 ^ d * 3 ^ (q - p)) * (V + E) := by
      apply reduce (c := 3 ^ p) (Nat.pow_pos (by decide))
      simpa only [split, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using left
    have right' : (2 ^ d * 3 ^ (q - p)) * V ≤ 1 * (V + E) := by
      apply reduce (c := 3 ^ p) (Nat.pow_pos (by decide))
      simpa only [split, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using right
    have one_le : 1 ≤ D := (Nat.two_pow_pos d).trans_le bound
    have factors := close_factors left' right' ((Nat.min_le_left _ _).trans one_le) large
    have three_le : 3 ≤ (3 : ℕ) ^ (q - p) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 1 ≤ q - p)
    have product : 3 ≤ 2 ^ d * 3 ^ (q - p) := by
      have multiplied := Nat.mul_le_mul_right ((3 : ℕ) ^ (q - p)) (Nat.two_pow_pos d)
      exact three_le.trans (by simpa only [Nat.one_mul] using multiplied)
    omega

private theorem source_envelope (i H n c a : ℕ) (hi : i ≤ H) (ha : a ≤ 3 ^ c) :
    let x := 3 ^ c * n + a
    let p := oddSteps i x + c
    3 ^ p * n ≤ 2 ^ i * (shortcut^[i]) x ∧
      3 * (2 ^ i * (shortcut^[i]) x) ≤ 3 ^ p * (3 * n + (3 + 2 ^ H)) := by
  dsimp only
  let x := 3 ^ c * n + a
  let q := oddSteps i x
  change 3 ^ (q + c) * n ≤ 2 ^ i * (shortcut^[i]) x ∧
    3 * (2 ^ i * (shortcut^[i]) x) ≤ 3 ^ (q + c) * (3 * n + (3 + 2 ^ H))
  obtain ⟨lower, upper⟩ := affine_envelope i x
  rw [pow_add]
  constructor
  · calc
      (3 ^ q * 3 ^ c) * n = 3 ^ q * (3 ^ c * n) := Nat.mul_assoc ..
      _ ≤ 3 ^ q * x := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ _ := lower
  · have hc : 1 ≤ (3 : ℕ) ^ c := Nat.pow_pos (by decide)
    have hpow : 2 ^ i ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hi
    have hoffset : 3 * a ≤ 3 ^ c * 3 := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 3 ha
    have herror : 2 ^ i ≤ 3 ^ c * 2 ^ H := hpow.trans (by
      simpa using Nat.mul_le_mul_right ((2 : ℕ) ^ H) hc)
    calc
      _ ≤ 3 ^ q * (3 * x + 2 ^ i) := upper
      _ ≤ 3 ^ q * (3 ^ c * (3 * n + (3 + 2 ^ H))) := by
        apply Nat.mul_le_mul_left
        dsimp [x]
        simp only [Nat.mul_add]
        rw [show 3 * (3 ^ c * n) = 3 ^ c * (3 * n) by ac_rfl, ← Nat.add_assoc]
        exact Nat.add_le_add (Nat.add_le_add_left hoffset _) herror
      _ = _ := (Nat.mul_assoc ..).symm

private theorem ordered_short_clocks {H i j p q n y : ℕ}
    (hi : i ≤ H) (order : j ≤ i) (large : 2 ^ H * (3 + 2 ^ H) < 3 * n)
    (li : 3 ^ p * n ≤ 2 ^ i * y) (ui : 3 * (2 ^ i * y) ≤ 3 ^ p * (3 * n + (3 + 2 ^ H)))
    (lj : 3 ^ q * n ≤ 2 ^ j * y) (uj : 3 * (2 ^ j * y) ≤ 3 ^ q * (3 * n + (3 + 2 ^ H))) :
    i = j ∧ p = q := by
  have split : (2 : ℕ) ^ i = 2 ^ (i - j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel order]
  have lhs : 3 ^ p * (3 * n) ≤ (2 ^ (i - j) * 3 ^ q) * (3 * n + (3 + 2 ^ H)) := by
    calc
      _ = 3 * (3 ^ p * n) := by ac_rfl
      _ ≤ 3 * (2 ^ i * y) := Nat.mul_le_mul_left 3 li
      _ = 2 ^ (i - j) * (3 * (2 ^ j * y)) := by rw [split]; ac_rfl
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2 ^ (i - j)) uj
  have rhs : (2 ^ (i - j) * 3 ^ q) * (3 * n) ≤ 3 ^ p * (3 * n + (3 + 2 ^ H)) := by
    calc
      _ = 3 * (2 ^ (i - j) * (3 ^ q * n)) := by ac_rfl
      _ ≤ 3 * (2 ^ (i - j) * (2 ^ j * y)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ lj)
      _ = 3 * (2 ^ i * y) := by rw [split, Nat.mul_assoc]
      _ ≤ _ := ui
  have pow_bound : 2 ^ (i - j) ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨gap, count⟩ := close_powers lhs rhs pow_bound large
  exact ⟨by omega, count⟩

/-- Before the additive errors are large relative to the starts, meetings
of the affine source forms have the same time and adjusted odd count. -/
theorem short_power_source_meeting {H i j n c d a b : ℕ}
    (hi : i ≤ H) (hj : j ≤ H) (ha : a ≤ 3 ^ c) (hb : b ≤ 3 ^ d)
    (large : 2 ^ H * (3 + 2 ^ H) < 3 * n)
    (meet : (shortcut^[i]) (3 ^ c * n + a) = (shortcut^[j]) (3 ^ d * n + b)) :
    i = j ∧ oddSteps i (3 ^ c * n + a) + c = oddSteps j (3 ^ d * n + b) + d := by
  obtain ⟨li, ui⟩ := source_envelope i H n c a hi ha
  obtain ⟨lj, uj⟩ := source_envelope j H n d b hj hb
  rw [← meet] at lj uj
  rcases Nat.le_total j i with order | order
  · exact ordered_short_clocks hi order large li ui lj uj
  · obtain ⟨clock, count⟩ := ordered_short_clocks hj order large lj uj li ui
    exact ⟨clock.symm, count.symm⟩

/-- The early-clock conclusion for either endpoint of the mixed triple. -/
theorem short_mixed_triple_meeting {H i j n offset : ℕ}
    (hi : i ≤ H) (hj : j ≤ H) (endpoint : offset ≤ 1)
    (large : 2 ^ H * (3 + 2 ^ H) < 3 * n)
    (meet : (shortcut^[i]) (n + offset) = (shortcut^[j]) (3 * n + 2)) :
    i = j ∧ oddSteps i (n + offset) = oddSteps j (3 * n + 2) + 1 := by
  have result := short_power_source_meeting (n := n) (c := 0) (d := 1)
    (a := offset) (b := 2) hi hj (by simpa using endpoint) (by decide) large (by simpa using meet)
  simpa using result

end CollatzResearch

#print axioms CollatzResearch.iterate_translate
#print axioms CollatzResearch.iterate_translate_pow
#print axioms CollatzResearch.uniform_fiber
#print axioms CollatzResearch.joint_residues
#print axioms CollatzResearch.repeated_meeting_forces_same_time
#print axioms CollatzResearch.unequal_meetings_card_le
#print axioms CollatzResearch.affine_envelope
#print axioms CollatzResearch.short_power_source_meeting
#print axioms CollatzResearch.short_mixed_triple_meeting
