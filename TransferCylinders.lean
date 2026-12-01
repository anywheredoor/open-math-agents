import MixedIndexTransfer
import Mathlib.Tactic.Ring

namespace CollatzResearch

/-- A branch with a fixed low digit block and an invertible multiplier on
the remaining digits. -/
structure TransferDigitBlock (p : Nat) where
  width : Nat
  digit : Nat
  multiplier : Nat
  offset : Nat
  digit_lt : digit < p ^ width
  invertible : multiplier.Coprime p

def TransferDigitBlock.apply {p : Nat} (b : TransferDigitBlock p) (n : Nat) : Option Nat :=
  if n % p ^ b.width = b.digit then some (b.multiplier * (n / p ^ b.width) + b.offset) else none

def transferWordWidth {p : Nat} : List (TransferDigitBlock p) → Nat
  | [] => 0
  | b :: rest => b.width + transferWordWidth rest

def runTransferWord {p : Nat} (n : Nat) : List (TransferDigitBlock p) → Option Nat
  | [] => some n
  | b :: rest => (b.apply n).bind fun m => runTransferWord m rest

def transferWordMultiplier {p : Nat} : List (TransferDigitBlock p) → Nat
  | [] => 1
  | b :: rest => b.multiplier * transferWordMultiplier rest

private def transferBlockOffset {p : Nat} (b : TransferDigitBlock p) : Int :=
  (p ^ b.width : Nat) * (b.offset : Int) - (b.multiplier : Int) * (b.digit : Int)

def transferWordOffset {p : Nat} : List (TransferDigitBlock p) → Int
  | [] => 0
  | b :: rest => (transferWordMultiplier rest : Int) * transferBlockOffset b +
      (p ^ b.width : Nat) * transferWordOffset rest

private theorem digit_block_affine {p n m : Nat} {b : TransferDigitBlock p} (checked : b.apply n = some m) :
    (p ^ b.width : Nat) * (m : Int) = (b.multiplier : Int) * (n : Int) + transferBlockOffset b := by
  by_cases digit : n % p ^ b.width = b.digit
  · simp only [TransferDigitBlock.apply, if_pos digit, Option.some.injEq] at checked
    subst m
    have cast := congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div n (p ^ b.width))
    rw [digit, Int.natCast_add, Int.natCast_mul] at cast
    rw [← cast]
    simp only [Int.natCast_add, Int.natCast_mul]
    unfold transferBlockOffset
    ring
  · simp [TransferDigitBlock.apply, digit] at checked

/-- The actual endpoint has the expected rational slope and a signed
affine offset, with powers of the digit base clearing the denominator. -/
theorem transfer_word_affine {p n m : Nat} {word : List (TransferDigitBlock p)}
    (checked : runTransferWord n word = some m) :
    (p ^ transferWordWidth word : Nat) * (m : Int) =
      (transferWordMultiplier word : Int) * (n : Int) + transferWordOffset word := by
  induction word generalizing n with
  | nil =>
    have same : n = m := by simpa [runTransferWord] using checked
    subst m
    simp [transferWordWidth, transferWordMultiplier, transferWordOffset]
  | cons b word ih =>
    cases edge : b.apply n with
    | none => simp [runTransferWord, edge] at checked
    | some x =>
      have tail : runTransferWord x word = some m := by simpa [runTransferWord, edge] using checked
      have first := digit_block_affine edge
      have last := ih tail
      simp only [transferWordWidth, pow_add, transferWordMultiplier, transferWordOffset, Int.natCast_mul]
      rw [Int.mul_assoc, last, Int.mul_add,
        Int.mul_left_comm (↑(p ^ b.width : Nat)) (↑(transferWordMultiplier word)), first]
      ring

private theorem affine_residue_preimage {modulus a b r : Nat} (positive : 0 < modulus)
    (coprime : modulus.Coprime a) (inside : r < modulus) :
    ∃ u < modulus, ∀ n, (a * n + b) % modulus = r ↔ n % modulus = u := by
  let f (x : Fin modulus) : Fin modulus := ⟨(a * x + b) % modulus, Nat.mod_lt _ positive⟩
  have inj : Function.Injective f := by
    intro x y same
    have eq : a * x.val + b ≡ a * y.val + b [MOD modulus] := congrArg Fin.val same
    have reduced := Nat.ModEq.cancel_left_of_coprime coprime (Nat.ModEq.add_right_cancel' b eq)
    change x.val % modulus = y.val % modulus at reduced
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using reduced
  obtain ⟨u, hit⟩ := (Finite.injective_iff_bijective.mp inj).2 ⟨r, inside⟩
  refine ⟨u.val, u.isLt, fun n => ?_⟩
  let rem : Fin modulus := ⟨n % modulus, Nat.mod_lt _ positive⟩
  have remEq : rem.val ≡ n [MOD modulus] := Nat.mod_mod _ _
  have value : (f rem).val = (a * n + b) % modulus := (remEq.mul_left a).add_right b
  have rvalue : (f u).val = r := congrArg Fin.val hit
  calc
    (a * n + b) % modulus = r ↔ (f rem).val = (f u).val := by rw [value, rvalue]
    _ ↔ rem = u := ⟨fun same => inj (Fin.ext same), congrArg (fun x => (f x).val)⟩
    _ ↔ n % modulus = u.val := ⟨congrArg Fin.val, fun same => Fin.ext same⟩

private theorem residue_product_iff {n m k r s : Nat} (pos : 0 < m) (rsmall : r < m) :
    n % (m * k) = r + m * s ↔ n % m = r ∧ n / m % k = s := by
  constructor
  · intro same
    constructor
    · have short := congrArg (fun x => x % m) same
      simpa only [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rsmall] using short
    · have long := congrArg (fun x => x / m) same
      simpa only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt rsmall, Nat.zero_add] using long
  · rintro ⟨short, long⟩
    rw [Nat.mod_mul, short, long]

/-- Each prescribed sequence of branches is realized on exactly one
residue class of the digit width it consumes. -/
theorem transfer_word_is_residue {p : Nat} (positive : 0 < p) (word : List (TransferDigitBlock p)) :
    ∃ r < p ^ transferWordWidth word, ∀ n, (∃ m, runTransferWord n word = some m) ↔
      n % p ^ transferWordWidth word = r := by
  induction word with
  | nil => simp [transferWordWidth, runTransferWord, Nat.mod_one]
  | cons b rest ih =>
    obtain ⟨r, rsmall, tail⟩ := ih
    let m := p ^ b.width
    let k := p ^ transferWordWidth rest
    have mpos : 0 < m := Nat.pow_pos positive
    have kpos : 0 < k := Nat.pow_pos positive
    have coprime : k.Coprime b.multiplier := b.invertible.symm.pow_left _
    obtain ⟨u, usmall, before⟩ := affine_residue_preimage (a := b.multiplier) (b := b.offset) kpos coprime rsmall
    have power : p ^ transferWordWidth (b :: rest) = m * k := by simp only [transferWordWidth, pow_add, m, k]
    refine ⟨b.digit + m * u, ?_, ?_⟩
    · rw [power]
      calc
        b.digit + m * u < m + m * u := Nat.add_lt_add_right b.digit_lt _
        _ = m * (u + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ m * k := Nat.mul_le_mul_left _ (by omega)
    · intro n
      rw [power, residue_product_iff mpos b.digit_lt]
      by_cases digit : n % m = b.digit
      · have first : b.apply n = some (b.multiplier * (n / m) + b.offset) := by
          simp only [TransferDigitBlock.apply, ← show m = p ^ b.width from rfl, if_pos digit]
        rw [show runTransferWord n (b :: rest) = runTransferWord (b.multiplier * (n / m) + b.offset) rest by
          simp [runTransferWord, first], tail, before]
        simp [digit]
      · have first : b.apply n = none := by simp only [TransferDigitBlock.apply, ← show m = p ^ b.width from rfl, if_neg digit]
        simp [runTransferWord, first, digit]

def mixedForwardBlock : Bool → TransferDigitBlock 3
  | false => ⟨1, 0, 4, 0, by decide, by decide⟩
  | true => ⟨1, 2, 2, 1, by decide, by decide⟩

def mixedBackwardBlock : Bool → TransferDigitBlock 2
  | false => ⟨2, 0, 3, 0, by decide, by decide⟩
  | true => ⟨1, 1, 3, 2, by decide, by decide⟩

theorem mixed_forward_step_word {n m : Nat} :
    mixedForward n = some m ↔ ∃ b : Bool, (mixedForwardBlock b).apply n = some m := by
  by_cases zero : n % 3 = 0
  · simp [mixedForward, zero, mixedForwardBlock, TransferDigitBlock.apply, Bool.exists_bool]
  · by_cases two : n % 3 = 2
    · simp [mixedForward, two, mixedForwardBlock, TransferDigitBlock.apply, Bool.exists_bool]
    · simp [mixedForward, zero, two, mixedForwardBlock, TransferDigitBlock.apply, Bool.exists_bool]

theorem mixed_backward_step_word {n m : Nat} :
    mixedBackward n = some m ↔ ∃ b : Bool, (mixedBackwardBlock b).apply n = some m := by
  by_cases odd : n % 2 = 1
  · have not_four : n % 4 ≠ 0 := by omega
    simp [mixedBackward, odd, not_four, mixedBackwardBlock, TransferDigitBlock.apply, Bool.exists_bool]
  · by_cases four : n % 4 = 0
    · simp [mixedBackward, odd, four, mixedBackwardBlock, TransferDigitBlock.apply, Bool.exists_bool]
    · simp [mixedBackward, odd, four, mixedBackwardBlock, TransferDigitBlock.apply, Bool.exists_bool]

private theorem partial_iterate_chooses_word {p : Nat} (step : Nat → Option Nat) (branch : Bool → TransferDigitBlock p)
    (oneStep : ∀ {n m}, step n = some m ↔ ∃ b : Bool, (branch b).apply n = some m)
    (d n m : Nat) : partialIterate step n d = some m ↔
      ∃ w : List Bool, w.length = d ∧ runTransferWord n (w.map branch) = some m := by
  induction d generalizing n with
  | zero =>
    constructor
    · intro same
      exact ⟨[], rfl, same⟩
    · rintro ⟨w, len, hit⟩
      have empty := List.length_eq_zero_iff.mp len
      subst w
      exact hit
  | succ d ih =>
    constructor
    · intro completed
      cases seen : step n with
      | none => simp [partialIterate, seen] at completed
      | some x =>
        have finish : partialIterate step x d = some m := by simpa [partialIterate, seen] using completed
        obtain ⟨b, first⟩ := oneStep.mp seen
        obtain ⟨w, len, later⟩ := (ih x).mp finish
        exact ⟨b :: w, by simp [len], by simp [runTransferWord, first, later]⟩
    · rintro ⟨w, len, finish⟩
      cases w with
      | nil => simp at len
      | cons b w =>
        cases first : (branch b).apply n with
        | none => simp [runTransferWord, first] at finish
        | some x =>
          have seen := oneStep.mpr ⟨b, first⟩
          have size : w.length = d := by simpa using len
          have later : runTransferWord x (w.map branch) = some m := by simpa [runTransferWord, first] using finish
          have iterate := (ih x).mpr ⟨w, size, later⟩
          simpa [partialIterate, seen] using iterate

theorem mixed_forward_chooses_word (d n m : Nat) : partialIterate mixedForward n d = some m ↔
    ∃ w : List Bool, w.length = d ∧ runTransferWord n (w.map mixedForwardBlock) = some m :=
  partial_iterate_chooses_word mixedForward mixedForwardBlock mixed_forward_step_word d n m

theorem mixed_backward_chooses_word (d n m : Nat) : partialIterate mixedBackward n d = some m ↔
    ∃ w : List Bool, w.length = d ∧ runTransferWord n (w.map mixedBackwardBlock) = some m :=
  partial_iterate_chooses_word mixedBackward mixedBackwardBlock mixed_backward_step_word d n m

theorem mixed_forward_width (word : List Bool) :
    transferWordWidth (word.map mixedForwardBlock) = word.length := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [mixedForwardBlock, transferWordWidth, ih, Nat.add_comm]

theorem mixed_backward_width (word : List Bool) :
    transferWordWidth (word.map mixedBackwardBlock) = word.length + (word.filter (· == false)).length := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [mixedBackwardBlock, transferWordWidth, ih] <;> omega

/-- Prescribing both finite itineraries specifies one Chinese remainder
class, with modulus equal to the product of the two separate moduli. -/
theorem mixed_two_sided_word_is_residue (forward backward : List Bool) :
    let modulus := 3 ^ forward.length * 2 ^ transferWordWidth (backward.map mixedBackwardBlock)
    ∃ r < modulus, ∀ n,
      ((∃ m, runTransferWord n (forward.map mixedForwardBlock) = some m) ∧
        (∃ m, runTransferWord n (backward.map mixedBackwardBlock) = some m)) ↔ n % modulus = r := by
  dsimp only
  obtain ⟨u, hu, first⟩ := transfer_word_is_residue (p := 3) (by decide) (forward.map mixedForwardBlock)
  obtain ⟨v, hv, second⟩ := transfer_word_is_residue (p := 2) (by decide) (backward.map mixedBackwardBlock)
  rw [mixed_forward_width] at hu first
  let m := (3 : Nat) ^ forward.length
  let k := (2 : Nat) ^ transferWordWidth (backward.map mixedBackwardBlock)
  have mt : 0 < m := Nat.pow_pos (by decide)
  have kt : 0 < k := Nat.two_pow_pos _
  have coprime : m.Coprime k := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  let r := Nat.chineseRemainder coprime u v
  have bound : r.val < m * k := Nat.chineseRemainder_lt_mul coprime u v (by omega) (by omega)
  refine ⟨r.val, bound, fun n => ?_⟩
  rw [first, second]
  have left : r.val % m = u := Eq.trans (show r.val % m = u % m from r.property.1) (Nat.mod_eq_of_lt hu)
  have right : r.val % k = v := Eq.trans (show r.val % k = v % k from r.property.2) (Nat.mod_eq_of_lt hv)
  have meet := Nat.modEq_and_modEq_iff_modEq_mul (a := n) (b := r.val) coprime
  change (n % m = r.val % m ∧ n % k = r.val % k) ↔ n % (m * k) = r.val % (m * k) at meet
  simpa only [left, right, Nat.mod_eq_of_lt bound] using meet

/-- No common finite cutoff forces one of the two structural searches to stop. -/
theorem arbitrarily_large_two_sided_prefixes (forward backward : List Bool) (H : Nat) :
    ∃ n > H, (∃ m, runTransferWord n (forward.map mixedForwardBlock) = some m) ∧
      (∃ m, runTransferWord n (backward.map mixedBackwardBlock) = some m) := by
  let modulus := 3 ^ forward.length * 2 ^ transferWordWidth (backward.map mixedBackwardBlock)
  obtain ⟨r, small, joint⟩ := mixed_two_sided_word_is_residue forward backward
  let n := r + modulus * (H + 1)
  have positive : 0 < modulus := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  have big : H < n := by
    have lower : 1 * (H + 1) ≤ modulus * (H + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp [n]
    omega
  have residue : n % modulus = r := by
    change (r + modulus * (H + 1)) % modulus = r
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  exact ⟨n, big, (joint n).mpr residue⟩

def transferWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (transferWords n).map (false :: ·) ++ (transferWords n).map (true :: ·)

def wordProduct (weight : Bool → Nat) : List Bool → Nat
  | [] => 1
  | b :: tail => weight b * wordProduct weight tail

theorem mem_transfer_words_iff {w : List Bool} {d : Nat} : w ∈ transferWords d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [transferWords]
  | succ d ih =>
    cases w with
    | nil => simp [transferWords]
    | cons b tail => cases b <;> simp [transferWords, ih]

private theorem map_mul_sum (a : Nat) (xs : List Nat) : (xs.map (a * ·)).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem transfer_word_product_sum (weight : Bool → Nat) (d : Nat) :
    ((transferWords d).map (wordProduct weight)).sum = (weight false + weight true) ^ d := by
  induction d with
  | zero => simp [transferWords, wordProduct]
  | succ d ih =>
    rw [transferWords, List.map_append, List.sum_append]
    have sumSide (b : Bool) :
        (((transferWords d).map (b :: ·)).map (wordProduct weight)).sum =
          weight b * ((transferWords d).map (wordProduct weight)).sum := by
      simp only [List.map_map, Function.comp_def, wordProduct]
      simpa only [List.map_map, Function.comp_def] using map_mul_sum (weight b)
        ((transferWords d).map (wordProduct weight))
    rw [sumSide false, sumSide true, ih, ← Nat.add_mul, pow_succ']

/-- Rational upper weights for the forward slope to the power seven halves.
Squaring compares these weights with integer seventh powers. -/
theorem forward_moment_step (b : Bool) :
    128 ^ 2 * (mixedForwardBlock b).multiplier ^ 7 ≤ 3 ^ 7 * (if b then 31 else 352) ^ 2 := by
  cases b <;> decide

theorem forward_moment_budget (d : Nat) :
    ((transferWords d).map (wordProduct (fun b => if b then 31 else 352))).sum = 383 ^ d := by
  rw [transfer_word_product_sum]
  rfl

theorem backward_moment_step (b : Bool) :
    16 * (mixedBackwardBlock b).multiplier = (if b then 12 else 3) * 2 ^ (2 * (mixedBackwardBlock b).width) := by
  cases b <;> decide

theorem backward_moment_budget (d : Nat) :
    ((transferWords d).map (wordProduct (fun b => if b then 12 else 3))).sum = 15 ^ d := by
  rw [transfer_word_product_sum]
  rfl

end CollatzResearch

#print axioms CollatzResearch.transfer_word_is_residue
#print axioms CollatzResearch.transfer_word_affine
#print axioms CollatzResearch.mixed_forward_chooses_word
#print axioms CollatzResearch.mixed_backward_chooses_word
#print axioms CollatzResearch.mixed_two_sided_word_is_residue
#print axioms CollatzResearch.arbitrarily_large_two_sided_prefixes
#print axioms CollatzResearch.forward_moment_budget
#print axioms CollatzResearch.backward_moment_budget
