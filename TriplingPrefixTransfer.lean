import DyadicFrontierMass
import Mathlib.Data.Nat.Find

namespace CollatzResearch

/-- Includes the source itself and excludes the zero quotient. -/
def AllDyadicPrefixesTrue (label : Nat → Bool) (n : Nat) : Prop :=
  ∀ j, 0 < n / 2 ^ j → label (n / 2 ^ j) = true

private theorem dyadic_prefix_positive_depth_le {n j : Nat} (pos : 0 < n / 2 ^ j) : j ≤ n := by
  have below : 2 ^ j ≤ n := by
    by_contra! large
    rw [Nat.div_eq_of_lt large] at pos
    contradiction
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans below

/-- Among false quotients at or above a specified depth, the first
false binary prefix is itself in the prefix-free set. -/
theorem exists_first_false_dyadic_prefix (label : Nat → Bool) {n j : Nat}
    (pos : 0 < n / 2 ^ j) (bad : label (n / 2 ^ j) = false) :
    ∃ k, j ≤ k ∧ n / 2 ^ k ∈ falseDyadicFrontierPrefix label n := by
  let P (k : Nat) := 0 < n / 2 ^ k ∧ label (n / 2 ^ k) = false
  let k := Nat.findGreatest P n
  have picked : P k := Nat.findGreatest_spec (P := P) (dyadic_prefix_positive_depth_le pos) ⟨pos, bad⟩
  refine ⟨k, Nat.le_findGreatest (P := P) (dyadic_prefix_positive_depth_le pos) ⟨pos, bad⟩, ?_⟩
  apply Finset.mem_filter.mpr ⟨mem_falseStartPrefix.mpr ⟨Nat.div_le_self _ _, picked.1, picked.2⟩, ?_⟩
  apply (no_false_dyadic_ancestor_iff label _).mpr
  intro d positive p_pos
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at p_pos ⊢
  cases color : label (n / 2 ^ (k + d)) with
  | true => rfl
  | false =>
    have previous : k + d ≤ k := Nat.le_findGreatest (P := P)
      (dyadic_prefix_positive_depth_le p_pos) ⟨p_pos, color⟩
    omega

private theorem tripling_prefix_carry (q d offset : Nat) (pos : 0 < d) :
    (3 * q + offset) / d = 3 * (q / d) + (3 * (q % d) + offset) / d := by
  have form : 3 * q + offset = d * (3 * (q / d)) + (3 * (q % d) + offset) := by
    calc
      _ = 3 * (q % d + d * (q / d)) + offset := by rw [Nat.mod_add_div]
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  rw [form, Nat.mul_add_div pos]

private theorem carry_one_even_parent_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (p : Nat) :
    label (3 * p + 1) = label (4 * p + 1) := by
  have same := odd_step (2 * p)
  rw [show 2 * (2 * p) + 1 = 4 * p + 1 by omega,
    show 3 * (2 * p) + 2 = 2 * (3 * p + 1) by omega, halve] at same
  exact same.symm

private theorem three_carry_cases {c : Nat} (range : c < 3) : c = 0 ∨ c = 1 ∨ c = 2 := by omega

private theorem frontier_is_primitive (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (base : label 1 = true) {X m : Nat}
    (frontier : m ∈ falseDyadicFrontierPrefix label X) : m ∈ primitiveFalsePrefix label X := by
  obtain ⟨start, no⟩ := Finset.mem_filter.mp frontier
  obtain ⟨_, pos, bad⟩ := mem_falseStartPrefix.mp start
  have large : 1 < m := by
    by_contra! small
    rw [show m = 1 by omega, base] at bad
    contradiction
  have half : label (m / 2) = true := (no_false_dyadic_ancestor_iff label m).mp no 1 (by decide) (by omega)
  have odd : m % 2 = 1 := by
    by_contra! even
    have same := halve (m / 2)
    rw [show 2 * (m / 2) = m by omega, half, bad] at same
    contradiction
  exact Finset.mem_filter.mpr ⟨start, odd, half⟩

/-- The first false prefix of a triple charges to an odd prefix of the
original cofactor, provided all its positive prefixes are true. -/
theorem false_tripling_prefix_charges_to_true_prefix (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {q j : Nat} (good : AllDyadicPrefixesTrue label q)
    (frontier : (3 * q) / 2 ^ j ∈ falseDyadicFrontierPrefix label (3 * q)) :
    ∃ k, (k = j ∨ k + 1 = j) ∧
      q / 2 ^ k ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) (3 * q) := by
  let m := (3 * q) / 2 ^ j
  have primitive : m ∈ primitiveFalsePrefix label (3 * q) := frontier_is_primitive label halve base frontier
  obtain ⟨start, m_odd, half_good⟩ := Finset.mem_filter.mp primitive
  have no := (Finset.mem_filter.mp frontier).2
  obtain ⟨_, m_pos, m_bad⟩ := mem_falseStartPrefix.mp start
  have rise : label (2 * m + 1) = false := by
    rcases odd_run_label_split label halve odd_step m_odd with down | up
    · rw [show (m - 1) / 2 = m / 2 by omega, half_good, m_bad] at down
      contradiction
    · exact up.symm.trans m_bad
  have charge (k : Nat) (pos : 0 < q / 2 ^ k)
      (form : m = 3 * (q / 2 ^ k) ∨ (2 * m + 1 = 3 * (q / 2 ^ k) ∧ (q / 2 ^ k) % 4 = 1)) :
      q / 2 ^ k ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) (3 * q) := by
    let u := q / 2 ^ k
    have upper : u ≤ q := Nat.div_le_self _ _
    have true_u := good k pos
    rcases form with direct | ⟨lift, parity⟩
    · have odd : u % 2 = 1 := by omega
      have failure : FailedTripling label u := ⟨true_u, direct ▸ m_bad⟩
      have belongs : u ∈ oddTriplingFailurePrefix label ((2 * (3 * q) + 1) / 3) :=
        mem_oddTriplingFailurePrefix.mpr ⟨by omega, pos, odd, failure⟩
      exact Finset.mem_filter.mpr ⟨belongs, Or.inl ⟨direct ▸ primitive, direct ▸ no⟩⟩
    · have failure : FailedTripling label u := ⟨true_u, lift ▸ rise⟩
      have belongs : u ∈ oddTriplingFailurePrefix label ((2 * (3 * q) + 1) / 3) :=
        mem_oddTriplingFailurePrefix.mpr ⟨by omega, pos, by omega, failure⟩
      have source : (3 * u - 1) / 2 = m := by omega
      exact Finset.mem_filter.mpr ⟨belongs, Or.inr ⟨parity, source.symm ▸ primitive, source.symm ▸ no⟩⟩
  let p := q / 2 ^ j
  let r := q % 2 ^ j
  let c := 3 * r / 2 ^ j
  have carry : m = 3 * p + c := by
    simpa only [Nat.add_zero] using tripling_prefix_carry q _ 0 (Nat.two_pow_pos j)
  have remainder : r < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have c_range : c < 3 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (by omega)
  by_cases zero : c = 0
  · have form : m = 3 * p := by omega
    exact ⟨j, Or.inl rfl, charge j (by change 0 < p; omega) (Or.inl form)⟩
  have possibilities : c = 1 ∨ c = 2 := (three_carry_cases c_range).resolve_left zero
  have j_pos : 0 < j := by
    by_contra! low
    have j_zero : j = 0 := by omega
    exact zero (by simp [c, r, j_zero, Nat.mod_one])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let e := 2 ^ k
  let v := q / e
  have power : (2 : Nat) ^ k.succ = e * 2 := rfl
  have v_half : v / 2 = p := by dsimp [v, p]; rw [Nat.div_div_eq_div_mul, power]
  have bit : r / e = v % 2 := by
    dsimp [r, e, v]
    rw [power]
    exact Nat.mod_mul_right_div_self q (2 ^ k) 2
  have c_lower : c * (e * 2) ≤ 3 * r := by
    have le := Nat.div_mul_le_self (3 * r) (2 ^ k.succ)
    change c * 2 ^ k.succ ≤ 3 * r at le
    rwa [power] at le
  by_cases high : v % 2 = 1
  · have child : v = 2 * p + 1 := by omega
    have v_pos : 0 < v := by omega
    have v_true : label v = true := good k v_pos
    by_cases one : c = 1
    · have m_form : m = 3 * p + 1 := by omega
      have parity : v % 4 = 1 := by omega
      exact ⟨k, Or.inr rfl, charge k v_pos (Or.inr ⟨by change 2 * m + 1 = 3 * v; omega, parity⟩)⟩
    · have m_form : m = 3 * p + 2 := by rw [carry, possibilities.resolve_left one]
      have same := odd_step p
      rw [← child, ← m_form, v_true, m_bad] at same
      contradiction
  · have r_low : r < e := by
      by_contra! large
      have r_pos := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (show 1 * e ≤ r by simpa using large)
      change 1 ≤ r / e at r_pos
      rw [bit] at r_pos
      omega
    have not_two : c ≠ 2 := by intro two; rw [two] at c_lower; omega
    have one : c = 1 := possibilities.resolve_right not_two
    rw [one, Nat.one_mul] at c_lower
    have m_form : m = 3 * p + 1 := by omega
    have deeper : 0 < k := by
      by_contra! k_small
      have k_zero : k = 0 := by omega
      have e_one : e = 1 := by simp [e, k_zero]
      rw [e_one] at r_low c_lower
      omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let g := 2 ^ s
    have e_form : e = g * 2 := rfl
    rw [e_form] at c_lower r_low
    have low_digit : r / g = 1 := by
      have low : 1 * g ≤ r := by omega
      have high : r < 2 * g := by omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr high))
        ((Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr low)
    have word : q / g = 4 * p + 1 := by
      have form : q = g * (4 * p) + r := by
        have original := Nat.mod_add_div q (2 ^ (s.succ.succ))
        change r + 2 ^ (s.succ.succ) * p = q at original
        rw [power, e_form] at original
        calc q = r + (g * 2 * 2) * p := original.symm
             _ = g * (4 * p) + r := by rw [Nat.add_comm]; ac_rfl
      rw [form, Nat.mul_add_div (Nat.two_pow_pos s), low_digit]
    have true_word : label (4 * p + 1) = true := by
      have label_word := good s (by change 0 < q / g; omega)
      rwa [word] at label_word
    rw [m_form, carry_one_even_parent_label label halve odd_step, true_word] at m_bad
    contradiction

private theorem dyadic_prefix_nesting (n a b : Nat) : (n / 2 ^ a) / 2 ^ b = n / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem true_odd_shortcut_label (label : Nat → Bool)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat} (odd : q % 2 = 1) :
    label ((3 * q + 1) / 2) = label q := by
  have same := odd_step (q / 2)
  rw [show 2 * (q / 2) + 1 = q by omega, show 3 * (q / 2) + 2 = (3 * q + 1) / 2 by omega] at same
  exact same.symm

private theorem odd_successor_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat} (odd : q % 2 = 1) :
    label (3 * q + 1) = label q := by
  have same := halve ((3 * q + 1) / 2)
  rw [show 2 * ((3 * q + 1) / 2) = 3 * q + 1 by omega] at same
  exact same.trans (true_odd_shortcut_label label odd_step odd)

private theorem dyadic_multiple_label (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n) (j u : Nat) : label (2 ^ j * u) = label u := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ, Nat.mul_comm ((2 : Nat) ^ j) 2, Nat.mul_assoc, halve, ih]

private theorem false_prefix_of_odd_successor_is_triple_prefix (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q d : Nat}
    (odd : q % 2 = 1) (good : label q = true) (d_pos : 0 < d) (power : ∃ j, d = 2 ^ j)
    (bad : label ((3 * q + 1) / d) = false) : (3 * q + 1) / d = (3 * q) / d := by
  let r := (3 * q) % d
  let u := (3 * q) / d
  have rem : r < d := Nat.mod_lt _ d_pos
  have repr : 3 * q + 1 = d * u + (r + 1) := by
    have first := Nat.mod_add_div (3 * q) d
    change r + d * u = 3 * q at first
    rw [← first]
    omega
  have small : r + 1 < d := by
    by_contra! wrap
    have full : r + 1 = d := by omega
    have whole : 3 * q + 1 = d * (u + 1) := by rw [repr, full, Nat.mul_add, Nat.mul_one]
    have value : (3 * q + 1) / d = u + 1 := by rw [whole, Nat.mul_div_right _ d_pos]
    have agree := odd_successor_label label halve odd_step odd
    obtain ⟨j, d_eq⟩ := power
    rw [whole, d_eq, dyadic_multiple_label label halve, good] at agree
    rw [value, agree] at bad
    contradiction
  rw [repr, Nat.mul_add_div d_pos, Nat.div_eq_of_lt small, Nat.add_zero]

private theorem exists_false_prefix_of_not_all (label : Nat → Bool) {n : Nat}
    (bad : ¬AllDyadicPrefixesTrue label n) : ∃ j, 0 < n / 2 ^ j ∧ label (n / 2 ^ j) = false := by
  by_contra! no
  apply bad
  intro j pos
  cases color : label (n / 2 ^ j) with
  | true => rfl
  | false => exact False.elim (no j pos color)

/-- A shortcut leaving the class with all prefixes true exposes a
strictly smaller odd directed failure among the source's own prefixes. -/
theorem shortcut_leaves_all_true_prefixes (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true) {q : Nat}
    (good : AllDyadicPrefixesTrue label q) (bad : ¬AllDyadicPrefixesTrue label (shortcut q)) :
    ∃ k, 0 < k ∧ q / 2 ^ k ∈ uncoveredPrimitiveFailures label (falseDyadicAncestorCovered label) (3 * q) := by
  obtain ⟨d, positive, color⟩ := exists_false_prefix_of_not_all label bad
  by_cases even : q % 2 = 0
  · rw [shortcut, if_pos even] at positive color
    have quotient : (q / 2) / 2 ^ d = q / 2 ^ (1 + d) := dyadic_prefix_nesting q 1 d
    rw [quotient] at positive color
    exact False.elim (by rw [good (1 + d) positive] at color; contradiction)
  have odd : q % 2 = 1 := by omega
  rw [shortcut, if_neg even] at positive color
  have quotient : ((3 * q + 1) / 2) / 2 ^ d = (3 * q + 1) / 2 ^ (d + 1) := by
    have nested := dyadic_prefix_nesting (3 * q + 1) 1 d
    rw [Nat.add_comm 1] at nested
    exact nested
  rw [quotient] at positive color
  have q_good : label q = true := by
    have q_pos : 0 < q := by omega
    simpa using good 0 (by simpa using q_pos)
  have same := false_prefix_of_odd_successor_is_triple_prefix label halve odd_step odd q_good
    (Nat.two_pow_pos (d + 1)) ⟨d + 1, rfl⟩ color
  have d_pos : 0 < d := by
    by_contra! zero
    have d_zero : d = 0 := by omega
    rw [d_zero, show (2 : Nat) ^ (0 + 1) = 2 by decide] at same
    omega
  rw [same] at positive color
  obtain ⟨j, j_bound, first⟩ := exists_first_false_dyadic_prefix label positive color
  obtain ⟨k, form, hit⟩ := false_tripling_prefix_charges_to_true_prefix label halve odd_step base good first
  exact ⟨k, by rcases form with h | h <;> omega, hit⟩

/-- A shortcut entering the class with all prefixes true exposes the
opposite directed failure at its first false binary prefix. -/
theorem shortcut_enters_all_true_prefixes (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true) {q : Nat}
    (bad : ¬AllDyadicPrefixesTrue label q) (good : AllDyadicPrefixesTrue label (shortcut q)) :
    ∃ j, 0 < j ∧ q / 2 ^ j ∈ falseDyadicFrontierPrefix label q ∧ label (3 * (q / 2 ^ j)) = true := by
  obtain ⟨d, positive, color⟩ := exists_false_prefix_of_not_all label bad
  have q_pos : 0 < q := positive.trans_le (Nat.div_le_self _ _)
  have q_good : label q = true := by
    by_cases even : q % 2 = 0
    · have p_pos : 0 < q / 2 := by omega
      have equal : q = 2 * (q / 2) := by omega
      rw [equal, halve]
      have reached := good 0 (by simp [shortcut, even, p_pos])
      simpa [shortcut, even] using reached
    · have odd : q % 2 = 1 := by omega
      have reached := good 0 (by simp [shortcut, even]; omega)
      simpa [shortcut, even, true_odd_shortcut_label label odd_step odd] using reached
  have d_pos : 0 < d := by
    by_contra! zero
    have d_zero : d = 0 := by omega
    simp [d_zero, q_good] at color
  by_cases even : q % 2 = 0
  · have prefix_eq : q / 2 ^ d = (q / 2) / 2 ^ (d - 1) := by
      have nested := dyadic_prefix_nesting q 1 (d - 1)
      rw [show 1 + (d - 1) = d by omega] at nested
      exact nested.symm
    rw [prefix_eq] at positive color
    have reached := good (d - 1) (by simpa [shortcut, even] using positive)
    simp [shortcut, even] at reached
    rw [reached] at color
    contradiction
  obtain ⟨j, j_bound, frontier⟩ := exists_first_false_dyadic_prefix label positive color
  have j_pos : 0 < j := by omega
  let p := q / 2 ^ j
  have primitive : p ∈ primitiveFalsePrefix label q := frontier_is_primitive label halve base frontier
  obtain ⟨p_member, p_odd, half_good⟩ := Finset.mem_filter.mp primitive
  obtain ⟨_, p_pos, p_bad⟩ := mem_falseStartPrefix.mp p_member
  change 0 < p at p_pos
  change label p = false at p_bad
  have upper_bad : label (2 * p + 1) = false := by
    rcases odd_run_label_split label halve odd_step p_odd with down | up
    · rw [show (p - 1) / 2 = p / 2 by omega, half_good, p_bad] at down
      contradiction
    · exact up.symm.trans p_bad
  let c := (3 * (q % 2 ^ j) + 1) / 2 ^ j
  have carry : (3 * q + 1) / 2 ^ j = 3 * p + c := tripling_prefix_carry q _ 1 (Nat.two_pow_pos j)
  have remainder := Nat.mod_lt q (Nat.two_pow_pos j)
  have c_range : c < 3 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (by omega)
  have reach_pos : 0 < (3 * q + 1) / 2 ^ j := by
    rw [carry]
    exact Nat.add_pos_left (Nat.mul_pos (by decide) p_pos) _
  have prefix_eq : (3 * q + 1) / 2 ^ j = ((3 * q + 1) / 2) / 2 ^ (j - 1) := by
    have nested := dyadic_prefix_nesting (3 * q + 1) 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega] at nested
    exact nested.symm
  have reached : label ((3 * q + 1) / 2 ^ j) = true := by
    rw [prefix_eq] at reach_pos ⊢
    simpa [shortcut, even] using good (j - 1) (by simpa [shortcut, even] using reach_pos)
  refine ⟨j, j_pos, frontier, ?_⟩
  rw [carry] at reached
  rcases three_carry_cases c_range with zero | one | two
  · simpa [zero] using reached
  · rw [one, odd_successor_label label halve odd_step p_odd, p_bad] at reached
    contradiction
  · rw [two, ← odd_step, upper_bad] at reached
    contradiction

theorem shortcut_iterate_enters_all_true_prefixes (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {q k : Nat} (bad : ¬AllDyadicPrefixesTrue label q) (good : AllDyadicPrefixesTrue label ((shortcut^[k]) q)) :
    ∃ r p, p ∈ falseDyadicFrontierPrefix label r ∧ label (3 * p) = true := by
  classical
  induction k generalizing q with
  | zero => exact False.elim (bad good)
  | succ k ih =>
    by_cases next : AllDyadicPrefixesTrue label (shortcut q)
    · obtain ⟨j, _, frontier, positive⟩ := shortcut_enters_all_true_prefixes label halve odd_step base bad next
      exact ⟨q, q / 2 ^ j, frontier, positive⟩
    · rw [Function.iterate_succ_apply] at good
      exact ih next good

#print axioms shortcut_leaves_all_true_prefixes
#print axioms shortcut_enters_all_true_prefixes
#print axioms shortcut_iterate_enters_all_true_prefixes
#print axioms exists_first_false_dyadic_prefix
#print axioms false_tripling_prefix_charges_to_true_prefix

end CollatzResearch
