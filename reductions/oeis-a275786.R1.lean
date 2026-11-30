import OMAStatements.S_oeis_a275786

-- Reduction oeis-a275786.R1
-- Credit: @anywheredoor

/-!
The injectivity conjecture for products of triangular numbers over divisors
reduces to pairs incomparable by divisibility with at least one input that
has two distinct prime divisors. Prime-power inputs are distinguished by
the size of the largest prime-power divisor of the resulting product.
-/

namespace TriangularDivisorProducts

open Finset OMA.S_oeis_a275786

private def exponentSum (k : ℕ) : ℕ := ∑ j ∈ range (k + 1), j
private def primePart (p k : ℕ) : ℕ := p ^ exponentSum k
private def remainingPart (p k : ℕ) : ℕ := ∏ j ∈ range (k + 1), (p ^ j + 1) / 2

lemma primePart_succ (p k : ℕ) : primePart p (k + 1) = primePart p k * p ^ (k + 1) := by
  unfold primePart exponentSum
  rw [sum_range_succ, pow_add]

lemma remainingPart_succ (p k : ℕ) :
    remainingPart p (k + 1) = remainingPart p k * ((p ^ (k + 1) + 1) / 2) := by
  unfold remainingPart
  rw [prod_range_succ]

lemma primePart_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < primePart p k :=
  pow_pos hp.pos _

lemma remainingPart_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < remainingPart p k := by
  unfold remainingPart
  apply Finset.prod_pos
  intro j _
  have h := pow_pos hp.pos j
  omega

lemma two_dvd_succ_of_odd {d : ℕ} (hd : Odd d) : 2 ∣ d + 1 := by
  obtain ⟨j, hj⟩ := hd
  exact ⟨j + 1, by omega⟩

lemma a_prime_power_split {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    a (p ^ k) = primePart p k * remainingPart p k := by
  unfold a
  rw [Nat.prod_divisors_prime_pow hp]
  simp only [T, Nat.mul_div_assoc _ (two_dvd_succ_of_odd (ho.pow : Odd (p ^ _)))]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

lemma prime_not_dvd_remainingPart {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ¬ p ∣ remainingPart p k := by
  induction k with
  | zero => simpa [remainingPart] using hp.not_dvd_one
  | succ k ih =>
    rw [remainingPart_succ]
    intro hd
    obtain h | h := hp.dvd_mul.mp hd
    · exact ih h
    have hpow : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
    have hsum : p ∣ p ^ (k + 1) + 1 :=
      Nat.div_mul_cancel (two_dvd_succ_of_odd (ho.pow : Odd (p ^ (k + 1)))) ▸
        dvd_mul_of_dvd_left h 2
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hsum)

lemma remainingPart_lt_primePart {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    remainingPart p k < primePart p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [remainingPart_succ, primePart_succ]
    rcases k with _ | k
    · simp [remainingPart, primePart, exponentSum]
      have := hp.two_le
      omega
    have hpow := pow_pos hp.pos (k + 1 + 1)
    have hle : (p ^ (k + 1 + 1) + 1) / 2 ≤ p ^ (k + 1 + 1) := by omega
    exact (Nat.mul_le_mul_left _ hle).trans_lt
      (Nat.mul_lt_mul_of_pos_right (ih (by omega)) hpow)

/-- The prime part is the largest divisor which is a power of a prime. -/
theorem prime_power_divisor_le {p q k j : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hq : q.Prime) (hd : q ^ j ∣ a (p ^ k)) : q ^ j ≤ primePart p k := by
  rw [a_prime_power_split hp ho] at hd
  by_cases he : q = p
  · subst q
    exact Nat.le_of_dvd (primePart_pos hp k)
      ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right j (prime_not_dvd_remainingPart hp ho k) hd)
  have hc : (q ^ j).Coprime (primePart p k) :=
    Nat.coprime_pow_primes j (exponentSum k) hq hp he
  exact (Nat.le_of_dvd (remainingPart_pos hp k) (hc.dvd_mul_left.mp hd)).trans
    (remainingPart_lt_primePart hp hk).le

lemma strictMono_primePart {p : ℕ} (hp : p.Prime) : StrictMono (primePart p) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [primePart_succ]
  have hpow : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (by omega)
  exact lt_mul_of_one_lt_right (primePart_pos hp k) hpow

/-- Within the positive powers of odd primes, A275786 is injective. -/
theorem odd_prime_powers_injective {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hk : 0 < k) (hl : 0 < l)
    (he : a (p ^ k) = a (q ^ l)) : p = q ∧ k = l := by
  have hdp : primePart p k ∣ a (q ^ l) := by
    rw [← he, a_prime_power_split hp hop]
    exact dvd_mul_right _ _
  have hdq : primePart q l ∣ a (p ^ k) := by
    rw [he, a_prime_power_split hq hoq]
    exact dvd_mul_right _ _
  by_cases hpq : p = q
  · subst q
    refine ⟨rfl, (strictMono_primePart hp).injective ?_⟩
    exact le_antisymm (prime_power_divisor_le hp hop hl hp hdp)
      (prime_power_divisor_le hp hop hk hp hdq)
  have hc : (primePart p k).Coprime (primePart q l) :=
    Nat.coprime_pow_primes (exponentSum k) (exponentSum l) hp hq hpq
  rw [a_prime_power_split hq hoq] at hdp
  have hlt : primePart p k < primePart q l :=
    (Nat.le_of_dvd (remainingPart_pos hq l) (hc.dvd_mul_left.mp hdp)).trans_lt
      (remainingPart_lt_primePart hq hl)
  exact (hlt.not_ge (prime_power_divisor_le hp hop hk hq hdq)).elim

lemma twice_remaining_add_two_le_primePart {p k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hk : 2 ≤ k) : 2 * remainingPart p k + 2 ≤ primePart p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = 1
    · subst k
      have hp3 : 3 ≤ p := by
        have htwo := hp.two_le
        obtain ⟨t, ht⟩ := ho
        omega
      have h₁ := Nat.div_mul_cancel (two_dvd_succ_of_odd ho)
      have h₂ := Nat.div_mul_cancel (two_dvd_succ_of_odd (ho.pow : Odd (p ^ 2)))
      have heq : 4 * (((p + 1) / 2) * ((p ^ 2 + 1) / 2)) = (p + 1) * (p ^ 2 + 1) := by
        calc
          _ = ((p + 1) / 2 * 2) * ((p ^ 2 + 1) / 2 * 2) := by ring
          _ = _ := by rw [h₁, h₂]
      have hcalc := Nat.mul_le_mul_right (p ^ 2 + 2 * p + 5) hp3
      have hb : 2 * (((p + 1) / 2) * ((p ^ 2 + 1) / 2)) + 2 ≤ p ^ 3 := by
        nlinarith
      simpa [remainingPart, primePart, exponentSum, prod_range_succ, sum_range_succ, pow_add] using hb
    have hprev := ih (by omega)
    rw [remainingPart_succ, primePart_succ]
    have hpos := pow_pos hp.pos (k + 1)
    have hle : (p ^ (k + 1) + 1) / 2 ≤ p ^ (k + 1) := by omega
    calc
      _ ≤ (2 * remainingPart p k + 2) * p ^ (k + 1) := by
        have hleft := Nat.mul_le_mul_left (2 * remainingPart p k) hle
        have hright := Nat.mul_le_mul_left 2 hpos
        simpa only [Nat.add_mul, Nat.mul_assoc, Nat.mul_one] using Nat.add_le_add hleft hright
      _ ≤ _ := Nat.mul_le_mul_right _ hprev

lemma twice_triangular (n : ℕ) : 2 * T n = n * (n + 1) := by
  have hdiv : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with he | ho
    · exact dvd_mul_of_dvd_left he.two_dvd _
    · exact dvd_mul_of_dvd_right (two_dvd_succ_of_odd ho) _
  simpa [T, mul_comm (2 : ℕ)] using Nat.div_mul_cancel hdiv

/-- An odd prime raised to exponent at least two gives a nontriangular value of A275786. -/
theorem not_triangular_of_odd_prime_power {p k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hk : 2 ≤ k) (n : ℕ) : a (p ^ k) ≠ T n := by
  intro he
  have hprod : n * (n + 1) = primePart p k * (2 * remainingPart p k) := by
    rw [← twice_triangular, ← he, a_prime_power_split hp ho]
    ring
  have hnpos : 0 < n := by
    by_contra! hn
    have h := Nat.mul_pos (primePart_pos hp k)
      (Nat.mul_pos (by decide : 0 < 2) (remainingPart_pos hp k))
    rw [show n = 0 by omega, zero_mul] at hprod
    omega
  have hd : primePart p k ∣ n * (n + 1) := by
    rw [hprod]
    exact dvd_mul_right _ _
  have hsize : primePart p k ≤ n + 1 := by
    by_cases hpn : p ∣ n
    · have hpnext : ¬ p ∣ n + 1 := by
        intro h
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpn).mpr h)
      have hdn : primePart p k ∣ n :=
        (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right _ hpnext hd
      exact (Nat.le_of_dvd hnpos hdn).trans (Nat.le_succ _)
    · have hdn : primePart p k ∣ n + 1 :=
        (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_left _ hpn hd
      exact Nat.le_of_dvd (by omega) hdn
  have hnle : n ≤ 2 * remainingPart p k := by
    apply Nat.le_of_mul_le_mul_right _ (primePart_pos hp k)
    calc
      n * primePart p k ≤ n * (n + 1) := Nat.mul_le_mul_left n hsize
      _ = (2 * remainingPart p k) * primePart p k := hprod.trans (mul_comm _ _)
  have hstrict := twice_remaining_add_two_le_primePart hp ho hk
  omega

theorem a_prime_eq_triangular {p : ℕ} (hp : p.Prime) : a p = T p := by
  calc
    a p = a (p ^ 1) := by simp
    _ = ∏ j ∈ range (1 + 1), T (p ^ j) := Nat.prod_divisors_prime_pow hp
    _ = T p := by simp [prod_range_succ, T]

theorem no_collision_with_prime {p q k : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hk : 2 ≤ k) : a (p ^ k) ≠ a q := by
  rw [a_prime_eq_triangular hq]
  exact not_triangular_of_odd_prime_power hp ho hk q

/-- Distinct positive inputs comparable by divisibility cannot collide. -/
theorem strict_of_dvd {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hd : m ∣ n) :
    a m < a n := by
  have hn : 0 < n := hm.trans hmn
  have hsub : m.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn.ne' hd
  let extra := n.divisors \ m.divisors
  have hmem : n ∈ extra := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors_self n hn.ne', ?_⟩
    exact fun hnmem => hmn.not_ge (Nat.divisor_le hnmem)
  have hT {i d : ℕ} (hi : 0 < i) (hmem : d ∈ i.divisors) : 0 < T d := by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hmem) hi
    have hprod : 0 < d * (d + 1) := Nat.mul_pos hdpos (by omega)
    rw [← twice_triangular] at hprod
    omega
  have hapos : 0 < a m := Finset.prod_pos fun _ h => hT hm h
  have hextra : 0 < ∏ d ∈ extra, T d :=
    Finset.prod_pos fun _ h => hT hn (Finset.mem_sdiff.mp h).1
  have hTn : 1 < T n := by
    have hp : 6 ≤ n * (n + 1) :=
      Nat.mul_le_mul (by omega : 2 ≤ n) (by omega : 3 ≤ n + 1)
    rw [← twice_triangular n] at hp
    omega
  have hlt : 1 < ∏ d ∈ extra, T d :=
    hTn.trans_le (Nat.le_of_dvd hextra (Finset.dvd_prod_of_mem T hmem))
  have heq : a n = (∏ d ∈ extra, T d) * a m := (Finset.prod_sdiff hsub).symm
  rw [heq]
  exact lt_mul_of_one_lt_left hapos hlt

end TriangularDivisorProducts

namespace TriangularDivisorProducts

open Finset OMA.S_oeis_a275786

private def oddFactor (k : ℕ) : ℕ := 2 ^ (k + 1) + 1

private def oddProduct (k : ℕ) : ℕ := ∏ j ∈ range k, oddFactor j

private def twoPart (k : ℕ) : ℕ := 2 ^ (∑ j ∈ range k, j)

private def pairBound : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | k + 2 => pairBound k * oddFactor (k + 1)

lemma oddFactor_pos (k : ℕ) : 0 < oddFactor k := by
  simp [oddFactor]

lemma oddFactor_next_add_one (k : ℕ) : oddFactor (k + 1) + 1 = 2 * oddFactor k := by
  unfold oddFactor
  rw [pow_succ' (2 : ℕ) (k + 1)]
  omega

lemma oddFactor_le_next (k : ℕ) : oddFactor k ≤ oddFactor (k + 1) := by
  have h := oddFactor_next_add_one k
  have hp := oddFactor_pos k
  omega

lemma oddFactor_odd (k : ℕ) : Odd (oddFactor k) := by
  refine ⟨2 ^ k, ?_⟩
  simp [oddFactor, pow_succ', two_mul]

lemma two_pow_lt_oddFactor (k : ℕ) : 2 ^ k < oddFactor k := by
  rw [oddFactor, pow_succ']
  omega

lemma oddProduct_succ (k : ℕ) :
    oddProduct (k + 1) = oddProduct k * oddFactor k := by
  exact prod_range_succ _ _

lemma twoPart_succ (k : ℕ) :
    twoPart (k + 1) = twoPart k * 2 ^ k := by
  unfold twoPart
  rw [sum_range_succ, pow_add]

lemma a_two_succ (k : ℕ) :
    a (2 ^ (k + 1)) = a (2 ^ k) * (2 ^ k * oddFactor k) := by
  unfold a
  rw [Nat.prod_divisors_prime_pow Nat.prime_two, Nat.prod_divisors_prime_pow Nat.prime_two]
  rw [prod_range_succ]
  congr 1
  unfold T oddFactor
  rw [pow_succ' (2 : ℕ) k, mul_assoc]
  simp

lemma a_two_gap (k : ℕ) :
    a (2 ^ (k + 2)) = a (2 ^ k) * ((2 ^ k * oddFactor k) * (2 ^ (k + 1) * oddFactor (k + 1))) := by
  rw [a_two_succ, a_two_succ, mul_assoc]

lemma a_two_split (k : ℕ) : a (2 ^ k) = twoPart k * oddProduct k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [a_two_succ, twoPart_succ, oddProduct_succ, ih]
    ring

lemma oddProduct_odd (k : ℕ) : Odd (oddProduct k) := by
  induction k with
  | zero => decide
  | succ k ih => rw [oddProduct_succ]; exact ih.mul (oddFactor_odd k)

lemma twoPart_pos (k : ℕ) : 0 < twoPart k := pow_pos (by decide) _

lemma twoPart_le_oddProduct (k : ℕ) : twoPart k ≤ oddProduct k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [twoPart_succ, oddProduct_succ]
    exact Nat.mul_le_mul ih (two_pow_lt_oddFactor k).le

lemma twoPart_lt_oddProduct {k : ℕ} (hk : 0 < k) : twoPart k < oddProduct k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [twoPart_succ, oddProduct_succ]
  apply (Nat.mul_lt_mul_of_pos_left (two_pow_lt_oddFactor j) (twoPart_pos j)).trans_le
  exact Nat.mul_le_mul_right _ (twoPart_le_oddProduct j)

lemma not_dvd_both_adjacent {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hlo : p ∣ oddFactor k) (hhi : p ∣ oddFactor (k + 1)) : False := by
  have hd : p ∣ oddFactor (k + 1) + 1 := by
    rw [oddFactor_next_add_one]
    exact dvd_mul_of_dvd_right hlo _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hhi).mpr hd)

lemma exists_oddProduct_split {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ u v : ℕ, oddProduct k = u * v ∧ u ≤ pairBound k ∧ ¬p ∣ v := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1, 1, by decide, by decide, hp.not_dvd_one⟩
  | one => exact ⟨3, 1, by decide, by decide, hp.not_dvd_one⟩
  | more k ih _ =>
    obtain ⟨u, v, huv, hub, hv⟩ := ih
    have heq : oddProduct (k + 2) = u * v * oddFactor k * oddFactor (k + 1) := by
      rw [oddProduct_succ, oddProduct_succ, huv]
    by_cases hhi : p ∣ oddFactor (k + 1)
    · refine ⟨u * oddFactor (k + 1), v * oddFactor k, ?_, ?_, ?_⟩
      · rw [heq]; ring
      · exact Nat.mul_le_mul_right _ hub
      · intro hd
        exact not_dvd_both_adjacent hp k ((hp.dvd_mul.mp hd).resolve_left hv) hhi
    · refine ⟨u * oddFactor k, v * oddFactor (k + 1), ?_, ?_, ?_⟩
      · rw [heq]; ring
      · exact Nat.mul_le_mul hub (oddFactor_le_next k)
      · exact fun hd => hhi ((hp.dvd_mul.mp hd).resolve_left hv)

lemma odd_prime_power_divisor_le_bound {p k j : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (hd : p ^ j ∣ a (2 ^ k)) : p ^ j ≤ pairBound k := by
  rw [a_two_split] at hd
  have hc : (p ^ j).Coprime (twoPart k) :=
    Nat.coprime_pow_primes _ _ hp Nat.prime_two hne
  have hodd : p ^ j ∣ oddProduct k := hc.dvd_mul_left.mp hd
  obtain ⟨u, v, he, hb, hv⟩ := exists_oddProduct_split hp k
  rw [he] at hodd
  have hd' := (Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right j hv hodd
  have hpos : 0 < oddProduct k := by
    unfold oddProduct
    exact prod_pos fun i _ => oddFactor_pos i
  have hu : 0 < u := by rw [he] at hpos; exact Nat.pos_of_mul_pos_right hpos
  exact (Nat.le_of_dvd hu hd').trans hb

lemma pairBound_square_lt_step {k : ℕ} (ih : pairBound k ^ 2 < a (2 ^ k)) :
    pairBound (k + 2) ^ 2 < a (2 ^ (k + 2)) := by
  have hk1 : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hk2 : 2 ≤ (2 : ℕ) ^ (k + 1) := by rw [pow_succ']; omega
  have hu : oddFactor (k + 1) ≤ (2 ^ k * 2 ^ (k + 1)) * oddFactor k := by
    have hmul : 2 ≤ (2 : ℕ) ^ k * 2 ^ (k + 1) := Nat.mul_le_mul hk1 hk2
    calc
      _ ≤ 2 * oddFactor k := by have h := oddFactor_next_add_one k; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hmul
  have hu' : oddFactor (k + 1) ^ 2 ≤
      (2 ^ k * oddFactor k) * (2 ^ (k + 1) * oddFactor (k + 1)) := by
    calc
      _ ≤ ((2 ^ k * 2 ^ (k + 1)) * oddFactor k) * oddFactor (k + 1) := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hu
      _ = _ := by ring
  calc
    _ = pairBound k ^ 2 * oddFactor (k + 1) ^ 2 := by rw [pairBound, mul_pow]
    _ < a (2 ^ k) * oddFactor (k + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right ih (pow_pos (oddFactor_pos _) _)
    _ ≤ a (2 ^ k) * ((2 ^ k * oddFactor k) * (2 ^ (k + 1) * oddFactor (k + 1))) :=
      Nat.mul_le_mul_left _ hu'
    _ = _ := (a_two_gap k).symm

lemma pairBound_square_lt (k : ℕ) :
    pairBound (k + 2) ^ 2 < a (2 ^ (k + 2)) :=
  Nat.twoStepInduction (by decide) (by decide) (fun _ ih _ => pairBound_square_lt_step ih) k

/-- Every prime-power divisor of a(2^k), for k≥2, has square smaller than a(2^k). -/
theorem binary_prime_power_divisor_square_lt {p k j : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hd : p ^ j ∣ a (2 ^ k)) : (p ^ j) ^ 2 < a (2 ^ k) := by
  by_cases he : p = 2
  · subst p
    rw [a_two_split] at hd ⊢
    have hnot : ¬ 2 ∣ oddProduct k := fun hd =>
      (Nat.not_even_iff_odd.mpr (oddProduct_odd k)) (even_iff_two_dvd.mpr hd)
    have hle : (2 : ℕ) ^ j ≤ twoPart k :=
      Nat.le_of_dvd (twoPart_pos k)
        ((Nat.prime_iff.mp Nat.prime_two).pow_dvd_of_dvd_mul_right j hnot hd)
    apply (Nat.pow_le_pow_left hle 2).trans_lt
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (twoPart_lt_oddProduct (by omega)) (twoPart_pos k)
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i + 2 := ⟨k - 2, by omega⟩
  exact (Nat.pow_le_pow_left (odd_prime_power_divisor_le_bound hp he hd) 2).trans_lt
    (pairBound_square_lt i)

lemma binary_no_collision_odd_prime_power {p k l : ℕ} (hp : p.Prime) (ho : Odd p)
    (hk : 0 < k) (hl : 0 < l) : a (2 ^ k) ≠ a (p ^ l) := by
  intro he
  by_cases hk1 : k = 1
  · subst k
    by_cases hl1 : l = 1
    · subst l
      simp only [pow_one, a_prime_eq_triangular Nat.prime_two, a_prime_eq_triangular hp] at he
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        obtain ⟨i, hi⟩ := ho
        omega
      have hprod : 12 ≤ p * (p + 1) :=
        Nat.mul_le_mul (show 3 ≤ p from hp3) (show 4 ≤ p + 1 by omega)
      rw [← twice_triangular p, ← he] at hprod
      exact (by decide : ¬ 12 ≤ 2 * T 2) hprod
    exact no_collision_with_prime (k := l) hp ho Nat.prime_two (by omega) (by simpa using he.symm)
  have hd : p ^ exponentSum l ∣ a (2 ^ k) := by
    rw [he, a_prime_power_split hp ho]
    exact dvd_mul_right _ _
  have hsmall := binary_prime_power_divisor_square_lt (k := k) (j := exponentSum l) hp (by omega) hd
  have hlarge : a (p ^ l) < (p ^ exponentSum l) ^ 2 := by
    rw [a_prime_power_split hp ho, pow_two]
    exact Nat.mul_lt_mul_of_pos_left (remainingPart_lt_primePart hp hl) (primePart_pos hp l)
  exact (hsmall.trans (he ▸ hlarge)).false

/-- A275786 is injective on the set of positive powers of primes. -/
theorem prime_power_inputs_injective {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 0 < k) (hl : 0 < l) (he : a (p ^ k) = a (q ^ l)) : p = q ∧ k = l := by
  by_cases hp2 : p = 2
  · subst p
    by_cases hq2 : q = 2
    · subst q
      refine ⟨rfl, ?_⟩
      have hm : StrictMono (fun k : ℕ => a (2 ^ k)) := by
        intro i j hij
        exact strict_of_dvd (pow_pos (by decide) _)
          (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hij) (pow_dvd_pow _ hij.le)
      exact hm.injective he
    exact (binary_no_collision_odd_prime_power hq (hq.odd_of_ne_two hq2) hk hl he).elim
  by_cases hq2 : q = 2
  · subst q
    exact (binary_no_collision_odd_prime_power hp (hp.odd_of_ne_two hp2) hl hk he.symm).elim
  exact odd_prime_powers_injective hp hq (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2) hk hl he

end TriangularDivisorProducts

namespace OMA.R_oeis_a275786_R1

open OMA.S_oeis_a275786 TriangularDivisorProducts

/-- The remaining mixed case compares a prime power with a number
having at least two distinct prime divisors. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 < m → 1 < n → (∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p ^ k) → ¬(∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) →
    ¬m ∣ n → ¬n ∣ m → a m ≠ a n

/-- The case where both inputs have at least two distinct prime divisors. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 < m → 1 < n → ¬(∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p ^ k) → ¬(∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) →
    ¬m ∣ n → ¬n ∣ m → a m ≠ a n

theorem a275786_iff_remaining_cases :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n) ↔
      H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun m n hm hn _ _ hd _ he => hd ((h m n (by omega) (by omega) he) ▸ dvd_rfl),
      fun m n hm hn _ _ hd _ he => hd ((h m n (by omega) (by omega) he) ▸ dvd_rfl)⟩
  rintro ⟨hmix, hnon⟩ m n hm hn he
  by_contra hne
  have hmn : ¬m ∣ n := by
    intro hd
    exact (strict_of_dvd (by omega) ((Nat.le_of_dvd (by omega) hd).lt_of_ne hne) hd).ne he
  have hnm : ¬n ∣ m := by
    intro hd
    exact (strict_of_dvd (by omega) ((Nat.le_of_dvd (by omega) hd).lt_of_ne (Ne.symm hne)) hd).ne he.symm
  have hm' : 1 < m := by
    by_contra! h
    have heq : m = 1 := by omega
    exact hmn (by simp [heq])
  have hn' : 1 < n := by
    by_contra! h
    have heq : n = 1 := by omega
    exact hnm (by simp [heq])
  by_cases hmp : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p ^ k
  · by_cases hnp : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k
    · obtain ⟨p, k, hp, hk, rfl⟩ := hmp
      obtain ⟨q, l, hq, hl, rfl⟩ := hnp
      obtain ⟨rfl, rfl⟩ := prime_power_inputs_injective hp hq hk hl he
      exact hne rfl
    exact hmix m n hm' hn' hmp hnp hmn hnm he
  by_cases hnp : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k
  · exact hmix n m hn' hm' hnp hmp hnm hmn he.symm
  exact hnon m n hm' hn' hmp hnp hmn hnm he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275786.main := by
  intro h1 h2
  exact a275786_iff_remaining_cases.mpr ⟨h1, h2⟩

end OMA.R_oeis_a275786_R1
