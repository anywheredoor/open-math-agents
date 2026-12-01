import ClimbDropObstruction

namespace CollatzResearch

/-- The signed shortcut acting on the numerator of a fraction with odd denominator `q`. -/
def scaledShortcut (q a : Int) : Int :=
  if a % 2 = 0 then a / 2 else (3 * a + q) / 2

private theorem half_mul_of_even {a : Int} (even : a % 2 = 0) (r : Int) :
    (r * a) / 2 = r * (a / 2) := by
  have eq : a = 2 * (a / 2) := by omega
  have product : r * a = 2 * (r * (a / 2)) := by
    calc
      _ = r * (2 * (a / 2)) := congrArg (r * ·) eq
      _ = _ := by ring
  rw [product]
  omega

private theorem scaledShortcut_mul {q r : Int} (q_odd : q % 2 = 1) (r_odd : r % 2 = 1)
    (a : Int) : scaledShortcut (r * q) (r * a) = r * scaledShortcut q a := by
  have parity : (r * a) % 2 = a % 2 := by
    rw [Int.mul_emod, r_odd, one_mul, Int.emod_emod]
  by_cases even : a % 2 = 0
  · simpa only [scaledShortcut, parity, if_pos even] using half_mul_of_even even r
  · simp only [scaledShortcut, parity, if_neg even]
    rw [show 3 * (r * a) + r * q = r * (3 * a + q) by ring]
    exact half_mul_of_even (by omega) r

/-- A common odd factor in the numerator and denominator is preserved
along the whole scaled orbit. -/
theorem iterate_scaledShortcut_mul {q r : Int} (q_odd : q % 2 = 1) (r_odd : r % 2 = 1)
    (t : Nat) (a : Int) : (scaledShortcut (r * q))^[t] (r * a) = r * (scaledShortcut q)^[t] a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, scaledShortcut_mul q_odd r_odd]

private theorem scaledShortcut_nat (n : Nat) : scaledShortcut 1 (n : Int) = (shortcut n : Int) := by
  have mod_two : (↑n : Int) % 2 = ↑(n % 2) := (Int.natCast_mod n 2).symm
  by_cases even : n % 2 = 0
  · simp only [scaledShortcut, shortcut, mod_two, even, Int.natCast_zero, if_true]
    norm_cast
  · have odd : (n : Int) % 2 ≠ 0 := by rw [mod_two]; exact_mod_cast even
    simp only [scaledShortcut, shortcut, if_neg even, if_neg odd]
    norm_cast

theorem iterate_scaled_nat {q : Int} (odd : q % 2 = 1) (j n : Nat) :
    (scaledShortcut q)^[j] (q * (n : Int)) = q * ((shortcut^[j]) n : Int) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simpa only [mul_one, scaledShortcut_nat] using
      (scaledShortcut_mul (q := 1) (by decide) odd ((shortcut^[j]) n : Int))

private theorem scaled_shadow_step {q a b : Int} {k : Nat} (odd : q % 2 = 1)
    (close : (2 : Int) ^ (k + 1) ∣ a - b) : (2 : Int) ^ k ∣ scaledShortcut q a - scaledShortcut q b := by
  obtain ⟨s, eq⟩ := close
  rw [pow_succ', mul_assoc] at eq
  have parity : a % 2 = b % 2 := by omega
  by_cases even : a % 2 = 0
  · refine ⟨s, ?_⟩
    simp only [scaledShortcut, ← parity, if_pos even]
    omega
  · refine ⟨3 * s, ?_⟩
    rw [show (2 : Int) ^ k * (3 * s) = 3 * ((2 : Int) ^ k * s) by ring]
    simp only [scaledShortcut, ← parity, if_neg even]
    omega

theorem scaled_shadow {q a b : Int} {i l : Nat} (odd : q % 2 = 1)
    (close : (2 : Int) ^ (i + l) ∣ a - b) :
    (2 : Int) ^ l ∣ (scaledShortcut q)^[i] a - (scaledShortcut q)^[i] b := by
  induction i generalizing a b with
  | zero => simpa only [Nat.zero_add, Function.iterate_zero_apply] using close
  | succ i ih =>
    rw [Nat.succ_add] at close
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (scaled_shadow_step odd close)

theorem scaled_iterate_bounds {q a B : Int} (pos : 0 < q) (q_le : q ≤ B)
    (lower : -B ≤ a) (upper : a ≤ B) (j : Nat) :
    -((2 : Int) ^ j * B) ≤ (scaledShortcut q)^[j] a ∧
      (scaledShortcut q)^[j] a ≤ (2 : Int) ^ j * B := by
  induction j generalizing a B with
  | zero => simpa only [pow_zero, one_mul, Function.iterate_zero_apply] using And.intro lower upper
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    apply ih (by omega)
    · unfold scaledShortcut
      split <;> omega
    · unfold scaledShortcut
      split <;> omega

abbrev missesTenCycle (q a : Int) : Prop :=
  a ≠ q * (-10) ∧ a ≠ q * (-5) ∧ a ≠ q * (-7)

private theorem scaled_ten_cycle {q : Int} (odd : q % 2 = 1) (i : Nat) :
    let a := (scaledShortcut q)^[i] (q * (-10))
    a = q * (-10) ∨ a = q * (-5) ∨ a = q * (-7) := by
  have step (z : Int) : scaledShortcut q (q * z) = q * scaledShortcut 1 z := by
    simpa only [mul_one] using scaledShortcut_mul (q := 1) (by decide) odd z
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h
    · exact Or.inr (Or.inl (by rw [h, step]; rfl))
    · exact Or.inr (Or.inr (by rw [h, step]; rfl))
    · exact Or.inl (by rw [h, step]; rfl)

/-- Transfer a bounded signed separation to positive starts. `B` bounds the
signed numerators before following the candidate arm, while the first arm
stays on the three-cycle throughout. -/
theorem scaled_crest_separation {q a B : Int} {x y i j l : Nat}
    (pos : 0 < q) (odd : q % 2 = 1) (size : 10 * q ≤ B) (lower : -B ≤ a) (upper : a ≤ B)
    (left : (2 : Int) ^ (i + l) ∣ (x : Int) + 10)
    (right : (2 : Int) ^ (j + l) ∣ q * (y : Int) - a)
    (precision : B + (2 : Int) ^ j * B < (2 : Int) ^ l)
    (separate : missesTenCycle q ((scaledShortcut q)^[j] a)) :
    (shortcut^[i]) x ≠ (shortcut^[j]) y := by
  have scaled_left : (2 : Int) ^ (i + l) ∣ q * (x : Int) - q * (-10) := by
    rw [← mul_sub, sub_neg_eq_add]
    exact dvd_mul_of_dvd_right left q
  have low_left := scaled_shadow odd scaled_left
  have low_right := scaled_shadow odd right
  rw [iterate_scaled_nat odd] at low_left low_right
  intro meet
  rw [meet] at low_left
  have gap := Int.dvd_sub low_left low_right
  let s := (scaledShortcut q)^[i] (q * (-10))
  let t := (scaledShortcut q)^[j] a
  have divides : (2 : Int) ^ l ∣ t - s := by
    let yj := q * ((shortcut^[j]) y : Int)
    change (2 : Int) ^ l ∣ (yj - s) - (yj - t) at gap
    rwa [show (yj - s) - (yj - t) = t - s by ring] at gap
  have ts := scaled_ten_cycle odd i
  change s = q * (-10) ∨ s = q * (-5) ∨ s = q * (-7) at ts
  have s_bound : -B ≤ s ∧ s ≤ B := by omega
  have t_bound := scaled_iterate_bounds pos (by omega : q ≤ B) lower upper j
  change -((2 : Int) ^ j * B) ≤ t ∧ t ≤ (2 : Int) ^ j * B at t_bound
  have equal : t - s = 0 := by
    by_cases nonnegative : 0 ≤ t - s
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt nonnegative (by omega) divides
    · have opposite : (2 : Int) ^ l ∣ s - t := by simpa only [neg_sub] using Int.dvd_neg.mpr divides
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) opposite
      omega
  have different : t ≠ s := by
    rcases ts with h | h | h
    · exact h.symm ▸ separate.1
    · exact h.symm ▸ separate.2.1
    · exact h.symm ▸ separate.2.2
  exact different (by omega)

abbrev inSmallRegion (q a : Int) : Prop := -q ≤ a ∨ a = -2 * q ∨ a = -4 * q

private theorem small_region_step {q a : Int} (pos : 0 < q) (h : inSmallRegion q a) :
    inSmallRegion q (scaledShortcut q a) := by
  unfold inSmallRegion at h ⊢
  rcases h with high | two | four
  · exact Or.inl (by unfold scaledShortcut; split <;> omega)
  · exact Or.inl (by rw [two]; unfold scaledShortcut; simp only [if_pos (by omega : (-2 * q) % 2 = 0)]; omega)
  · refine Or.inr (Or.inl ?_)
    rw [four]
    simp only [scaledShortcut, if_pos (by omega : (-4 * q) % 2 = 0)]
    omega

theorem small_region_misses {q a : Int} (pos : 0 < q) (h : inSmallRegion q a) (j : Nat) :
    missesTenCycle q ((scaledShortcut q)^[j] a) := by
  have stay : inSmallRegion q ((scaledShortcut q)^[j] a) := by
    induction j with
    | zero => exact h
    | succ j ih => rw [Function.iterate_succ_apply']; exact small_region_step pos ih
  unfold inSmallRegion at stay
  unfold missesTenCycle
  omega

theorem seven_unit_misses {q a : Int} (odd : q % 2 = 1) (seven : q % 7 = 0)
    (unit : a % 7 ≠ 0) (j : Nat) : missesTenCycle q ((scaledShortcut q)^[j] a) := by
  have step {b : Int} (u : b % 7 ≠ 0) : scaledShortcut q b % 7 ≠ 0 := by
    unfold scaledShortcut
    split <;> omega
  have stay : ((scaledShortcut q)^[j] a) % 7 ≠ 0 := by
    induction j with
    | zero => exact unit
    | succ j ih => rw [Function.iterate_succ_apply']; exact step ih
  unfold missesTenCycle
  omega

private theorem misses_until_small_region {q a : Int} {r : Nat} (pos : 0 < q)
    (early : ∀ j : Fin r, missesTenCycle q ((scaledShortcut q)^[j.val] a))
    (after : inSmallRegion q ((scaledShortcut q)^[r] a)) (j : Nat) :
    missesTenCycle q ((scaledShortcut q)^[j] a) := by
  by_cases before : j < r
  · exact early ⟨j, before⟩
  · rw [show j = (j - r) + r by omega, Function.iterate_add_apply]
    exact small_region_misses pos after (j - r)

theorem reduced_candidate_misses (b a : Nat) (a_odd : a % 2 = 1)
    (size : a < 2 ^ (b + 2)) (j : Nat) :
    missesTenCycle (3 ^ b) ((scaledShortcut (3 ^ b))^[j] (-(3 ^ b) - (a : Int))) := by
  have q_pos : (0 : Int) < 3 ^ b := by exact_mod_cast Nat.pow_pos (by decide : (0 : Nat) < 3) (n := b)
  have q_odd : ((3 : Int) ^ b) % 2 = 1 := Int.odd_iff.mp ((show Odd (3 : Int) by decide).pow)
  have a_pos : (0 : Int) < a := by omega
  have odd_int : (a : Int) % 2 = 1 := by exact_mod_cast a_odd
  by_cases moderate : a ≤ 3 ^ b
  · have small : (a : Int) ≤ 3 ^ b := by exact_mod_cast moderate
    cases j with
    | zero => rw [Function.iterate_zero_apply]; unfold missesTenCycle; omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      apply small_region_misses q_pos (Or.inl ?_)
      simp only [scaledShortcut, if_pos (by omega : (-(3 ^ b) - (a : Int)) % 2 = 0)]
      omega
  · have small_b : b < 4 := by
      by_contra large
      have split_b : b = (b - 4) + 4 := by omega
      have comparison : 2 ^ (b + 2) ≤ (3 : Nat) ^ b := by
        calc
          _ = 2 ^ (b - 4) * 2 ^ 6 := by rw [show b + 2 = (b - 4) + 6 by omega, pow_add]
          _ ≤ 3 ^ (b - 4) * 3 ^ 4 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) (b - 4)) (by decide)
          _ = _ := by rw [← pow_add, ← split_b]
      omega
    have cases : (b = 0 ∧ a = 3) ∨ (b = 1 ∧ a = 5) ∨ (b = 1 ∧ a = 7) ∨
        (b = 2 ∧ a = 11) ∨ (b = 2 ∧ a = 13) ∨ (b = 2 ∧ a = 15) ∨
        (b = 3 ∧ a = 29) ∨ (b = 3 ∧ a = 31) := by
      have b_values : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases b_values with rfl | rfl | rfl | rfl <;> norm_num at size moderate <;> omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals exact misses_until_small_region (r := 3) (by decide) (by decide) (by decide) j

theorem scale_misses_ten_cycle {q r a : Int} (q_odd : q % 2 = 1) (r_odd : r % 2 = 1)
    (r_pos : 0 < r) (j : Nat) (h : missesTenCycle q ((scaledShortcut q)^[j] a)) :
    missesTenCycle (r * q) ((scaledShortcut (r * q))^[j] (r * a)) := by
  have iter : (scaledShortcut (r * q))^[j] (r * a) = r * (scaledShortcut q)^[j] a := by
    clear h
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact scaledShortcut_mul q_odd r_odd _
  rw [iter]
  unfold missesTenCycle at h ⊢
  simp only [mul_assoc]
  exact ⟨fun eq => h.1 (mul_left_cancel₀ (ne_of_gt r_pos) eq),
    fun eq => h.2.1 (mul_left_cancel₀ (ne_of_gt r_pos) eq),
    fun eq => h.2.2 (mul_left_cancel₀ (ne_of_gt r_pos) eq)⟩

end CollatzResearch

#print axioms CollatzResearch.scaled_crest_separation
#print axioms CollatzResearch.reduced_candidate_misses
