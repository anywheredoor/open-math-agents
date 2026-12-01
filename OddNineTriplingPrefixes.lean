import OddNineTriplingDescent

namespace CollatzResearch

theorem two_pow_mod_of_period {m period : Nat} (rem : (2 : Nat) ^ period ≡ 1 [MOD m]) (j : Nat) :
    (2 : Nat) ^ j % m = 2 ^ (j % period) % m := by
  let k := j / period
  have form : j = period * k + j % period := (Nat.mod_add_div j period).symm.trans (Nat.add_comm _ _)
  have residues := (rem.pow k).mul (Nat.ModEq.refl (2 ^ (j % period)))
  change (2 : Nat) ^ j ≡ 2 ^ (j % period) [MOD m]
  simpa only [← pow_mul, ← pow_add, ← form, one_pow, one_mul] using residues

theorem scaled_binary_prefix_coordinate {m c j K q u : Nat}
    (scale : m * q + c = (2 : Nat) ^ (j + K) * u)
    (guard : c < m + (2 : Nat) ^ j) (nonzero : c % m ≠ 0) :
    ∃ r < m, (2 ^ j * r) % m = c % m ∧ m * (q / (2 : Nat) ^ j) + r = 2 ^ K * u := by
  let d := (2 : Nat) ^ j
  let b := q % d
  let x := q / d
  have d_pos : 0 < d := Nat.two_pow_pos _
  have b_bound : b < d := Nat.mod_lt _ d_pos
  have division : b + d * x = q := Nat.mod_add_div q d
  have aligned : d * (m * x) + (m * b + c) = d * (2 ^ K * u) := calc
    _ = m * (b + d * x) + c := by ring
    _ = _ := by rw [division, scale, pow_add, Nat.mul_assoc]
  have multiple : d ∣ m * b + c := by
    have cut := Nat.dvd_sub (dvd_mul_right d (2 ^ K * u)) (dvd_mul_right d (m * x))
    rwa [← aligned, Nat.add_sub_cancel_left] at cut
  obtain ⟨r, value⟩ := multiple
  have upper : d * r < d * (m + 1) := by
    rw [← value, Nat.mul_add, Nat.mul_one, Nat.mul_comm d m]
    have sizes := Nat.mul_le_mul_left m (Nat.succ_le_of_lt b_bound)
    change m * (b + 1) ≤ m * d at sizes
    rw [Nat.mul_add, Nat.mul_one] at sizes
    change c < m + d at guard
    omega
  have r_le : r ≤ m := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left upper)
  have r_mod : (d * r) % m = c % m := by
    rw [← value, Nat.add_mod, Nat.mul_mod, Nat.mod_self]
    simp
  have r_ne : r ≠ m := by
    intro equal
    rw [equal] at r_mod
    exact nonzero (r_mod.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_left m d)))
  have join : m * x + r = 2 ^ K * u := by
    rw [value, ← Nat.mul_add] at aligned
    exact Nat.eq_of_mul_eq_mul_left d_pos aligned
  exact ⟨r, lt_of_le_of_ne r_le r_ne, r_mod, join⟩

private theorem odd_nine_tripling_prefix_coordinate {j K q u : Nat}
    (scale : 27 * q + 23 = (2 : Nat) ^ (j + K) * u) :
    (j % 18 = 0 → 27 * (q / (2 : Nat) ^ j) + 23 = 2 ^ K * u) ∧
      (j % 18 = 17 → 27 * (q / (2 : Nat) ^ j) + 19 = 2 ^ K * u) := by
  have guard : 23 < 27 + (2 : Nat) ^ j := (by decide : 23 < 27).trans_le (Nat.le_add_right _ _)
  obtain ⟨r, r_bound, r_mod, join⟩ := scaled_binary_prefix_coordinate scale guard (by decide)
  have d_mod := two_pow_mod_of_period (by decide : (2 : Nat) ^ 18 ≡ 1 [MOD 27]) j
  constructor
  · intro bits
    rw [bits, pow_zero] at d_mod
    rw [Nat.mul_mod, d_mod, Nat.mod_eq_of_lt r_bound] at r_mod
    have exact_r : r = 23 := by omega
    simpa only [exact_r] using join
  · intro bits
    rw [bits, show (2 : Nat) ^ 17 % 27 = 14 by decide] at d_mod
    rw [Nat.mul_mod, d_mod, Nat.mod_eq_of_lt r_bound] at r_mod
    have exact_r : r = 19 := by omega
    simpa only [exact_r] using join

private theorem odd_nine_tripling_prefix_to_core (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {x v : Nat}
    (coordinate : 27 * x + 23 = 16 * v) : label x = label v := by
  have start : x = 16 * (x / 16) + 11 := by omega
  have finish : v = 27 * (x / 16) + 20 := by omega
  rw [start, finish]
  exact checkedPath_sound label halve odd_step (start := (16, 11)) (finish := (27, 20))
    (word := [.odd, .odd, .half, .odd]) (by decide) (x / 16)

private theorem odd_nine_tripling_other_prefix_to_core (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {x v : Nat}
    (coordinate : 27 * x + 19 = 8 * v) : label x = label v := by
  have start : x = 8 * (x / 8) + 7 := by omega
  have finish : v = 27 * (x / 8) + 26 := by omega
  rw [start, finish]
  exact checkedPath_sound label halve odd_step (start := (8, 7)) (finish := (27, 26))
    (word := [.odd, .odd, .odd]) (by decide) (x / 8)

/-- The cofactor in the five-modulo-eighty-one tripling descent has
two periodic families of prefixes with the same label as the core. -/
theorem odd_nine_tripling_prefix_labels (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q u H j : Nat}
    (scale : 27 * q + 23 = (2 : Nat) ^ (H + 6) * u) (room : j ≤ H + 2)
    (bits : j % 18 = 0 ∨ j % 18 = 17) : label (q / (2 : Nat) ^ j) = label u := by
  let K := H + 2 - j
  have factor : 27 * q + 23 = (2 : Nat) ^ (j + (K + 4)) * u := by
    rwa [show j + (K + 4) = H + 6 by omega]
  have halve_all (s : Nat) : label ((2 : Nat) ^ s * u) = label u := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ' (2 : Nat), Nat.mul_assoc, halve, ih]
  obtain ⟨first, other⟩ := odd_nine_tripling_prefix_coordinate factor
  rcases bits with zero | seventeen
  · have coordinate := first zero
    rw [Nat.add_comm K 4, pow_add, Nat.mul_assoc] at coordinate
    exact (odd_nine_tripling_prefix_to_core label halve odd_step coordinate).trans (halve_all K)
  · have coordinate := other seventeen
    rw [show K + 4 = 3 + (K + 1) by omega, pow_add, Nat.mul_assoc] at coordinate
    exact (odd_nine_tripling_other_prefix_to_core label halve odd_step coordinate).trans (halve_all (K + 1))

#print axioms odd_nine_tripling_prefix_labels

end CollatzResearch
