import AlternatingRiseArithmetic

namespace CollatzResearch

def alternatingRiseCofactor (x periods : Nat) : Nat :=
  (x + 17) / (3 * 2 ^ (11 * periods + 2))

/-- Past the first block the known residue modulo nine removes exactly
one factor of three from the odd entry cofactor. -/
theorem alternating_rise_interior_cofactor {x periods y : Nat}
    (step : AlternatingRiseStep x periods y) (interior : (x + 17) % 9 = 3) :
    let u := alternatingRiseCofactor x periods
    u % 2 = 1 ∧ ¬3 ∣ u ∧ x + 17 = (3 * 2 ^ (11 * periods + 2)) * u ∧
      2 * (y + 17) + 3 = 3 * (3 ^ (7 * periods + 2) * u) := by
  obtain ⟨raw, odd, source, target⟩ := alternating_rise_step_exact_exponents step
  have triple : 3 ∣ x + 17 := by omega
  have ninth : ¬9 ∣ x + 17 := by omega
  rw [source] at triple
  have raw_dvd := ((show Nat.Coprime 3 2 by decide).pow_right (11 * periods + 2)).dvd_of_dvd_mul_left triple
  obtain ⟨u, form⟩ := raw_dvd
  have input : x + 17 = (3 * 2 ^ (11 * periods + 2)) * u := by rw [source, form]; ac_rfl
  have finish : 2 * (y + 17) + 3 = 3 * (3 ^ (7 * periods + 2) * u) := by rw [target, form]; ac_rfl
  have read : alternatingRiseCofactor x periods = u := by
    rw [alternatingRiseCofactor, input, Nat.mul_div_cancel_left _
      (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]
  have u_odd : u % 2 = 1 := by rw [form] at odd; omega
  have no_previous_three : ¬3 ∣ u := by
    rintro ⟨q, cofactor⟩
    apply ninth
    refine ⟨2 ^ (11 * periods + 2) * q, ?_⟩
    rw [input, cofactor, show (9 : Nat) = 3 * 3 by decide]
    ac_rfl
  change (alternatingRiseCofactor x periods) % 2 = 1 ∧ _
  rw [read]
  exact ⟨u_odd, no_previous_three, input, finish⟩

/-- Successive interior blocks determine consecutive positive integers
whose non-cofactor parts are powers of three and two. -/
theorem alternating_rise_consecutive_cofactor_equation {x y z p q : Nat}
    (left : AlternatingRiseStep x p y) (right : AlternatingRiseStep y q z) (interior : (x + 17) % 9 = 3) :
    let u := alternatingRiseCofactor x p
    let v := alternatingRiseCofactor y q
    3 ^ (7 * p + 2) * u = 2 ^ (11 * q + 3) * v + 1 ∧ Nat.Coprime u v := by
  let u := alternatingRiseCofactor x p
  let v := alternatingRiseCofactor y q
  have left_finish : 2 * (y + 17) + 3 = 3 * (3 ^ (7 * p + 2) * u) :=
    (alternating_rise_interior_cofactor left interior).2.2.2
  have right_entry : y + 17 = (3 * 2 ^ (11 * q + 2)) * v :=
    (alternating_rise_interior_cofactor right (alternating_rise_shifted_target_mod_nine left)).2.2.1
  have joint : 3 ^ (7 * p + 2) * u = 2 ^ (11 * q + 3) * v + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [← left_finish, right_entry, pow_succ (2 : Nat) (11 * q + 2)]
    ring
  refine ⟨joint, ?_⟩
  have ternary_dvd := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left u v) (3 ^ (7 * p + 2))
  have binary_dvd := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right u v) (2 ^ (11 * q + 3))
  have divides := Nat.dvd_sub ternary_dvd binary_dvd
  rw [joint, Nat.add_sub_cancel_left] at divides
  exact Nat.dvd_one.mp divides

private theorem odd_divisor_of_two_power_eq_one {d k : Nat} (odd : d % 2 = 1) (divides : d ∣ 2 ^ k) : d = 1 := by
  have coprime := ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right k)
  change d.gcd (2 ^ k) = 1 at coprime
  rwa [Nat.gcd_eq_left divides] at coprime

private theorem large_two_three_powers_not_consecutive {a b : Nat} (a_large : 3 ≤ a) (b_large : 2 ≤ b) :
    (3 : Nat) ^ a ≠ 2 ^ b + 1 := by
  intro equal
  have residue : Nat.ModEq 4 ((3 : Nat) ^ a) 1 := by
    rw [equal]
    have product : 4 ∣ (2 : Nat) ^ b := pow_dvd_pow 2 b_large
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr product).add_right 1
  have even : a % 2 = 0 := by
    by_contra! odd
    let k := a / 2
    have form : a = 2 * k + 1 := by dsimp only [k]; omega
    have other : Nat.ModEq 4 ((3 : Nat) ^ a) 3 := by
      rw [form, pow_add, pow_mul (3 : Nat) 2 k, pow_one]
      simpa only [one_pow, one_mul] using ((show Nat.ModEq 4 ((3 : Nat) ^ 2) 1 by decide).pow k).mul_right 3
    exact (by decide : ¬ Nat.ModEq 4 3 1) (other.symm.trans residue)
  let k := a / 2
  let v := (3 : Nat) ^ k
  have k_lower : 2 ≤ k := by change 2 ≤ a / 2; omega
  have small : 9 ≤ v := Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) k_lower
  have odd : v % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : Nat) by decide).pow)
  have square : v * v = (2 : Nat) ^ b + 1 := by
    dsimp only [v]
    rw [← pow_add, show k + k = a by dsimp only [k]; omega]
    exact equal
  have product : (v - 1) * (v + 1) = (2 : Nat) ^ b := by
    have split : v = (v - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have id : (v - 1) * (v + 1) + 1 = v * v := by
      calc
        _ = (v - 1) * ((v - 1) + 2) + 1 := by rw [show v + 1 = (v - 1) + 2 by omega]
        _ = ((v - 1) + 1) * ((v - 1) + 1) := by ring
        _ = _ := by rw [← split]
    exact Nat.add_right_cancel (id.trans square)
  have left : v / 2 ∣ (2 : Nat) ^ b := by
    rw [← product]
    exact Nat.dvd_mul_right_of_dvd ⟨2, by omega⟩ _
  have right : (v + 1) / 2 ∣ (2 : Nat) ^ b := by
    rw [← product]
    exact Nat.dvd_mul_left_of_dvd ⟨2, by omega⟩ _
  have parity : (v / 2) % 2 = 1 ∨ ((v + 1) / 2) % 2 = 1 := by omega
  rcases parity with l | r
  · have one := odd_divisor_of_two_power_eq_one l left
    omega
  · have one := odd_divisor_of_two_power_eq_one r right
    omega

theorem alternating_rise_consecutive_cofactors_not_both_one {x y z p q : Nat}
    (left : AlternatingRiseStep x p y) (right : AlternatingRiseStep y q z) (interior : (x + 17) % 9 = 3) :
    ¬(alternatingRiseCofactor x p = 1 ∧ alternatingRiseCofactor y q = 1) := by
  rintro ⟨first, second⟩
  obtain ⟨equation, _⟩ := alternating_rise_consecutive_cofactor_equation left right interior
  change (3 : Nat) ^ (7 * p + 2) * alternatingRiseCofactor x p =
    2 ^ (11 * q + 3) * alternatingRiseCofactor y q + 1 at equation
  rw [first, second, Nat.mul_one, Nat.mul_one] at equation
  obtain ⟨_, positive, _⟩ := left
  exact large_two_three_powers_not_consecutive (by omega) (by omega) equation

private theorem alternating_rise_path_end_mod_nine {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) (nonempty : schedule ≠ []) : (y + 17) % 9 = 3 := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @cons x middle y p rest step tail ih =>
    by_cases empty : rest = []
    · subst rest
      cases tail
      exact alternating_rise_shifted_target_mod_nine step
    · exact ih empty

theorem alternating_rise_path_add_length_le_target {x y : Nat} {schedule : List Nat}
    (path : AlternatingRisePath x schedule y) : x + schedule.length ≤ y := by
  induction path with
  | nil => simp
  | cons step _ ih =>
    have gain := alternating_rise_step_increases step
    simp only [List.length_cons]
    omega

def AlternatingPrimeSupport (primes : Finset Nat) (n : Nat) : Prop :=
  ∀ {p}, Nat.Prime p → p ∣ n → p ∈ primes

/-- The integer bound supplied by finiteness of the ordinary S-unit
equation for the finite set of allowed primes. -/
def SmoothNeighborUpperBound (primes : Finset Nat) (bound : Nat) : Prop :=
  ∀ {a b}, a = b + 1 → 0 < b → AlternatingPrimeSupport primes a → AlternatingPrimeSupport primes b → a ≤ bound

private theorem alternating_prime_support_mul_prime_power {primes : Finset Nat} {r n k : Nat}
    (r_prime : Nat.Prime r) (r_mem : r ∈ primes) (support : AlternatingPrimeSupport primes n) :
    AlternatingPrimeSupport primes (r ^ k * n) := by
  intro p prime divides
  rcases prime.dvd_mul.mp divides with power | divisor
  · have base := prime.dvd_of_dvd_pow power
    rcases (Nat.dvd_prime r_prime).mp base with one | same
    · exact (prime.ne_one one).elim
    · simpa only [same] using r_mem
  · exact support prime divisor

/-- With a bound on smooth consecutive integers, a long valid prefix
cannot end in two successive cofactors supported on the same finite set. -/
theorem alternating_rise_long_prefix_forces_new_prime {primes : Finset Nat} {bound x₀ x y z p q : Nat}
    {past : List Nat} (two : 2 ∈ primes) (three : 3 ∈ primes) (smooth_bound : SmoothNeighborUpperBound primes bound)
    (history : AlternatingRisePath x₀ past x) (nonempty : past ≠ []) (long : 3 * bound ≤ 2 * past.length)
    (left : AlternatingRiseStep x p y) (right : AlternatingRiseStep y q z) :
    ¬(AlternatingPrimeSupport primes (alternatingRiseCofactor x p) ∧
      AlternatingPrimeSupport primes (alternatingRiseCofactor y q)) := by
  rintro ⟨first, second⟩
  have interior := alternating_rise_path_end_mod_nine history nonempty
  obtain ⟨equation, _⟩ := alternating_rise_consecutive_cofactor_equation left right interior
  have later := alternating_rise_interior_cofactor right (alternating_rise_shifted_target_mod_nine left)
  let u := alternatingRiseCofactor x p
  let v := alternatingRiseCofactor y q
  have v_pos : 0 < v := by have h : v % 2 = 1 := later.1; omega
  have b_pos : 0 < (2 : Nat) ^ (11 * q + 3) * v := Nat.mul_pos (Nat.two_pow_pos _) v_pos
  have bound_pair := smooth_bound equation b_pos
    (alternating_prime_support_mul_prime_power (by decide : Nat.Prime 3) three first)
    (alternating_prime_support_mul_prime_power (by decide : Nat.Prime 2) two second)
  have size := alternating_rise_path_add_length_le_target history
  have growth := alternating_rise_step_increases left
  have target : 2 * (y + 17) + 3 = 3 * (3 ^ (7 * p + 2) * u) :=
    (alternating_rise_interior_cofactor left interior).2.2.2
  change (3 : Nat) ^ (7 * p + 2) * u ≤ bound at bound_pair
  omega

#print axioms alternating_rise_consecutive_cofactor_equation
#print axioms alternating_rise_consecutive_cofactors_not_both_one
#print axioms alternating_rise_long_prefix_forces_new_prime

end CollatzResearch
