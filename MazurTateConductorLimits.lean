import Mathlib

/-! Passing the finite Mazur–Tate norm relations to common additive Fourier
limits over mixed conductors recovers the full weight-two Euler recurrence. -/

namespace BSD.MazurTateConductorLimits

open Filter ZMod AddChar
open scoped Topology

/-- At squarefree level the complementary divisor is invertible modulo
every cusp denominator, including denominators with bad prime factors. -/
theorem exact_divisor_chart_exists (N M a : ℕ) (hN : Squarefree N) (hM : M ≠ 0)
    (ha : a.Coprime M) :
    let Q := N / Nat.gcd N M
    ∃ A c : ℤ, (Q : ℤ) * a * c - A * M = 1 ∧ N ∣ Q * M := by
  let Q := N / Nat.gcd N M
  change ∃ A c : ℤ, (Q : ℤ) * a * c - A * M = 1 ∧ N ∣ Q * M
  have hQ : Q.Coprime M := Nat.coprime_div_gcd_of_squarefree hN hM
  have hQa : (Q * a).Coprime M := hQ.mul_left ha
  obtain ⟨c, b, hbez⟩ := hQa.isCoprime
  refine ⟨-b, c, ?_, ?_⟩
  · push_cast at hbez
    linear_combination hbez
  · have hd : Q * Nat.gcd N M = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N M)
    exact hd ▸ Nat.mul_dvd_mul_left Q (Nat.gcd_dvd_right N M)

/-- For a full fiber of a prime-power transfer, the additive weight averages
to zero unless its frequency descends to the lower modulus. -/
theorem transfer_character_sum (p : ℕ) [NeZero p] (k : ℤ) :
    (∑ j : ZMod p, stdAddChar ((k : ZMod p) * j)) =
      if (p : ℤ) ∣ k then (p : ℂ) else 0 := by
  by_cases h : (p : ℤ) ∣ k
  · have hzero : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr h
    simp [h, hzero, ZMod.card]
  · have hn : (k : ZMod p) ≠ 0 := fun hz => h ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hz)
    rw [if_neg h]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p hn)

/-- Applying the norm relation at three consecutive powers of `p` gives
the Euler recurrence if all three sets of coefficients have the same limit.
The two lower powers are both positive, so the transfers use full fibers. -/
theorem euler_recurrence_of_common_limits {p : ℕ} {a δ : ℂ}
    {B : ℕ → ℂ} {low middle high : ℕ → ℕ → ℂ}
    (hLow : ∀ r, Tendsto (fun n => low n r) atTop (𝓝 (B r)))
    (hMiddle : ∀ r, Tendsto (fun n => middle n r) atTop (𝓝 (B r)))
    (hHigh : ∀ r, Tendsto (fun n => high n r) atTop (𝓝 (B r)))
    (hnorm : ∀ n r, (p : ℂ) * high n (p * r) = a * middle n r -
      δ * (if p ∣ r then low n (r / p) else 0)) (r : ℕ) :
    (p : ℂ) * B (p * r) = a * B r - δ * (if p ∣ r then B (r / p) else 0) := by
  have hc : Tendsto (fun n => if p ∣ r then low n (r / p) else 0) atTop
      (𝓝 (if p ∣ r then B (r / p) else 0)) := by
    by_cases h : p ∣ r
    · simpa only [if_pos h] using hLow (r / p)
    · simpa only [if_neg h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have hleft := (hHigh (p * r)).const_mul (p : ℂ)
  have hright := ((hMiddle r).const_mul a).sub (hc.const_mul δ)
  apply tendsto_nhds_unique hleft
  convert hright using 1
  ext n
  exact hnorm n r

/-- The normalized Euler relations determine the positive additive
frequencies from the first one. This includes the bad-prime relations,
where the local indicator `δ` vanishes. -/
theorem euler_recurrence_unique {a δ B C : ℕ → ℂ} (h₁ : B 1 = C 1)
    (hB : ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r →
      (p : ℂ) * B (p * r) = a p * B r - δ p * (if p ∣ r then B (r / p) else 0))
    (hC : ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r →
      (p : ℂ) * C (p * r) = a p * C r - δ p * (if p ∣ r then C (r / p) else 0)) :
    ∀ n, 0 < n → B n = C n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n = 1
    · simpa only [h] using h₁
    have hp := Nat.minFac_prime h
    obtain ⟨r, hr⟩ := Nat.minFac_dvd n
    have hrpos : 0 < r := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hr
      exact hn.ne' hr
    have hlt : r < n := by
      rw [hr]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hrpos
    have hsmall := ih r hlt hrpos
    have hquot : (if n.minFac ∣ r then B (r / n.minFac) else 0) =
        (if n.minFac ∣ r then C (r / n.minFac) else 0) := by
      by_cases hd : n.minFac ∣ r
      · rw [if_pos hd, if_pos hd]
        apply ih _ ((Nat.div_le_self _ _).trans_lt hlt)
        exact Nat.div_pos (Nat.le_of_dvd hrpos hd) hp.pos
      · simp [hd]
    rw [hr]
    apply mul_left_cancel₀ (show (n.minFac : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [hB _ hp _ hrpos, hC _ hp _ hrpos, hsmall, hquot]

end BSD.MazurTateConductorLimits

#print axioms BSD.MazurTateConductorLimits.exact_divisor_chart_exists
#print axioms BSD.MazurTateConductorLimits.transfer_character_sum
#print axioms BSD.MazurTateConductorLimits.euler_recurrence_of_common_limits
#print axioms BSD.MazurTateConductorLimits.euler_recurrence_unique
