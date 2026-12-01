import ElevenRiseScaledPartner
import TernaryRiseScalingWindow

namespace CollatzResearch

private theorem scaled_partner_floor_at_adaptive_window {a d n j c shift : Nat}
    (c_pos : 0 < c) (j_pos : 0 < j) (shift_le : shift ≤ 1)
    (shape : n = dyadicTernaryFloor a d + shift)
    (run : ElevenRiseRun n j) (integral : 2 ^ c ∣ ((elevenRise^[j]) n) + 5)
    (window :
      let z := (5 + shift) * 3 ^ d - (2 : Nat) ^ a % 3 ^ d
      4 * 2 ^ (3 * j + c) * 3 ^ d < 9 ^ j * z ∧
        9 ^ j * z ≤ 5 * 2 ^ (3 * j + c) * 3 ^ d) :
    2 * j ≤ d ∧
      0 < dyadicTernaryFloor (a - (3 * j + c)) (d - 2 * j) ∧
      elevenRiseScaledPartner c ((elevenRise^[j]) n) =
        dyadicTernaryFloor (a - (3 * j + c)) (d - 2 * j) := by
  let p := dyadicTernaryFloor a d
  let k := 3 * j + c
  let M := (2 : Nat) ^ k
  let W := (9 : Nat) ^ j
  let Q := (3 : Nat) ^ d
  let D := (3 : Nat) ^ (d - 2 * j)
  let A := (2 : Nat) ^ (a - k)
  let r := (2 : Nat) ^ a % 3 ^ d
  let z := (5 + shift) * Q - r
  obtain ⟨u, u_pos, form, partner⟩ := eleven_rise_scaled_partner_formula run integral
  have before : p + (5 + shift) = M * u := by
    rw [show M * u = n + 5 from form.symm, shape]
    change p + (5 + shift) = p + shift + 5
    omega
  have guard : 5 + shift < 2 ^ (k - 1) := by
    have k_large : 3 ≤ k - 1 := by dsimp only [k]; omega
    have eight : (8 : Nat) ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) k_large
    omega
  obtain ⟨clock, div, _, _⟩ := shifted_ternary_floor_exact_remainder_multiple
    (a := a) (d := d) (k := k) (c := 5 + shift) (by omega) (by dsimp only [k]; omega) guard ⟨u, before⟩
  have divides : M ∣ z := div
  obtain ⟨low, high⟩ : 4 * M * Q < W * z ∧ W * z ≤ 5 * M * Q := window
  have enough := adaptive_rise_window_forces_ternary_clock (Nat.two_pow_pos k) divides low high
  obtain ⟨v, z_eq⟩ := divides
  have v_low : 4 * Q < W * v := by
    rw [z_eq, show W * (M * v) = M * (W * v) by ac_rfl,
      show 4 * M * Q = M * (4 * Q) by ac_rfl] at low
    exact Nat.lt_of_mul_lt_mul_left low
  have v_high : W * v ≤ 5 * Q := by
    rw [z_eq, show W * (M * v) = M * (W * v) by ac_rfl,
      show 5 * M * Q = M * (5 * Q) by ac_rfl] at high
    exact Nat.le_of_mul_le_mul_left high (Nat.two_pow_pos k)
  have q_split : Q = W * D := by
    have W_three : W = 3 ^ (2 * j) := by dsimp only [W]; rw [pow_mul]; rfl
    rw [W_three]
    dsimp only [Q, D]
    rw [← pow_add, Nat.add_comm (2 * j), Nat.sub_add_cancel enough]
  have distance_low : 4 * D < v := by
    rw [q_split, show 4 * (W * D) = W * (4 * D) by ac_rfl] at v_low
    exact Nat.lt_of_mul_lt_mul_left v_low
  have distance_high : v ≤ 5 * D := by
    rw [q_split, show 5 * (W * D) = W * (5 * D) by ac_rfl] at v_high
    exact Nat.le_of_mul_le_mul_left v_high (Nat.pow_pos (by decide : 0 < (9 : Nat)))
  have euclid : Q * p + r = (2 : Nat) ^ a := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  have remain : r < Q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have q_le : Q ≤ (5 + shift) * Q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q (by omega : 1 ≤ 5 + shift)
  have total : Q * (p + (5 + shift)) = 2 ^ a + z := by
    rw [← euclid, Nat.mul_add, Nat.mul_comm Q (5 + shift)]
    change Q * p + (5 + shift) * Q = Q * p + r + ((5 + shift) * Q - r)
    omega
  have power : (2 : Nat) ^ a = M * A := by
    dsimp only [M, A]
    rw [← pow_add, Nat.add_sub_of_le clock]
  have shifted : M * (Q * u) = M * (A + v) := by
    calc
      _ = Q * (M * u) := by ac_rfl
      _ = Q * (p + (5 + shift)) := by rw [← before]
      _ = 2 ^ a + z := total
      _ = _ := by rw [power, z_eq, Nat.mul_add]
  have centered : (W * u) * D = A + v := by
    have after := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) shifted
    rw [q_split, show W * D * u = W * u * D by ac_rfl] at after
    exact after
  have W_large : 9 ≤ W := Nat.pow_le_pow_right (by decide : 0 < (9 : Nat)) j_pos
  have large : 9 ≤ W * u := W_large.trans (Nat.le_mul_of_pos_right _ u_pos)
  have eq : dyadicTernaryFloor (a - k) (d - 2 * j) = W * u - 5 :=
    floor_below_nearby_multiple centered (by omega) distance_low distance_high
  exact ⟨enough, eq.symm ▸ (by omega : 0 < W * u - 5), partner.trans eq.symm⟩

/-- Every integral scaled partner at the end of a long enough run
converges, even when its orbit has not joined the main orbit. -/
theorem integrally_scaled_partner_true_after_long_rise (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d n length c shift : Nat} (c_pos : 0 < c) (long : 6 * c ≤ length) (shift_le : shift ≤ 1)
    (shape : n = dyadicTernaryFloor a d + shift) (run : ElevenRiseRun n length)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    label (elevenRiseScaledPartner c ((elevenRise^[length]) n)) = true := by
  let Q := (3 : Nat) ^ d
  let r := (2 : Nat) ^ a % 3 ^ d
  let z := (5 + shift) * Q - r
  have Q_pos : 0 < Q := Nat.pow_pos (by decide)
  have remainder : r < Q := Nat.mod_lt _ Q_pos
  have lower : 4 * Q < z := by
    have bound : 5 * Q ≤ (5 + shift) * Q := Nat.mul_le_mul_right Q (by omega)
    change 4 * Q < (5 + shift) * Q - r
    omega
  have upper : z ≤ 6 * Q := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right Q (by omega))
  obtain ⟨j, j_pos, short, lo, hi⟩ := exists_adaptive_rise_scaling_window c_pos Q_pos lower upper
  have at_prefix : j ≤ length := short.trans long
  have head : ElevenRiseRun n j := fun i h => run i (h.trans_le at_prefix)
  have carried := eleven_rise_scaled_partner_at_prefix label halve odd_step at_prefix run integral
  obtain ⟨enough, pos, eq⟩ := scaled_partner_floor_at_adaptive_window
    c_pos j_pos shift_le shape head carried.2 ⟨lo, hi⟩
  rw [carried.1, eq]
  exact smaller (d - 2 * j) (by omega) (a - (3 * j + c)) pos

/-- At the first exit, integrality limits the available positive binary
scalings to three places, so eighteen rises suffice for all of them. -/
theorem integral_partner_true_at_first_rise_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {a d n length c shift : Nat} (c_pos : 0 < c) (long : 18 ≤ length) (shift_le : shift ≤ 1)
    (shape : n = dyadicTernaryFloor a d + shift) (run : ElevenRiseRun n length)
    (exit : ((elevenRise^[length]) n) % 16 ≠ 11)
    (integral : 2 ^ c ∣ ((elevenRise^[length]) n) + 5)
    (smaller : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → label (dyadicTernaryFloor b e) = true) :
    label (elevenRiseScaledPartner c ((elevenRise^[length]) n)) = true := by
  have small : c ≤ 3 := by
    by_contra! large
    have mult : 16 ∣ ((elevenRise^[length]) n) + 5 := (Nat.pow_dvd_pow 2 large).trans integral
    have zero := Nat.mod_eq_zero_of_dvd mult
    omega
  exact integrally_scaled_partner_true_after_long_rise label halve odd_step c_pos (by omega)
    shift_le shape run integral smaller

#print axioms integrally_scaled_partner_true_after_long_rise
#print axioms integral_partner_true_at_first_rise_exit

end CollatzResearch
