import ScaledShortcut

namespace CollatzResearch

private theorem candidate_signed_misses_of_seven_dvd {d p w : Nat} (odd : w % 2 = 1)
    (bound : w < 7 * 2 ^ d) (positive_offset : 0 < p → d = 0) (seven : w % 7 = 0) (j : Nat) :
    let q := 7 * (3 : Int) ^ d
    let a := (w : Int) * (3 : Int) ^ p
    missesTenCycle q ((scaledShortcut q)^[j] (-q - 9 * a)) := by
  dsimp only
  have p_zero : p = 0 := by
    by_contra hp
    have d_zero := positive_offset (Nat.pos_of_ne_zero hp)
    rw [d_zero] at bound
    norm_num at bound
    omega
  have d_pos : 0 < d := by
    by_contra hd
    have d_zero : d = 0 := by omega
    rw [d_zero] at bound
    norm_num at bound
    omega
  obtain ⟨a, ha⟩ : 7 ∣ w := by omega
  have odd_a : a % 2 = 1 := by rw [ha] at odd; omega
  have a_small : a < 2 ^ d := by rw [ha] at bound; omega
  have w_eq : (w : Int) = 7 * (a : Int) := by exact_mod_cast ha
  simp only [p_zero, pow_zero, mul_one, w_eq]
  by_cases one : d = 1
  · have a_one : a = 1 := by rw [one] at a_small; norm_num at a_small; omega
    subst d
    subst a
    have avoids := small_region_misses (by decide : (0 : Int) < 1)
      (a := -4) (by decide) j
    have lifted := scale_misses_ten_cycle (by decide : (1 : Int) % 2 = 1)
      (by decide : (21 : Int) % 2 = 1) (by decide : (0 : Int) < 21) j avoids
    exact lifted
  · let b := d - 2
    have d_eq : d = b + 2 := by dsimp [b]; omega
    have q_eq : 7 * (3 : Int) ^ d = 63 * ((3 : Int) ^ b) := by rw [d_eq, pow_add]; ring
    have seed_eq : -(63 * (3 : Int) ^ b) - 9 * (7 * (a : Int)) = 63 * (-(3 : Int) ^ b - a) := by ring
    rw [q_eq, seed_eq]
    have q_odd : ((3 : Int) ^ b) % 2 = 1 := Int.odd_iff.mp ((show Odd (3 : Int) by decide).pow)
    have a_bound : a < 2 ^ (b + 2) := by simpa only [← d_eq] using a_small
    exact scale_misses_ten_cycle q_odd (by decide) (by decide) j
      (reduced_candidate_misses b a odd_a a_bound j)

private theorem candidate_signed_misses_of_seven_unit {d p w : Nat}
    (seven : w % 7 ≠ 0) (j : Nat) :
    let q := 7 * (3 : Int) ^ d
    let a := (w : Int) * (3 : Int) ^ p
    missesTenCycle q ((scaledShortcut q)^[j] (-q - 9 * a)) := by
  dsimp only
  have q_odd : (7 * (3 : Int) ^ d) % 2 = 1 := Int.odd_iff.mp
      ((show Odd (7 : Int) by decide).mul ((show Odd (3 : Int) by decide).pow))
  have q_seven : (7 * (3 : Int) ^ d) % 7 = 0 := by omega
  have seven_prime : Nat.Prime 7 := by decide
  have pow_unit : ¬ 7 ∣ (3 : Nat) ^ p := fun divides => (by decide : ¬ 7 ∣ (3 : Nat))
    (seven_prime.dvd_of_dvd_pow divides)
  have product_unit : ¬ 7 ∣ (9 : Nat) * (w * 3 ^ p) := seven_prime.not_dvd_mul (by decide)
    (seven_prime.not_dvd_mul (by omega) pow_unit)
  have product_unit_int : ¬ (7 : Int) ∣ 9 * ((w : Int) * (3 : Int) ^ p) := by exact_mod_cast product_unit
  have unit : (-(7 * (3 : Int) ^ d) - 9 * ((w : Int) * (3 : Int) ^ p)) % 7 ≠ 0 := by
    intro zero
    apply product_unit_int
    have sum : (7 : Int) ∣ -(7 * (3 : Int) ^ d) - 9 * ((w : Int) * (3 : Int) ^ p) := by omega
    have left : (7 : Int) ∣ -(7 * (3 : Int) ^ d) := by omega
    have difference := Int.dvd_sub left sum
    rwa [show -(7 * (3 : Int) ^ d) - (-(7 * (3 : Int) ^ d) - 9 * ((w : Int) * (3 : Int) ^ p)) =
      9 * ((w : Int) * (3 : Int) ^ p) by ring] at difference
  exact seven_unit_misses q_odd q_seven unit j

private theorem candidate_signed_misses {d p w : Nat} (odd : w % 2 = 1)
    (bound : w < 7 * 2 ^ d) (positive_offset : 0 < p → d = 0) (j : Nat) :
    let q := 7 * (3 : Int) ^ d
    let a := (w : Int) * (3 : Int) ^ p
    missesTenCycle q ((scaledShortcut q)^[j] (-q - 9 * a)) := by
  dsimp only
  by_cases seven : w % 7 = 0
  · exact candidate_signed_misses_of_seven_dvd odd bound positive_offset seven j
  · exact candidate_signed_misses_of_seven_unit seven j

private theorem candidate_exponent_bounds {e f w : Nat} (w_pos : 0 < w)
    (smaller : 2 ^ f * w < 2 ^ e * 7) : w < 7 * 2 ^ (e - f) ∧ f - e ≤ 2 := by
  rcases le_total f e with shorter | longer
  · have cutting : 2 ^ e = 2 ^ f * 2 ^ (e - f) := by rw [← pow_add, Nat.add_sub_of_le shorter]
    have aligned : 2 ^ f * w < 2 ^ f * (7 * 2 ^ (e - f)) := by
      calc
        _ < 2 ^ e * 7 := smaller
        _ = _ := by rw [cutting]; ac_rfl
    exact ⟨Nat.lt_of_mul_lt_mul_left aligned, by omega⟩
  · have cutting : 2 ^ f = 2 ^ e * 2 ^ (f - e) := by rw [← pow_add, Nat.add_sub_of_le longer]
    have aligned : 2 ^ e * (2 ^ (f - e) * w) < 2 ^ e * 7 := by simpa only [cutting, Nat.mul_assoc] using smaller
    have product : 2 ^ (f - e) * w < 7 := Nat.lt_of_mul_lt_mul_left aligned
    have w_le : w ≤ 2 ^ (f - e) * w := by
      simpa only [one_mul] using Nat.mul_le_mul_right w
        (show 1 ≤ 2 ^ (f - e) from Nat.two_pow_pos _)
    have power_le : 2 ^ (f - e) ≤ 2 ^ (f - e) * w := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ (f - e)) (show 1 ≤ w from w_pos)
    have p_le : f - e ≤ 2 := by
      by_contra p_large
      have : 2 ^ 3 ≤ (2 : Nat) ^ (f - e) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨by simpa only [Nat.sub_eq_zero_of_le longer, pow_zero, mul_one] using (show w < 7 by omega), p_le⟩

private theorem power_buffer (J D j : Nat) (clock : j ≤ J) :
    let B := 600 * (3 : Int) ^ D
    B + (2 : Int) ^ j * B < (2 : Int) ^ (J + 2 * D + 12) := by
  let B := 600 * (3 : Nat) ^ D
  have bound : B ≤ 2 ^ (2 * D + 10) := by
    dsimp [B]
    rw [pow_add, pow_mul]
    calc
      _ ≤ 2 ^ 10 * 4 ^ D := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) D)
      _ = _ := by ac_rfl
  have buffer_nat : B + 2 ^ j * B < 2 ^ (J + 2 * D + 12) := by
    calc
      _ ≤ 2 ^ J * B + 2 ^ J * B := Nat.add_le_add
        (by simpa only [one_mul] using Nat.mul_le_mul_right B (show 1 ≤ 2 ^ J from Nat.two_pow_pos J))
        (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) clock))
      _ = 2 ^ (J + 1) * B := by rw [pow_succ]; ring
      _ ≤ 2 ^ (J + 1) * 2 ^ (2 * D + 10) := Nat.mul_le_mul_left _ bound
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  simpa only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using Int.ofNat_lt.mpr buffer_nat

/-- A bounded post-climb comparison with a smaller start of nearby odd-run
length fails on a sufficiently accurate lift of the signed three-cycle. -/
theorem seven_crest_separation {J D e f w i j : Nat} (e_ge : 2 ≤ e) (w_odd : w % 2 = 1)
    (close : 2 ^ (J + (J + 2 * D + 12)) ∣ 7 * 3 ^ (e - 2) + 1)
    (smaller : 2 ^ f * w < 2 ^ e * 7) (near : e - f ≤ D) (hi : i ≤ J) (hj : j ≤ J) :
    (shortcut^[i]) (3 ^ e * 7 - 1) ≠ (shortcut^[j]) (3 ^ f * w - 1) := by
  let d := e - f
  let p := f - e
  let q := 7 * (3 : Int) ^ d
  let a := (w : Int) * (3 : Int) ^ p
  let x := 3 ^ e * 7 - 1
  let y := 3 ^ f * w - 1
  let l := J + 2 * D + 12
  let B := 600 * (3 : Int) ^ D
  have w_pos : 0 < w := by omega
  obtain ⟨bound, p_le⟩ := candidate_exponent_bounds w_pos smaller
  have qa_pos : (0 : Int) < q ∧ 0 ≤ a := by
    dsimp [q, a]
    exact_mod_cast (show (0 : Nat) < 7 * 3 ^ d ∧ 0 ≤ w * 3 ^ p from
      ⟨Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), Nat.zero_le _⟩)
  have q_odd : q % 2 = 1 := Int.odd_iff.mp
    ((show Odd (7 : Int) by decide).mul ((show Odd (3 : Int) by decide).pow))
  have exp_eq : e + p = f + d := by dsimp [d, p]; omega
  have xx : (x : Int) + 1 = 3 ^ e * 7 := by
    have eq : x + 1 = 3 ^ e * 7 := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    exact_mod_cast eq
  have yy : (y : Int) + 1 = 3 ^ f * w := by
    have eq : y + 1 = 3 ^ f * w := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) w_pos)
    exact_mod_cast eq
  have relation : q * ((y : Int) + 1) = a * ((x : Int) + 1) := by
    rw [xx, yy]
    calc
      _ = 7 * w * (3 : Int) ^ (f + d) := by dsimp [q]; rw [pow_add]; ring
      _ = _ := by rw [← exp_eq, pow_add]; dsimp [a]; ring
  have source : (2 : Int) ^ (J + l) ∣ (x : Int) + 10 := by
    have core : (2 : Int) ^ (J + l) ∣ 7 * (3 : Int) ^ (e - 2) + 1 := by exact_mod_cast close
    have eq : (x : Int) + 10 = 9 * (7 * (3 : Int) ^ (e - 2) + 1) := by
      have pow_eq : (3 : Int) ^ e = 3 ^ (e - 2) * 9 := by
        calc
          _ = (3 : Int) ^ ((e - 2) + 2) := congrArg ((3 : Int) ^ ·) (by omega)
          _ = _ := by rw [pow_add]; rfl
      calc
        _ = (3 : Int) ^ e * 7 + 9 := by omega
        _ = _ := by rw [pow_eq]; ring
    rw [eq]
    exact dvd_mul_of_dvd_right core 9
  have candidate : (2 : Int) ^ (J + l) ∣ q * (y : Int) - (-q - 9 * a) := by
    rw [show q * (y : Int) - (-q - 9 * a) = q * ((y : Int) + 1) + 9 * a by ring, relation,
      show a * ((x : Int) + 1) + 9 * a = a * ((x : Int) + 10) by ring]
    exact dvd_mul_of_dvd_right source a
  have q_bound : q ≤ 7 * (3 : Int) ^ D := by
    dsimp [q]
    exact_mod_cast Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : (0 : Nat) < 3) near)
  have w_bound : w ≤ 7 * (3 : Nat) ^ D := (Nat.le_of_lt bound).trans
    (Nat.mul_le_mul_left 7 ((Nat.pow_le_pow_left (by decide : (2 : Nat) ≤ 3) d).trans
      (Nat.pow_le_pow_right (by decide) near)))
  have a_bound : a ≤ 63 * (3 : Int) ^ D := by
    dsimp [a]
    have prod : w * 3 ^ p ≤ (7 * 3 ^ D) * 9 := Nat.mul_le_mul w_bound
      (Nat.pow_le_pow_right (by decide : (0 : Nat) < 3) p_le)
    rw [show (7 * 3 ^ D) * 9 = 63 * (3 : Nat) ^ D by ring] at prod
    exact_mod_cast prod
  have separation := candidate_signed_misses (d := d) (p := p) w_odd bound (by dsimp [p, d]; omega) j
  exact scaled_crest_separation (B := B) qa_pos.1 q_odd
    (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
    ((pow_dvd_pow 2 (Nat.add_le_add_right hi l)).trans source)
    ((pow_dvd_pow 2 (Nat.add_le_add_right hj l)).trans candidate)
    (power_buffer J D j hj) separation

private theorem seven_climb_mod_1458 {t : Nat} (residue : t ≡ 55 [MOD 243]) :
    (2 ^ (2 * t + 2) * 7 - 1) % 1458 = 273 := by
  have t_rem : t % 243 = 55 := residue
  have exponent : t + 1 = 56 + 243 * (t / 243) := by omega
  have periodic : (4 : Nat) ^ (t + 1) ≡ 4 ^ 56 [MOD 729] := by
    rw [exponent, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      (((show (4 : Nat) ^ 243 ≡ 1 [MOD 729] by decide).pow (t / 243)).mul_left (4 ^ 56))
  let n := 2 ^ (2 * t + 2) * 7 - 1
  have shifted : (2 ^ (2 * t + 2) * 7 : Nat) % 729 = 274 := by
    rw [show 2 * t + 2 = 2 * (t + 1) by omega, pow_mul]
    exact (periodic.mul_right 7).trans (show (4 : Nat) ^ 56 * 7 ≡ 274 [MOD 729] by decide)
  have n_add : n + 1 = 2 ^ (2 * t + 2) * 7 := Nat.sub_add_cancel
    (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  have shifted_eq : n + 1 ≡ 273 + 1 [MOD 729] := by rw [n_add]; exact shifted
  have rem_729 : n ≡ 273 [MOD 729] := shifted_eq.add_right_cancel' 1
  have rem_2 : n ≡ 273 [MOD 2] := by
    change n % 2 = 1
    have eq := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 6)
    rw [seven_even_climb_mod_six t] at eq
    exact eq.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 729 2)).mp ⟨rem_729, rem_2⟩

/-- The smaller source on the 273 progression has six initial odd departures
and reaches the first shortcut of the original start after ten steps. -/
theorem smaller_273_meets_after_ten (t : Nat) :
    (shortcut^[10]) (1024 * t + 191) = shortcut (1458 * t + 273) := by
  have source : 1024 * t + 191 = 2 ^ 6 * (16 * t + 3) - 1 := by norm_num; omega
  have crest : 3 ^ 6 * (16 * t + 3) - 1 = 11664 * t + 2186 := by norm_num; omega
  have first : shortcut (11664 * t + 2186) = 5832 * t + 1093 := by
    simp only [shortcut, if_pos (by omega : (11664 * t + 2186) % 2 = 0)]
    omega
  have second : shortcut (5832 * t + 1093) = 8748 * t + 1640 := by
    simp only [shortcut, if_neg (by omega : (5832 * t + 1093) % 2 ≠ 0)]
    omega
  have third : shortcut (8748 * t + 1640) = 4374 * t + 820 := by
    simp only [shortcut, if_pos (by omega : (8748 * t + 1640) % 2 = 0)]
    omega
  have fourth : shortcut (4374 * t + 820) = 2187 * t + 410 := by
    simp only [shortcut, if_pos (by omega : (4374 * t + 820) % 2 = 0)]
    omega
  have original : shortcut (1458 * t + 273) = 2187 * t + 410 := by
    simp only [shortcut, if_neg (by omega : (1458 * t + 273) % 2 ≠ 0)]
    omega
  rw [show 10 = 4 + 6 by decide, Function.iterate_add_apply, source,
    all_odd_stretch (by omega : 0 < 16 * t + 3), crest, original]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, first, second, third, fourth]

/-- For arbitrarily long initial odd runs, the bounded comparison excludes
every smaller start whose own initial odd run is shorter by at most `D`,
including smaller starts with the same or a longer run. This occurs even
on the progression where an ordinary comparison with a different smaller
source is available. -/
theorem fixed_seven_nearby_crest_obstructions (H D A : Nat) :
    ∃ e, A ≤ e ∧ 2 ≤ e ∧ (2 ^ e * 7 - 1) % 6 = 3 ∧ (2 ^ e * 7 - 1) % 1458 = 273 ∧
      ∀ f w : Nat, w % 2 = 1 → 2 ^ f * w < 2 ^ e * 7 → e - f ≤ D →
        (∀ i ≤ H, ∀ j ≤ H, (shortcut^[i]) (3 ^ e * 7 - 1) ≠ (shortcut^[j]) (3 ^ f * w - 1)) ∧
        ∀ k ≤ H, ¬ ShortcutPath k (2 ^ e * 7 - 1) (2 ^ f * w - 1) := by
  let J := H + D + 2
  let L := J + (J + 2 * D + 12)
  obtain ⟨t, lower, residue, lifted⟩ := seven_nine_pow_close_mod_243 (L - 3) A 55
  let e := 2 * t + 2
  have e_ge : 2 ≤ e := by dsimp [e]; omega
  have close : 2 ^ L ∣ 7 * 3 ^ (e - 2) + 1 := by
    rw [show L - 3 + 3 = L by dsimp [L]; omega] at lifted
    rw [show e - 2 = 2 * t by dsimp [e]; omega, pow_mul]
    exact lifted
  refine ⟨e, by dsimp [e]; omega, e_ge, seven_even_climb_mod_six t, seven_climb_mod_1458 residue, ?_⟩
  intro f w odd smaller near
  have misses (i j : Nat) (hi : i ≤ J) (hj : j ≤ J) :
      (shortcut^[i]) (3 ^ e * 7 - 1) ≠ (shortcut^[j]) (3 ^ f * w - 1) :=
    seven_crest_separation e_ge odd close smaller near hi hj
  refine ⟨fun i hi j hj => misses i j (by dsimp [J]; omega) (by dsimp [J]; omega), ?_⟩
  intro k hk path
  obtain ⟨i, j, clocks, common⟩ := shortcut_path_common_future path
  have w_pos : 0 < w := by omega
  have f_le : f - e ≤ 2 := (candidate_exponent_bounds w_pos smaller).2
  let s := max e f
  have left_pad : s - e = f - e := by dsimp [s]; omega
  have right_pad : s - f = e - f := by dsimp [s]; omega
  have left_clock : s + i = (i + (f - e)) + e := by
    have le : e ≤ s := Nat.le_max_left e f
    omega
  have right_clock : s + j = (j + (e - f)) + f := by
    have le : f ≤ s := Nat.le_max_right e f
    omega
  have from_crest (a b v : Nat) (positive : 0 < v) :
      (shortcut^[a + b]) (2 ^ b * v - 1) = (shortcut^[a]) (3 ^ b * v - 1) := by
    rw [Function.iterate_add_apply, all_odd_stretch positive]
  have common_later := congrArg (shortcut^[s]) common
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, left_clock, right_clock,
    from_crest (i + (f - e)) e 7 (by decide), from_crest (j + (e - f)) f w w_pos] at common_later
  exact misses _ _ (by dsimp [J]; omega) (by dsimp [J]; omega) common_later

end CollatzResearch

#print axioms CollatzResearch.candidate_signed_misses
#print axioms CollatzResearch.seven_crest_separation
#print axioms CollatzResearch.smaller_273_meets_after_ten
#print axioms CollatzResearch.fixed_seven_nearby_crest_obstructions
