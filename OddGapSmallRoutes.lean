import OddGapCutoff
import Mathlib.Tactic.Ring

namespace CollatzResearch

def smallRouteGap : DirectedLabelGap := ⟨18, 2, 3, 20⟩

def smallRouteCap (finish : AffineBranch) : AffineBranch := (finish.1, finish.2 - 1)

private theorem small_route_1427 :
    GapPathCertificate smallRouteGap (smallRouteCap (1320903770112, 428825640959))
      (3538944, 1148903) (1320903770112, 428825640959) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (3538944, 1148903))
      (finish := (75497472, 24509926)) "DDDDRID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (75497472, 24509926))
      (finish := (3623878656, 1176476384)) "DRODDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3623878656, 1176476384))
      (finish := (86973087744, 28235433149)) "RODDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (86973087744, 28235433149))
      (finish := (391378894848, 127059449176)) "OHHODDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (391378894848, 127059449176))
      (finish := (927712935936, 301177953596)) "DRIIIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (927712935936, 301177953596))
      (finish := (1174136684544, 381178347518)) "ROHOOHO" (by decide))
    ((GapPathCertificate.segment (start := (1174136684544, 381178347518))
      (finish := (1320903770112, 428825640959)) "HOO" (by decide))))))))

private theorem small_route_1019 :
    GapPathCertificate smallRouteGap (smallRouteCap (1320903770112, 1215207309311))
      (2654208, 2441823) (1320903770112, 1215207309311) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (2654208, 2441823))
      (finish := (127401984, 117207496)) "ODDRDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (127401984, 117207496))
      (finish := (603979776, 555650348)) "DIDIIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (603979776, 555650348))
      (finish := (38654705664, 35561622224)) "DDRDDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (38654705664, 35561622224))
      (finish := (927712935936, 853478933300)) "RDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (927712935936, 853478933300))
      (finish := (115964116992, 106684866662)) "HHOHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (115964116992, 106684866662))
      (finish := (1236950581248, 1137971911049)) "DDRIDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1236950581248, 1137971911049))
      (finish := (2348273369088, 2160368549885)) "OHOOOHO" (by decide))
    ((GapPathCertificate.segment (start := (2348273369088, 2160368549885))
      (finish := (1320903770112, 1215207309311)) "OHHO" (by decide)))))))))

private theorem small_route_2845 :
    GapPathCertificate smallRouteGap (smallRouteCap (3962711310336, 428221661183))
      (18874368, 2039617) (3962711310336, 428221661183) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (18874368, 2039617))
      (finish := (2415919104, 261070976)) "DDDDDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2415919104, 261070976))
      (finish := (2415919104, 261070972)) "ROHHIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2415919104, 261070972))
      (finish := (154618822656, 16708542184)) "DDDRDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (154618822656, 16708542184))
      (finish := (347892350976, 37594219912)) "DROHHOD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (347892350976, 37594219912))
      (finish := (5566277615616, 601507518587)) "DDDIDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (5566277615616, 601507518587))
      (finish := (10567230160896, 1141924429820)) "OOHOOHO" (by decide))
    ((GapPathCertificate.segment (start := (10567230160896, 1141924429820))
      (finish := (3962711310336, 428221661183)) "HHO" (by decide))))))))

private theorem small_route_4130 :
    GapPathCertificate smallRouteGap (smallRouteCap (3962711310336, 2153791881215))
      (16777216, 9118663) (3962711310336, 2153791881215) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (16777216, 9118663))
      (finish := (905969664, 492407840)) "OOODDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (905969664, 492407840))
      (finish := (3623878656, 1969631356)) "IDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3623878656, 1969631356))
      (finish := (57982058496, 31514101600)) "HRDDDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (57982058496, 31514101600))
      (finish := (2783138807808, 1512676876796)) "DDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2783138807808, 1512676876796))
      (finish := (2473901162496, 1344601668260)) "HHIDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2473901162496, 1344601668260))
      (finish := (3131031158784, 1701761486390)) "ROHOHOO" (by decide))
    ((GapPathCertificate.segment (start := (3131031158784, 1701761486390))
      (finish := (3962711310336, 2153791881215)) "HOOHOO" (by decide))))))))

private theorem small_route_4847 :
    GapPathCertificate smallRouteGap (smallRouteCap (3962711310336, 3782725337087))
      (18874368, 18017096) (3962711310336, 3782725337087) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (18874368, 18017096))
      (finish := (2415919104, 2306188288)) "DDDDDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2415919104, 2306188288))
      (finish := (115964116992, 110697037760)) "DRODDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (115964116992, 110697037760))
      (finish := (2783138807808, 2656728906164)) "RDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2783138807808, 2656728906164))
      (finish := (2473901162496, 2361536805476)) "HHIDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2473901162496, 2361536805476))
      (finish := (6262062317568, 5977640038850)) "ROHOROO" (by decide))
    ((GapPathCertificate.segment (start := (6262062317568, 5977640038850))
      (finish := (3962711310336, 3782725337087)) "HOHOHOO" (by decide)))))))

theorem small_route_forces_good (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {start finish : AffineBranch} (t : Nat) (positive : 0 < start.2)
    (slope : 687 * start.1 ≤ finish.1) (tail : 687 * start.2 < finish.2)
    (path : GapPathCertificate smallRouteGap (smallRouteCap finish) start finish)
    (ranked : ∀ x, x < affineValue finish t → x % 18 = 17 → label (x + 3) = true → label x = true) :
    label (affineValue finish t) = true := by
  have bound : 687 * affineValue start t < affineValue finish t := by
    simp only [affineValue, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t slope) tail
  have known := all_true_through_of_bounded_odd_gap label halve odd_step base (affineValue start t)
    (fun x bits cap => ranked x (cap.trans_lt bound) bits) (affineValue start t)
    (positive.trans_le (Nat.le_add_left _ _)) (Nat.le_refl _)
  apply gap_path_certificate_sound label halve odd_step t _ path known
  intro x bits room cap good
  change x % 18 = 2 at bits
  change 20 ≤ x at room
  change x - 3 ≤ affineValue (smallRouteCap finish) t at cap
  have cap_lt : affineValue (smallRouteCap finish) t < affineValue finish t := by
    have finish_pos : 0 < finish.2 := (Nat.zero_le _).trans_lt tail
    dsimp only [affineValue, smallRouteCap]
    omega
  change label (x - 3) = true
  exact ranked (x - 3) (cap.trans_lt cap_lt) (by omega)
    ((congrArg label (show x - 3 + 3 = x by omega)).trans good)

theorem small_route_core_rebase {h m w R r multiplier : Nat} (depth : (2 : Nat) ^ h ∣ w)
    (inverse : multiplier * (2 : Nat) ^ h ≡ 1 [MOD m])
    (bits : w % m = R) (R_small : R < m) (rebase : multiplier * R ≡ r [MOD m]) (r_small : r < m) :
    w = 2 ^ h * (m * ((w / (2 : Nat) ^ h) / m) + r) := by
  let c := w / (2 : Nat) ^ h
  have aligned : w = (2 : Nat) ^ h * c := (Nat.div_mul_cancel depth).symm.trans (Nat.mul_comm _ _)
  have image : (2 : Nat) ^ h * c ≡ R [MOD m] := by
    rw [← aligned]
    change w % m = R % m
    rwa [Nat.mod_eq_of_lt R_small]
  have rem := image.mul_left multiplier
  rw [← Nat.mul_assoc] at rem
  have reduced : c ≡ r [MOD m] := by
    simpa only [Nat.one_mul] using ((inverse.mul_right c).symm.trans (rem.trans rebase))
  change c % m = r % m at reduced
  rw [Nat.mod_eq_of_lt r_small] at reduced
  have decomposition := Nat.mod_add_div c m
  rw [reduced, Nat.add_comm] at decomposition
  exact aligned.trans (congrArg ((2 : Nat) ^ h * ·) decomposition.symm)

/-- These ternary refinements are impossible because their smaller comparison
paths connect the alleged failure to an input below the global cutoff. -/
theorem odd_gap_converges_on_small_route_classes (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n w : Nat} (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 26 ∣ w)
    (residue : w % 2187 = 1427 ∨ w % 2187 = 1019 ∨ w % 6561 = 2845 ∨ w % 6561 = 4130 ∨ w % 6561 = 4847)
    (ranked : ∀ x, x < n → x % 18 = 17 → label (x + 3) = true → label x = true) : label n = true := by
  rcases residue with first | second | third | fourth | fifth
  · let t := (w / (2 : Nat) ^ 26) / 2187
    have packed := small_route_core_rebase depth (by decide : 1294 * (2 : Nat) ^ 26 ≡ 1 [MOD 2187]) first
      (by decide : 1427 < 2187) (by decide : 1294 * 1427 ≡ 710 [MOD 2187]) (by decide)
    have shape : n = affineValue (1320903770112, 428825640959) t := by
      apply Nat.add_right_cancel (m := 1)
      rw [factor, packed]
      dsimp only [affineValue]
      ring
    rw [shape] at ranked ⊢
    exact small_route_forces_good label halve odd_step base t (by decide) (by decide) (by decide)
      small_route_1427 ranked
  · let t := (w / (2 : Nat) ^ 26) / 2187
    have packed := small_route_core_rebase depth (by decide : 1294 * (2 : Nat) ^ 26 ≡ 1 [MOD 2187]) second
      (by decide : 1019 < 2187) (by decide : 1294 * 1019 ≡ 2012 [MOD 2187]) (by decide)
    have shape : n = affineValue (1320903770112, 1215207309311) t := by
      apply Nat.add_right_cancel (m := 1)
      rw [factor, packed]
      dsimp only [affineValue]
      ring
    rw [shape] at ranked ⊢
    exact small_route_forces_good label halve odd_step base t (by decide) (by decide) (by decide)
      small_route_1019 ranked
  · let t := (w / (2 : Nat) ^ 26) / 6561
    have packed := small_route_core_rebase depth (by decide : 1294 * (2 : Nat) ^ 26 ≡ 1 [MOD 6561])
      third (by decide) (by decide : 1294 * 2845 ≡ 709 [MOD 6561]) (by decide)
    have shape : n = affineValue (3962711310336, 428221661183) t := by
      apply Nat.add_right_cancel (m := 1)
      rw [factor, packed]
      dsimp only [affineValue]
      ring
    rw [shape] at ranked ⊢
    exact small_route_forces_good label halve odd_step base t (by decide) (by decide) (by decide)
      small_route_2845 ranked
  · let t := (w / (2 : Nat) ^ 26) / 6561
    have packed := small_route_core_rebase depth (by decide : 1294 * (2 : Nat) ^ 26 ≡ 1 [MOD 6561])
      fourth (by decide) (by decide : 1294 * 4130 ≡ 3566 [MOD 6561]) (by decide)
    have shape : n = affineValue (3962711310336, 2153791881215) t := by
      apply Nat.add_right_cancel (m := 1)
      rw [factor, packed]
      dsimp only [affineValue]
      ring
    rw [shape] at ranked ⊢
    exact small_route_forces_good label halve odd_step base t (by decide) (by decide) (by decide)
      small_route_4130 ranked
  · let t := (w / (2 : Nat) ^ 26) / 6561
    have packed := small_route_core_rebase depth (by decide : 1294 * (2 : Nat) ^ 26 ≡ 1 [MOD 6561])
      fifth (by decide) (by decide : 1294 * 4847 ≡ 6263 [MOD 6561]) (by decide)
    have shape : n = affineValue (3962711310336, 3782725337087) t := by
      apply Nat.add_right_cancel (m := 1)
      rw [factor, packed]
      dsimp only [affineValue]
      ring
    rw [shape] at ranked ⊢
    exact small_route_forces_good label halve odd_step base t (by decide) (by decide) (by decide)
      small_route_4847 ranked

#print axioms odd_gap_converges_on_small_route_classes

end CollatzResearch
