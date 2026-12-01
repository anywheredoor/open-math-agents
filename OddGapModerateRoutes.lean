import OddGapSmallRoutes

namespace CollatzResearch

def cutoffResidueFinish (h m r : Nat) : AffineBranch :=
  (9 * ((2 : Nat) ^ h * m), 9 * (2 ^ h * r) - 1)

structure CutoffResidueRoute where
  depth : Nat
  modulus : Nat
  residue : Nat
  coreResidue : Nat
  inverse : Nat
  start : AffineBranch
  inverse_valid : inverse * (2 : Nat) ^ depth ≡ 1 [MOD modulus]
  residue_small : residue < modulus
  core_congruent : inverse * residue ≡ coreResidue [MOD modulus]
  core_small : coreResidue < modulus
  core_positive : 0 < coreResidue
  start_positive : 0 < start.2
  slope : 687 * start.1 ≤ (cutoffResidueFinish depth modulus coreResidue).1
  tail : 687 * start.2 < (cutoffResidueFinish depth modulus coreResidue).2
  path : GapPathCertificate smallRouteGap (smallRouteCap (cutoffResidueFinish depth modulus coreResidue))
    start (cutoffResidueFinish depth modulus coreResidue)

theorem cutoff_residue_route_converges (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    (route : CutoffResidueRoute) {n w : Nat} (factor : n + 1 = 9 * w)
    (depth : (2 : Nat) ^ route.depth ∣ w) (bits : w % route.modulus = route.residue)
    (ranked : ∀ x, x < n → x % 18 = 17 → label (x + 3) = true → label x = true) :
    label n = true := by
  let t := (w / (2 : Nat) ^ route.depth) / route.modulus
  have packed := small_route_core_rebase depth route.inverse_valid bits route.residue_small
    route.core_congruent route.core_small
  have shape : n = affineValue (cutoffResidueFinish route.depth route.modulus route.coreResidue) t := by
    apply Nat.add_right_cancel (m := 1)
    rw [factor, packed]
    dsimp only [affineValue, cutoffResidueFinish]
    have positive : 0 < 9 * ((2 : Nat) ^ route.depth * route.coreResidue) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) route.core_positive)
    rw [Nat.add_assoc, Nat.sub_add_cancel positive]
    ring
  rw [shape] at ranked ⊢
  exact small_route_forces_good label halve odd_step base t route.start_positive route.slope route.tail route.path ranked

private theorem cutoffRoute_4_27_17_path :
    GapPathCertificate smallRouteGap (smallRouteCap (3888, 3311))
      (4, 3) (3888, 3311) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (4, 3))
      (finish := (54, 47)) "OODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 47))
      (finish := (432, 371)) "IDDDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 371))
      (finish := (864, 737)) "OOHHIDIDDR" (by decide))
    ((GapPathCertificate.segment (start := (864, 737))
      (finish := (3888, 3311)) "IDDROHOO" (by decide)))))

def cutoffRoute_4_27_17 : CutoffResidueRoute :=
  ⟨4, 27, 17, 23, 22, (4, 3),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_4_27_17_path⟩

private theorem cutoffRoute_2_243_17_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 2339))
      (12, 3) (8748, 2339) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (12, 3))
      (finish := (162, 47)) "OODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 47))
      (finish := (648, 179)) "IDIDDROHOR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (648, 179))
      (finish := (864, 233)) "IIDDDROHHR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (864, 233))
      (finish := (4608, 1244)) "OHODDIIIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (4608, 1244))
      (finish := (2592, 694)) "ROHOOHHRID" (by decide))
    ((GapPathCertificate.segment (start := (2592, 694))
      (finish := (8748, 2339)) "DROHOO" (by decide)))))))

private def cutoffRoute_2_243_17 : CutoffResidueRoute :=
  ⟨2, 243, 17, 65, 61, (12, 3),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_17_path⟩

private theorem cutoffRoute_2_243_98_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 5255))
      (12, 7) (8748, 5255) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (12, 7))
      (finish := (162, 101)) "OODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 101))
      (finish := (1728, 1066)) "IDIDDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1728, 1066))
      (finish := (576, 347)) "HOHHRIDDRI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (576, 347))
      (finish := (4374, 2632)) "DDROHOOOOH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (4374, 2632))
      (finish := (3888, 2335)) "HIDIIDDROH" (by decide))
    ((GapPathCertificate.segment (start := (3888, 2335))
      (finish := (8748, 5255)) "OO" (by decide)))))))

private def cutoffRoute_2_243_98 : CutoffResidueRoute :=
  ⟨2, 243, 98, 146, 61, (12, 7),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_98_path⟩

private theorem cutoffRoute_2_243_165_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 3671))
      (9, 4) (8748, 3671) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (9, 4))
      (finish := (72, 31)) "DDDDDROHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (72, 31))
      (finish := (1296, 557)) "DDDDDROHHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 557))
      (finish := (2592, 1106)) "OHHIDIDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 1106))
      (finish := (10368, 4400)) "HORIIDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (10368, 4400))
      (finish := (2592, 1093)) "HHRIIDROOH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 1093))
      (finish := (5184, 2180)) "OROHHIDIDD" (by decide))
    ((GapPathCertificate.segment (start := (5184, 2180))
      (finish := (8748, 3671)) "ROHORO" (by decide))))))))

private def cutoffRoute_2_243_165 : CutoffResidueRoute :=
  ⟨2, 243, 165, 102, 61, (9, 4),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_165_path⟩

private theorem cutoffRoute_2_243_179_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 8171))
      (12, 11) (8748, 8171) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (12, 11))
      (finish := (3456, 3232)) "ODDDDRODDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 3232))
      (finish := (2187, 2045)) "DROHHOOOHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2187, 2045))
      (finish := (5832, 5447)) "IDIIDDROHO" (by decide))
    ((GapPathCertificate.segment (start := (5832, 5447))
      (finish := (8748, 8171)) "O" (by decide)))))

private def cutoffRoute_2_243_179 : CutoffResidueRoute :=
  ⟨2, 243, 179, 227, 61, (12, 11),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_179_path⟩

private theorem cutoffRoute_2_243_201_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 3995))
      (9, 5) (8748, 3995) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (9, 5))
      (finish := (432, 202)) "DDRDDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 202))
      (finish := (576, 266)) "HOHHIDDDID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (576, 266))
      (finish := (972, 445)) "DDROHHROOH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 445))
      (finish := (4608, 2105)) "ODDIIIIDDR" (by decide))
    ((GapPathCertificate.segment (start := (4608, 2105))
      (finish := (8748, 3995)) "OHOOHORO" (by decide))))))

private def cutoffRoute_2_243_201 : CutoffResidueRoute :=
  ⟨2, 243, 201, 111, 61, (9, 5),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_201_path⟩

private theorem cutoffRoute_2_243_206_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 6227))
      (9, 7) (8748, 6227) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (9, 7))
      (finish := (72, 52)) "DDDROHHIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (72, 52))
      (finish := (576, 412)) "DDDROHHIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (576, 412))
      (finish := (1944, 1390)) "DDDROHHOOH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1944, 1390))
      (finish := (3888, 2774)) "HIDIDDROHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3888, 2774))
      (finish := (2592, 1846)) "ROOHHIDIID" (by decide))
    ((GapPathCertificate.segment (start := (2592, 1846))
      (finish := (8748, 6227)) "DROHOO" (by decide)))))))

private def cutoffRoute_2_243_206 : CutoffResidueRoute :=
  ⟨2, 243, 206, 173, 61, (9, 7),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_206_path⟩

private theorem cutoffRoute_2_243_99_path :
    GapPathCertificate smallRouteGap (smallRouteCap (8748, 7451))
      (9, 8) (8748, 7451) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (9, 8))
      (finish := (72, 62)) "DDDDROHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (72, 62))
      (finish := (972, 836)) "DDDDROHHOO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 836))
      (finish := (1152, 982)) "HHIDIDDRID" (by decide))
    ((GapPathCertificate.segment (start := (1152, 982))
      (finish := (8748, 7451)) "DROHOOOO" (by decide)))))

private def cutoffRoute_2_243_99 : CutoffResidueRoute :=
  ⟨2, 243, 99, 207, 61, (9, 8),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_243_99_path⟩

private theorem cutoffRoute_2_729_80_path :
    GapPathCertificate smallRouteGap (smallRouteCap (26244, 719))
      (36, 1) (26244, 719) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (36, 1))
      (finish := (3456, 94)) "DDDDDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 94))
      (finish := (17496, 485)) "HOOOOHODDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (17496, 485))
      (finish := (15552, 425)) "IIIIDDROHO" (by decide))
    ((GapPathCertificate.segment (start := (15552, 425))
      (finish := (26244, 719)) "OHOO" (by decide)))))

private def cutoffRoute_2_729_80 : CutoffResidueRoute :=
  ⟨2, 729, 80, 20, 547, (36, 1),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_2_729_80_path⟩

private theorem cutoffRoute_5_81_3_path :
    GapPathCertificate smallRouteGap (smallRouteCap (23328, 9503))
      (18, 8) (23328, 9503) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (18, 8))
      (finish := (4608, 1997)) "DDDDRDDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (4608, 1997))
      (finish := (3456, 1496)) "OHHOHHIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 1496))
      (finish := (108, 46)) "ROHHHHHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (108, 46))
      (finish := (1296, 533)) "DRDDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 533))
      (finish := (1944, 796)) "OHHIDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1944, 796))
      (finish := (9216, 3761)) "HIDIDDIDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (9216, 3761))
      (finish := (3456, 1409)) "OHOROHHIDI" (by decide))
    ((GapPathCertificate.segment (start := (3456, 1409))
      (finish := (23328, 9503)) "DDROHORO" (by decide)))))))))

private def cutoffRoute_5_81_3 : CutoffResidueRoute :=
  ⟨5, 81, 3, 33, 38, (18, 8),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_5_81_3_path⟩

private theorem cutoffRoute_6_81_57_path :
    GapPathCertificate smallRouteGap (smallRouteCap (46656, 17279))
      (54, 21) (46656, 17279) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 21))
      (finish := (1152, 428)) "ODDRIIDRDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1152, 428))
      (finish := (9216, 3416)) "DDROHHIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (9216, 3416))
      (finish := (7776, 2882)) "DDROHHOOHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (7776, 2882))
      (finish := (31104, 11519)) "IDIDDROHOR" (by decide))
    ((GapPathCertificate.segment (start := (31104, 11519))
      (finish := (46656, 17279)) "O" (by decide))))))

private def cutoffRoute_6_81_57 : CutoffResidueRoute :=
  ⟨6, 81, 57, 30, 19, (54, 21),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, cutoffRoute_6_81_57_path⟩

def moderateCutoffRoutes : List CutoffResidueRoute :=
  [cutoffRoute_4_27_17,
    cutoffRoute_2_243_17,
    cutoffRoute_2_243_98,
    cutoffRoute_2_243_165,
    cutoffRoute_2_243_179,
    cutoffRoute_2_243_201,
    cutoffRoute_2_243_206,
    cutoffRoute_2_243_99,
    cutoffRoute_2_729_80,
    cutoffRoute_5_81_3,
    cutoffRoute_6_81_57]

def cutoffResidueMatches (w : Nat) (route : CutoffResidueRoute) : Bool :=
  (w % (2 : Nat) ^ route.depth == 0) && (w % route.modulus == route.residue)

#print axioms cutoff_residue_route_converges

end CollatzResearch
