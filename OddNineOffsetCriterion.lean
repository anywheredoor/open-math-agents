import AffineDirectedGapPath

namespace CollatzResearch

private def oddNineGap : DirectedLabelGap := ⟨18, 2, 3, 20⟩

private def oddNineGapCap (modulus residue : Nat) : AffineBranch :=
  scaledAffineBranch 456 (9 * modulus, 9 * residue + 8)

private theorem route_6_0 :
    GapPathCertificate oddNineGap (oddNineGapCap 6 0) (54, 11) (54, 8) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 11))
      (finish := (2592, 404)) "IDDDROHHRDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 404))
      (finish := (648, 98)) "HHOHHIDDDROHHID" (by decide))
    ((GapPathCertificate.segment (start := (648, 98))
      (finish := (54, 8)) "IIDDDROHHHHHH" (by decide))))

private theorem route_12_2 :
    GapPathCertificate oddNineGap (oddNineGapCap 12 2) (108, 29) (108, 26) :=
  (GapPathCertificate.segment (start := (108, 29))
      (finish := (108, 26)) "IDROOHHID" (by decide))

private theorem route_12_10 :
    GapPathCertificate oddNineGap (oddNineGapCap 12 10) (108, 101) (108, 98) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (108, 101))
      (finish := (324, 301)) "IDDDDDROHHOOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (324, 301))
      (finish := (1728, 1579)) "ORIIDRDDDDROHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1728, 1579))
      (finish := (1296, 1184)) "DIDDDDROHHOHHHH" (by decide))
    ((GapPathCertificate.segment (start := (1296, 1184))
      (finish := (108, 98)) "HHHHID" (by decide)))))

private theorem route_18_14 :
    GapPathCertificate oddNineGap (oddNineGapCap 18 14) (162, 137) (162, 134) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 137))
      (finish := (2304, 1906)) "IDRDDDDROHHIDID" (by decide))
    ((GapPathCertificate.segment (start := (2304, 1906))
      (finish := (162, 134)) "DDDROHHOHHHHHH" (by decide)))

private theorem route_36_20 :
    GapPathCertificate oddNineGap (oddNineGapCap 36 20) (324, 191) (324, 188) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (324, 191))
      (finish := (486, 281)) "IDIORIDDROHOOHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (486, 281))
      (finish := (4608, 2648)) "IDDDROHHIDIIDDD" (by decide))
    ((GapPathCertificate.segment (start := (4608, 2648))
      (finish := (324, 188)) "ROHHHHHHHODD" (by decide))))

private theorem route_36_4 :
    GapPathCertificate oddNineGap (oddNineGapCap 36 4) (324, 47) (324, 44) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (324, 47))
      (finish := (486, 67)) "IDIDDROHOROOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (486, 67))
      (finish := (1944, 266)) "DIDDDDROHHOHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1944, 266))
      (finish := (18432, 2504)) "DDROHHIDIIDIDDD" (by decide))
    ((GapPathCertificate.segment (start := (18432, 2504))
      (finish := (324, 44)) "ROHHHOHHHH" (by decide)))))

private theorem route_36_16 :
    GapPathCertificate oddNineGap (oddNineGapCap 36 16) (324, 155) (324, 152) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (324, 155))
      (finish := (1296, 619)) "DDIDDDDROHHOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 619))
      (finish := (432, 205)) "DDDROHHHHHHIDDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 205))
      (finish := (10368, 4870)) "ORIDDDDIDDROHOH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (10368, 4870))
      (finish := (36864, 17300)) "HOOHHIDIIDDDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (36864, 17300))
      (finish := (27648, 12970)) "ROHORIIDDDROHHH" (by decide))
    ((GapPathCertificate.segment (start := (27648, 12970))
      (finish := (324, 152)) "HOHHHHHH" (by decide)))))))

private theorem route_54_8 :
    GapPathCertificate oddNineGap (oddNineGapCap 54 8) (486, 83) (486, 80) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (486, 83))
      (finish := (36864, 6032)) "IDIDIORIDDRDDDD" (by decide))
    ((GapPathCertificate.segment (start := (36864, 6032))
      (finish := (486, 80)) "ROHHOHHHHHHO" (by decide)))

private theorem route_108_44 :
    GapPathCertificate oddNineGap (oddNineGapCap 108 44) (972, 407) (972, 404) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 407))
      (finish := (36864, 15245)) "IDIORIIDDRDDDDR" (by decide))
    ((GapPathCertificate.segment (start := (36864, 15245))
      (finish := (972, 404)) "OHHOHHHHHHHODD" (by decide)))

private theorem route_54_26 :
    GapPathCertificate oddNineGap (oddNineGapCap 54 26) (486, 245) (486, 242) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (486, 245))
      (finish := (73728, 37205)) "ODDDDIDIDIIDDDR" (by decide))
    ((GapPathCertificate.segment (start := (73728, 37205))
      (finish := (486, 242)) "OHHHHHHHHHORIOO" (by decide)))

private theorem route_54_28 :
    GapPathCertificate oddNineGap (oddNineGapCap 54 28) (486, 263) (486, 260) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (486, 263))
      (finish := (648, 349)) "DDIIIDDROHOOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (648, 349))
      (finish := (6912, 3698)) "ORIDDIDDDROHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (6912, 3698))
      (finish := (3888, 2080)) "IDDDDROHHOHHHOH" (by decide))
    ((GapPathCertificate.segment (start := (3888, 2080))
      (finish := (486, 260)) "HHH" (by decide)))))

private theorem route_108_64 :
    GapPathCertificate oddNineGap (oddNineGapCap 108 64) (972, 587) (972, 584) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 587))
      (finish := (1296, 781)) "IDIDDDDROHHOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 781))
      (finish := (73728, 44264)) "ORIDDIORIDDIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 44264))
      (finish := (248832, 149384)) "ROHHHODDIDDROHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (248832, 149384))
      (finish := (7776, 4664)) "HHHOHOHHHHIIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (7776, 4664))
      (finish := (7776, 4654)) "RIIDROOHOHORIID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (7776, 4654))
      (finish := (3456, 2068)) "DIDIIDDDROHHHHH" (by decide))
    ((GapPathCertificate.segment (start := (3456, 2068))
      (finish := (972, 584)) "HHOHHHODD" (by decide))))))))

private theorem route_108_100 :
    GapPathCertificate oddNineGap (oddNineGapCap 108 100) (972, 911) (972, 908) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 911))
      (finish := (1296, 1213)) "IDIDDDDROHHOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 1213))
      (finish := (73728, 68842)) "ORIDDIORIDDDDID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 68842))
      (finish := (41472, 38722)) "DROHOHHOOHHIDID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (41472, 38722))
      (finish := (17496, 16336)) "DIDDROHOHHHOHOH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (17496, 16336))
      (finish := (27648, 25772)) "HHHIIDDDRIIDRDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (27648, 25772))
      (finish := (18432, 17179)) "DDROHHOHORIIDII" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (18432, 17179))
      (finish := (648, 604)) "DDDROHHHHHHOHHH" (by decide))
    ((GapPathCertificate.segment (start := (648, 604))
      (finish := (972, 908)) "HHODD" (by decide)))))))))

private structure OddNineRoute where
  modulus : Nat
  residue : Nat
  divides : modulus ∣ 108
  path : GapPathCertificate oddNineGap (oddNineGapCap modulus residue) (9 * modulus, 9 * residue + 11) (9 * modulus, 9 * residue + 8)

private def oddNineRoutes : List OddNineRoute :=
  [⟨6, 0, by decide, route_6_0⟩,
    ⟨12, 2, by decide, route_12_2⟩,
    ⟨12, 10, by decide, route_12_10⟩,
    ⟨18, 14, by decide, route_18_14⟩,
    ⟨36, 20, by decide, route_36_20⟩,
    ⟨36, 4, by decide, route_36_4⟩,
    ⟨36, 16, by decide, route_36_16⟩,
    ⟨54, 8, by decide, route_54_8⟩,
    ⟨108, 44, by decide, route_108_44⟩,
    ⟨54, 26, by decide, route_54_26⟩,
    ⟨54, 28, by decide, route_54_28⟩,
    ⟨108, 64, by decide, route_108_64⟩,
    ⟨108, 100, by decide, route_108_100⟩]

private theorem odd_nine_residue_cover :
    ∀ r ∈ List.range 108, r % 2 = 0 →
      (oddNineRoutes.any fun route => r % route.modulus == route.residue) = true := by decide

/-- The implication on odd members of the residue class covers the even
members as well. Each affine certificate uses only the odd implication. -/
theorem offset_nine_transfer_from_odd_bounded (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (k : Nat)
    (odd_transfer : ∀ n, n % 18 = 17 → n ≤ 456 * (9 * k + 8) → label (n + 3) = true → label n = true)
    (good : label (9 * k + 11) = true) : label (9 * k + 8) = true := by
  have rule (n : Nat) (bits : n % oddNineGap.modulus = oddNineGap.residue) (room : oddNineGap.minimum ≤ n)
      (bound : n - oddNineGap.distance ≤ 456 * (9 * k + 8))
      (known : label n = true) : label (n - oddNineGap.distance) = true := by
    change n % 18 = 2 at bits
    change 20 ≤ n at room
    change n - 3 ≤ 456 * (9 * k + 8) at bound
    change label (n - 3) = true
    exact odd_transfer (n - 3) (by omega) bound (by simpa only [Nat.sub_add_cancel (by omega : 3 ≤ n)] using known)
  by_cases even : k % 2 = 0
  · let r := k % 108
    have r_even : r % 2 = 0 := (Nat.mod_mod_of_dvd k (by decide : 2 ∣ 108)).trans even
    have chosen := odd_nine_residue_cover r (List.mem_range.mpr (Nat.mod_lt _ (by decide))) r_even
    obtain ⟨route, _, hit⟩ := List.any_eq_true.mp chosen
    have hit_eq : r % route.modulus = route.residue := beq_iff_eq.mp hit
    have fits : k % route.modulus = route.residue :=
      (Nat.mod_mod_of_dvd k route.divides).symm.trans hit_eq
    let j := k / route.modulus
    have form : route.residue + route.modulus * j = k := by rw [← fits]; exact Nat.mod_add_div _ _
    have start : affineValue (9 * route.modulus, 9 * route.residue + 11) j = 9 * k + 11 := by
      rw [← form]
      simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
      omega
    have finish : affineValue (9 * route.modulus, 9 * route.residue + 8) j = 9 * k + 8 := by
      rw [← form]
      simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
      omega
    have cap : affineValue (oddNineGapCap route.modulus route.residue) j = 456 * (9 * k + 8) :=
      (affineValue_scaled 456 _ j).trans (congrArg (456 * ·) finish)
    rw [← start] at good
    rw [← finish]
    exact gap_path_certificate_sound label halve odd_step j
      (fun n bits room bound => rule n bits room (cap ▸ bound)) route.path good
  · exact odd_transfer (9 * k + 8) (by omega) (by omega) (by simpa only [Nat.add_assoc] using good)

theorem offset_nine_transfer_from_odd (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (odd_transfer : ∀ n, n % 18 = 17 → label (n + 3) = true → label n = true)
    (k : Nat) (good : label (9 * k + 11) = true) : label (9 * k + 8) = true :=
  offset_nine_transfer_from_odd_bounded label halve odd_step k (fun n bits _ => odd_transfer n bits) good

#print axioms offset_nine_transfer_from_odd_bounded
#print axioms offset_nine_transfer_from_odd

end CollatzResearch
