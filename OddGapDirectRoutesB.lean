import OddGapDirectRoute

namespace CollatzResearch

private theorem direct_path_16_11 :
    GapPathCertificate directRisingGap (directRisingCap 16 11)
      (96, 70) (96, 69) :=
  (GapPathCertificate.segment (start := (96, 70))
      (finish := (96, 69)) "HOOHHIDDDI" (by decide))

private theorem direct_path_18_10 :
    GapPathCertificate directRisingGap (directRisingCap 18 10)
      (108, 64) (108, 63) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (108, 64))
      (finish := (3456, 2038)) "DIDDDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 2038))
      (finish := (3456, 2039)) "HOOHODDIII" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 2039))
      (finish := (5832, 3437)) "DDROHOOHHR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (5832, 3437))
      (finish := (10368, 6104)) "OHHIDIIDDD" (by decide))
    ((GapPathCertificate.segment (start := (10368, 6104))
      (finish := (108, 63)) "ROHHHHHHII" (by decide))))))

private theorem direct_path_18_16 :
    GapPathCertificate directRisingGap (directRisingCap 18 16)
      (108, 100) (108, 99) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (108, 100))
      (finish := (216, 199)) "DIDDDROHHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (216, 199))
      (finish := (3888, 3584)) "ODDIDDROHO" (by decide))
    ((GapPathCertificate.segment (start := (3888, 3584))
      (finish := (108, 99)) "HHHHII" (by decide))))

private theorem direct_path_27_1 :
    GapPathCertificate directRisingGap (directRisingCap 27 1)
      (162, 10) (162, 9) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 10))
      (finish := (6912, 404)) "DIDIDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (6912, 404))
      (finish := (3456, 197)) "HHOHHIDDDR" (by decide))
    ((GapPathCertificate.segment (start := (3456, 197))
      (finish := (162, 9)) "OHHHOHHI" (by decide))))

private theorem direct_path_27_3 :
    GapPathCertificate directRisingGap (directRisingCap 27 3)
      (162, 22) (162, 21) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 22))
      (finish := (1728, 229)) "DIDDIDDROH" (by decide))
    ((GapPathCertificate.segment (start := (1728, 229))
      (finish := (162, 21)) "OROHHHHI" (by decide)))

private theorem direct_path_27_7 :
    GapPathCertificate directRisingGap (directRisingCap 27 7)
      (162, 46) (162, 45) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 46))
      (finish := (432, 121)) "DIDDDROHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 121))
      (finish := (3456, 965)) "DIDDDDROHH" (by decide))
    ((GapPathCertificate.segment (start := (3456, 965))
      (finish := (162, 45)) "OHHHOHHI" (by decide))))

private theorem direct_path_27_8 :
    GapPathCertificate directRisingGap (directRisingCap 27 8)
      (162, 52) (162, 51) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 52))
      (finish := (432, 137)) "DDDROHHIDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 137))
      (finish := (2592, 820)) "DDIDDROHOH" (by decide))
    ((GapPathCertificate.segment (start := (2592, 820))
      (finish := (162, 51)) "HHOHHI" (by decide))))

private theorem direct_path_27_10 :
    GapPathCertificate directRisingGap (directRisingCap 27 10)
      (162, 64) (162, 63) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 64))
      (finish := (1296, 506)) "DIDIDDROHO" (by decide))
    ((GapPathCertificate.segment (start := (1296, 506))
      (finish := (162, 63)) "HOHHI" (by decide)))

private theorem direct_path_27_11 :
    GapPathCertificate directRisingGap (directRisingCap 27 11)
      (162, 70) (162, 69) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 70))
      (finish := (432, 185)) "DDDROHHIDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 185))
      (finish := (3456, 1478)) "DDIDDDROHH" (by decide))
    ((GapPathCertificate.segment (start := (3456, 1478))
      (finish := (162, 69)) "HOOHHHHI" (by decide))))

private theorem direct_path_27_12 :
    GapPathCertificate directRisingGap (directRisingCap 27 12)
      (162, 76) (162, 75) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 76))
      (finish := (6912, 3212)) "DIIDDDDDRO" (by decide))
    ((GapPathCertificate.segment (start := (6912, 3212))
      (finish := (162, 75)) "HHOOHHHHI" (by decide)))

private theorem direct_path_27_19 :
    GapPathCertificate directRisingGap (directRisingCap 27 19)
      (162, 118) (162, 117) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 118))
      (finish := (9216, 6692)) "DDDIIDDRDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (9216, 6692))
      (finish := (2592, 1882)) "DDROHHOHHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 1882))
      (finish := (3456, 2504)) "HOHHIDIDDD" (by decide))
    ((GapPathCertificate.segment (start := (3456, 2504))
      (finish := (162, 117)) "ROHHHOHHI" (by decide)))))

private theorem direct_path_27_26 :
    GapPathCertificate directRisingGap (directRisingCap 27 26)
      (162, 160) (162, 159) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (162, 160))
      (finish := (432, 425)) "DDDROHHIDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 425))
      (finish := (13824, 13594)) "DDIDDDDROH" (by decide))
    ((GapPathCertificate.segment (start := (13824, 13594))
      (finish := (162, 159)) "HOHHOHHHHI" (by decide))))

def directRisingRoutesB : List DirectRisingRoute :=
  [⟨16, 11, by decide, direct_path_16_11⟩,
    ⟨18, 10, by decide, direct_path_18_10⟩,
    ⟨18, 16, by decide, direct_path_18_16⟩,
    ⟨27, 1, by decide, direct_path_27_1⟩,
    ⟨27, 3, by decide, direct_path_27_3⟩,
    ⟨27, 7, by decide, direct_path_27_7⟩,
    ⟨27, 8, by decide, direct_path_27_8⟩,
    ⟨27, 10, by decide, direct_path_27_10⟩,
    ⟨27, 11, by decide, direct_path_27_11⟩,
    ⟨27, 12, by decide, direct_path_27_12⟩,
    ⟨27, 19, by decide, direct_path_27_19⟩,
    ⟨27, 26, by decide, direct_path_27_26⟩]

end CollatzResearch
