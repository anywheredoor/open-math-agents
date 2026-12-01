import OddGapDirectRoute

namespace CollatzResearch

private theorem direct_path_6_2 :
    GapPathCertificate directRisingGap (directRisingCap 6 2)
      (36, 16) (36, 15) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (36, 16))
      (finish := (6912, 2996)) "DDDRDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (6912, 2996))
      (finish := (3456, 1493)) "HHOHHIDDDR" (by decide))
    ((GapPathCertificate.segment (start := (3456, 1493))
      (finish := (36, 15)) "OHHHHHHII" (by decide))))

private theorem direct_path_8_6 :
    GapPathCertificate directRisingGap (directRisingCap 8 6)
      (48, 40) (48, 39) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (48, 40))
      (finish := (216, 188)) "HHHODDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (216, 188))
      (finish := (1728, 1484)) "HHIDDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1728, 1484))
      (finish := (432, 370)) "HHOOHHIDID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 370))
      (finish := (1728, 1468)) "DROHORIIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1728, 1468))
      (finish := (4608, 3908)) "DROHHIDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (4608, 3908))
      (finish := (243, 206)) "ROHOHOHHHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (243, 206))
      (finish := (5184, 4292)) "IIDRDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (5184, 4292))
      (finish := (864, 713)) "HHOHORIIDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (864, 713))
      (finish := (432, 356)) "IDDDROHHHH" (by decide))
    ((GapPathCertificate.segment (start := (432, 356))
      (finish := (48, 39)) "HHII" (by decide)))))))))))

private theorem direct_path_9_0 :
    GapPathCertificate directRisingGap (directRisingCap 9 0)
      (54, 4) (54, 3) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 4))
      (finish := (81, 5)) "DIDDROHOHH" (by decide))
    ((GapPathCertificate.segment (start := (81, 5))
      (finish := (54, 3)) "I" (by decide)))

private theorem direct_path_9_4 :
    GapPathCertificate directRisingGap (directRisingCap 9 4)
      (54, 28) (54, 27) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 28))
      (finish := (1296, 668)) "DDDIDDROHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 668))
      (finish := (1728, 884)) "RIIDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1728, 884))
      (finish := (972, 494)) "ROHOROHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 494))
      (finish := (9216, 4661)) "IDDRIIDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (9216, 4661))
      (finish := (81, 41)) "OHHHHOHHHH" (by decide))
    ((GapPathCertificate.segment (start := (81, 41))
      (finish := (54, 27)) "I" (by decide)))))))

private theorem direct_path_9_5 :
    GapPathCertificate directRisingGap (directRisingCap 9 5)
      (54, 34) (54, 33) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 34))
      (finish := (144, 89)) "DDDROHHIDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (144, 89))
      (finish := (648, 400)) "DDDDROHHOH" (by decide))
    ((GapPathCertificate.segment (start := (648, 400))
      (finish := (54, 33)) "HHHI" (by decide))))

private theorem direct_path_9_6 :
    GapPathCertificate directRisingGap (directRisingCap 9 6)
      (54, 40) (54, 39) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (54, 40))
      (finish := (432, 317)) "DIDDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 317))
      (finish := (648, 472)) "OHHIDDDROH" (by decide))
    ((GapPathCertificate.segment (start := (648, 472))
      (finish := (54, 39)) "HHHI" (by decide))))

private theorem direct_path_12_0 :
    GapPathCertificate directRisingGap (directRisingCap 12 0)
      (72, 4) (72, 3) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (72, 4))
      (finish := (432, 26)) "HHODDIDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 26))
      (finish := (1728, 80)) "HORIIDDDRO" (by decide))
    ((GapPathCertificate.segment (start := (1728, 80))
      (finish := (72, 3)) "HHHHI" (by decide))))

private theorem direct_path_12_3 :
    GapPathCertificate directRisingGap (directRisingCap 12 3)
      (72, 22) (72, 21) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (72, 22))
      (finish := (324, 101)) "HODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (324, 101))
      (finish := (3456, 1066)) "IDIDDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 1066))
      (finish := (324, 98)) "HOHHROHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (324, 98))
      (finish := (216, 64)) "IIDDDROHHH" (by decide))
    ((GapPathCertificate.segment (start := (216, 64))
      (finish := (72, 21)) "HI" (by decide))))))

private theorem direct_path_12_5 :
    GapPathCertificate directRisingGap (directRisingCap 12 5)
      (72, 34) (72, 33) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (72, 34))
      (finish := (81, 38)) "DDDROHHOHH" (by decide))
    ((GapPathCertificate.segment (start := (81, 38))
      (finish := (72, 33)) "IDI" (by decide)))

private theorem direct_path_16_0 :
    GapPathCertificate directRisingGap (directRisingCap 16 0)
      (96, 4) (96, 3) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (96, 4))
      (finish := (288, 20)) "HHOHODDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (288, 20))
      (finish := (1152, 56)) "ROHORIIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1152, 56))
      (finish := (6912, 269)) "ROHHRDDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (6912, 269))
      (finish := (5184, 200)) "OHHOHHIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (5184, 200))
      (finish := (4608, 172)) "ROHHIDIIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (4608, 172))
      (finish := (144, 5)) "DROHHHHHHI" (by decide))
    ((GapPathCertificate.segment (start := (144, 5))
      (finish := (96, 3)) "I" (by decide))))))))

private theorem direct_path_16_4 :
    GapPathCertificate directRisingGap (directRisingCap 16 4)
      (96, 28) (96, 27) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (96, 28))
      (finish := (1296, 404)) "HHOODDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 404))
      (finish := (4608, 1421)) "HHIDIDDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (4608, 1421))
      (finish := (243, 74)) "OHHOHHROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (243, 74))
      (finish := (864, 256)) "IDIIDDDROH" (by decide))
    ((GapPathCertificate.segment (start := (864, 256))
      (finish := (96, 27)) "HROHHIDII" (by decide))))))

private theorem direct_path_16_5 :
    GapPathCertificate directRisingGap (directRisingCap 16 5)
      (96, 34) (96, 33) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (96, 34))
      (finish := (9216, 3304)) "HODDDDRDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (9216, 3304))
      (finish := (3456, 1238)) "DROHHOHHID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 1238))
      (finish := (324, 116)) "DDROHHHHHH" (by decide))
    ((GapPathCertificate.segment (start := (324, 116))
      (finish := (96, 33)) "HHIDIDI" (by decide)))))

def directRisingRoutesA : List DirectRisingRoute :=
  [⟨6, 2, by decide, direct_path_6_2⟩,
    ⟨8, 6, by decide, direct_path_8_6⟩,
    ⟨9, 0, by decide, direct_path_9_0⟩,
    ⟨9, 4, by decide, direct_path_9_4⟩,
    ⟨9, 5, by decide, direct_path_9_5⟩,
    ⟨9, 6, by decide, direct_path_9_6⟩,
    ⟨12, 0, by decide, direct_path_12_0⟩,
    ⟨12, 3, by decide, direct_path_12_3⟩,
    ⟨12, 5, by decide, direct_path_12_5⟩,
    ⟨16, 0, by decide, direct_path_16_0⟩,
    ⟨16, 4, by decide, direct_path_16_4⟩,
    ⟨16, 5, by decide, direct_path_16_5⟩]

end CollatzResearch
