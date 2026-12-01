import OddGapDirectRoute

namespace CollatzResearch

private theorem direct_path_36_25 :
    GapPathCertificate directRisingGap (directRisingCap 36 25)
      (216, 154) (216, 153) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (216, 154))
      (finish := (432, 307)) "DIDDDROHHH" (by decide))
    ((GapPathCertificate.segment (start := (432, 307))
      (finish := (216, 153)) "OOHHIDI" (by decide)))

private theorem direct_path_72_7 :
    GapPathCertificate directRisingGap (directRisingCap 72 7)
      (432, 46) (432, 45) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 46))
      (finish := (1944, 209)) "HODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1944, 209))
      (finish := (36864, 3941)) "IDIDDIDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (36864, 3941))
      (finish := (972, 104)) "OHHHOOHHHH" (by decide))
    ((GapPathCertificate.segment (start := (972, 104))
      (finish := (432, 45)) "HHIDDI" (by decide)))))

private theorem direct_path_72_57 :
    GapPathCertificate directRisingGap (directRisingCap 72 57)
      (432, 346) (432, 345) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 346))
      (finish := (1944, 1559)) "HODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1944, 1559))
      (finish := (20736, 16618)) "IDIDDDDROH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (20736, 16618))
      (finish := (31104, 24920)) "HOHHIDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (31104, 24920))
      (finish := (73728, 59060)) "HHIDIDDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 59060))
      (finish := (11664, 9344)) "ROHOHHHOHO" (by decide))
    ((GapPathCertificate.segment (start := (11664, 9344))
      (finish := (432, 345)) "HHHHIIDI" (by decide)))))))

private theorem direct_path_72_71 :
    GapPathCertificate directRisingGap (directRisingCap 72 71)
      (432, 430) (432, 429) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (432, 430))
      (finish := (1944, 1937)) "HODDDDROHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1944, 1937))
      (finish := (73728, 73424)) "IDIDDIDDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 73424))
      (finish := (3888, 3872)) "ROHHOHHOHH" (by decide))
    ((GapPathCertificate.segment (start := (3888, 3872))
      (finish := (432, 429)) "HHHHIDDI" (by decide)))))

private theorem direct_path_108_47 :
    GapPathCertificate directRisingGap (directRisingCap 108 47)
      (648, 286) (648, 285) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (648, 286))
      (finish := (9216, 4049)) "HIDDDDIDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (9216, 4049))
      (finish := (972, 427)) "OHOHHOOHHI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 427))
      (finish := (18432, 8081)) "DIIDDDIDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (18432, 8081))
      (finish := (73728, 32309)) "OHORIIDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 32309))
      (finish := (648, 284)) "OHHHHOHHHH" (by decide))
    ((GapPathCertificate.segment (start := (648, 284))
      (finish := (648, 285)) "HHODDI" (by decide)))))))

private theorem direct_path_108_83 :
    GapPathCertificate directRisingGap (directRisingCap 108 83)
      (648, 502) (648, 501) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (648, 502))
      (finish := (20736, 15968)) "HIDDRODDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (20736, 15968))
      (finish := (2916, 2243)) "ROHHOOHHRI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (2916, 2243))
      (finish := (18432, 14165)) "IDIDIIDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (18432, 14165))
      (finish := (162, 125)) "OHHHHHHHHO" (by decide))
    ((GapPathCertificate.segment (start := (162, 125))
      (finish := (648, 501)) "ODDI" (by decide))))))

private theorem direct_path_144_66 :
    GapPathCertificate directRisingGap (directRisingCap 144 66)
      (864, 400) (864, 399) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (864, 400))
      (finish := (288, 134)) "HHHHODDIID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (288, 134))
      (finish := (3888, 1808)) "DDDDROHHOO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3888, 1808))
      (finish := (2592, 1201)) "HHIDIDDROH" (by decide))
    ((GapPathCertificate.segment (start := (2592, 1201))
      (finish := (864, 399)) "OHORIII" (by decide)))))

private theorem direct_path_144_138 :
    GapPathCertificate directRisingGap (directRisingCap 144 138)
      (864, 832) (864, 831) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (864, 832))
      (finish := (110592, 106460)) "DIDDDDDDRO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (110592, 106460))
      (finish := (26244, 25265)) "HHOOOHHOHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (26244, 25265))
      (finish := (209952, 202115)) "DDIIDDROHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (209952, 202115))
      (finish := (147456, 141947)) "DDIIIIIIDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (147456, 141947))
      (finish := (34992, 33685)) "OOHOOHOHHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (34992, 33685))
      (finish := (23328, 22454)) "OROHHIDIID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (23328, 22454))
      (finish := (15552, 14968)) "IIDDDROHHH" (by decide))
    ((GapPathCertificate.segment (start := (15552, 14968))
      (finish := (864, 831)) "HHHII" (by decide)))))))))

private theorem direct_path_216_21 :
    GapPathCertificate directRisingGap (directRisingCap 216 21)
      (1296, 130) (1296, 129) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (1296, 130))
      (finish := (23328, 2339)) "DDDDDROHHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (23328, 2339))
      (finish := (46656, 4664)) "OOHHRIIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (46656, 4664))
      (finish := (78732, 7856)) "ROHHROHODD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (78732, 7856))
      (finish := (331776, 33092)) "IIIDDIDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (331776, 33092))
      (finish := (41472, 4136)) "IIDROOHHHH" (by decide))
    ((GapPathCertificate.segment (start := (41472, 4136))
      (finish := (1296, 129)) "HHHOHHI" (by decide)))))))

private theorem direct_path_432_179 :
    GapPathCertificate directRisingGap (directRisingCap 432 179)
      (2592, 1078) (2592, 1077) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 1078))
      (finish := (36864, 15248)) "HIIDDRDDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (36864, 15248))
      (finish := (648, 268)) "ROHHOHHHHH" (by decide))
    ((GapPathCertificate.segment (start := (648, 268))
      (finish := (2592, 1077)) "HHODDDDI" (by decide))))

private theorem direct_path_432_259 :
    GapPathCertificate directRisingGap (directRisingCap 432 259)
      (2592, 1558) (2592, 1557) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 1558))
      (finish := (73728, 44261)) "DRIDDIDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 44261))
      (finish := (221184, 132788)) "OHHHODDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (221184, 132788))
      (finish := (34992, 21008)) "ROHOHHHOHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (34992, 21008))
      (finish := (7776, 4661)) "HHHHIIDDDR" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (7776, 4661))
      (finish := (8748, 5240)) "IIDROOHOHO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (8748, 5240))
      (finish := (18432, 11030)) "RIIDDIDIID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (18432, 11030))
      (finish := (1728, 1034)) "DDROHHHHHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1728, 1034))
      (finish := (3888, 2336)) "HOHHHODDDD" (by decide))
    ((GapPathCertificate.segment (start := (3888, 2336))
      (finish := (2592, 1557)) "I" (by decide))))))))))

private theorem direct_path_432_403 :
    GapPathCertificate directRisingGap (directRisingCap 432 403)
      (2592, 2422) (2592, 2421) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (2592, 2422))
      (finish := (147456, 137684)) "DRIDDDDIDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (147456, 137684))
      (finish := (589824, 550712)) "ROHORIIDDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (589824, 550712))
      (finish := (62208, 58082)) "ROHHROHOHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (62208, 58082))
      (finish := (972, 907)) "HOHOHHHHII" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (972, 907))
      (finish := (27648, 25772)) "DDDRIIDRDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (27648, 25772))
      (finish := (73728, 68722)) "DDROHHIDID" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (73728, 68722))
      (finish := (82944, 77312)) "DDDROHHOHH" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (82944, 77312))
      (finish := (243, 227)) "HHHHHHHHHO" (by decide))
    ((GapPathCertificate.segment (start := (243, 227))
      (finish := (2592, 2421)) "DDDDI" (by decide))))))))))

def directRisingRoutesC : List DirectRisingRoute :=
  [⟨36, 25, by decide, direct_path_36_25⟩,
    ⟨72, 7, by decide, direct_path_72_7⟩,
    ⟨72, 57, by decide, direct_path_72_57⟩,
    ⟨72, 71, by decide, direct_path_72_71⟩,
    ⟨108, 47, by decide, direct_path_108_47⟩,
    ⟨108, 83, by decide, direct_path_108_83⟩,
    ⟨144, 66, by decide, direct_path_144_66⟩,
    ⟨144, 138, by decide, direct_path_144_138⟩,
    ⟨216, 21, by decide, direct_path_216_21⟩,
    ⟨432, 179, by decide, direct_path_432_179⟩,
    ⟨432, 259, by decide, direct_path_432_259⟩,
    ⟨432, 403, by decide, direct_path_432_403⟩]

end CollatzResearch
