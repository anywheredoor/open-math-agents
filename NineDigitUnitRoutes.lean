import SmallerUnitRoutes

namespace CollatzResearch

-- Short pieces keep the kernel checks within the local memory cap.

private theorem route_3007 :
    ∃ word, checkedSmallerUnitRoute ⟨157464, 3007, word⟩ = true := by
  have segment1 : checkedComparisonWord (157464, 3007) "OOOIIIDIDIIICOHHHHHHOOII" =
      some ((8748, 167), [(124416, 2375)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 167) "DDIDIIICOHHHHHOHHDDIDIDI" =
      some ((3456, 65), [(13824, 263)]) := by decide +kernel
  have segment3 : checkedComparisonWord (3456, 65) "IDDDICOOOOHOHHOHHOIIDIDI" =
      some ((15552, 289), [(12288, 229)]) := by decide +kernel
  have segment4 : checkedComparisonWord (15552, 289) "COOHHHHDDIDIDIDIDIIICOHH" =
      some ((27648, 512), [(15552, 289), (24576, 455)]) := by decide +kernel
  have segment5 : checkedComparisonWord (27648, 512) "HHHHHHHHHOICODDIDIIDDDDD" =
      some ((18432, 352), [(54, 1)]) := by decide +kernel
  have segment6 : checkedComparisonWord (18432, 352) "DDDICOOOOOOOOOHHHHHHDDI" =
      some ((472392, 9021), [(98304, 1877)]) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  have path5 := checked_comparison_word_append path4 segment5
  have path6 := checked_comparison_word_append path5 segment6
  refine ⟨_, checked_smaller_unit_route_of_certificate path6 ?_⟩
  intro c member
  change c ∈ [(124416, 2375), (13824, 263), (12288, 229), (15552, 289), (24576, 455), (54, 1), (98304, 1877)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem route_10783 :
    ∃ word, checkedSmallerUnitRoute ⟨157464, 10783, word⟩ = true := by
  have segment1 : checkedComparisonWord (157464, 10783) "OOOIIIDIDIIICOHHHHHHOOII" =
      some ((8748, 599), [(124416, 8519)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 599) "DDICOOOHHIDIIDDDIIDIDIII" =
      some ((98304, 6727), [(23328, 1597)]) := by decide +kernel
  have segment3 : checkedComparisonWord (98304, 6727) "COHHHHHHOHOOHHHHDDDDIIDD" =
      some ((20736, 1420), [(98304, 6727)]) := by decide +kernel
  have segment4 : checkedComparisonWord (20736, 1420) "DDDICOOOOOOHOHHHHDDI" =
      some ((472392, 32349), [(110592, 7573)]) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  refine ⟨_, checked_smaller_unit_route_of_certificate path4 ?_⟩
  intro c member
  change c ∈ [(124416, 8519), (23328, 1597), (98304, 6727), (110592, 7573)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

private theorem route_17263 :
    ∃ word, checkedSmallerUnitRoute ⟨52488, 17263, word⟩ = true := by
  have segment1 : checkedComparisonWord (52488, 17263) "OOOIIIDIDIIICOHHHHHHOOID" =
      some ((8748, 2878), [(41472, 13639)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 2878) "DDDIDIIICOHHHHHOOOOIIIID" =
      some ((7776, 2558), [(27648, 9095)]) := by decide +kernel
  have segment3 : checkedComparisonWord (7776, 2558) "DDIIIDDDICOOOOHOOHHHOHHO" =
      some ((59049, 19421), [(49152, 16165)]) := by decide +kernel
  have segment4 : checkedComparisonWord (59049, 19421) "DDI" =
      some ((157464, 51789), []) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  refine ⟨_, checked_smaller_unit_route_of_certificate path4 ?_⟩
  intro c member
  change c ∈ [(41472, 13639), (27648, 9095), (49152, 16165)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

private theorem route_32167 :
    ∃ word, checkedSmallerUnitRoute ⟨157464, 32167, word⟩ = true := by
  have segment1 : checkedComparisonWord (157464, 32167) "OOOIIIDIDIIICOHHHHHHOOII" =
      some ((8748, 1787), [(124416, 25415)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 1787) "DDIDIIDDICOOOHHHOHHHHIID" =
      some ((5832, 1190), [(55296, 11293)]) := by decide +kernel
  have segment3 : checkedComparisonWord (5832, 1190) "IDIDIDDICOOOHOHHOHHOIIDI" =
      some ((11664, 2377), [(18432, 3757)]) := by decide +kernel
  have segment4 : checkedComparisonWord (11664, 2377) "DIDIDIIICOHHHHHHHHHHOICO" =
      some ((243, 50), [(12288, 2503), (54, 11)]) := by decide +kernel
  have segment5 : checkedComparisonWord (243, 50) "DDDDIIDIDDICOOOHOHOHHHHI" =
      some ((1458, 299), [(6144, 1261)]) := by decide +kernel
  have segment6 : checkedComparisonWord (1458, 299) "IDIDIDDDDDDICOOOOOOOHOHH" =
      some ((708588, 144752), [(73728, 15061)]) := by decide +kernel
  have segment7 : checkedComparisonWord (708588, 144752) "HHDDI" =
      some ((472392, 96501), []) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  have path5 := checked_comparison_word_append path4 segment5
  have path6 := checked_comparison_word_append path5 segment6
  have path7 := checked_comparison_word_append path6 segment7
  refine ⟨_, checked_smaller_unit_route_of_certificate path7 ?_⟩
  intro c member
  change c ∈ [(124416, 25415), (55296, 11293), (18432, 3757), (12288, 2503), (54, 11), (6144, 1261), (73728, 15061)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem route_34759 :
    ∃ word, checkedSmallerUnitRoute ⟨52488, 34759, word⟩ = true := by
  have segment1 : checkedComparisonWord (52488, 34759) "OOOIIIDIDIIICOHHHHHHOOID" =
      some ((8748, 5794), [(41472, 27463)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 5794) "DDDIDIIICOHHHHHOOOOIIIID" =
      some ((7776, 5150), [(27648, 18311)]) := by decide +kernel
  have segment3 : checkedComparisonWord (7776, 5150) "DDIIIDDDICOOOOHOOHHHOHHO" =
      some ((59049, 39104), [(49152, 32549)]) := by decide +kernel
  have segment4 : checkedComparisonWord (59049, 39104) "DDI" =
      some ((157464, 104277), []) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  refine ⟨_, checked_smaller_unit_route_of_certificate path4 ?_⟩
  intro c member
  change c ∈ [(41472, 27463), (27648, 18311), (49152, 32549)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

private theorem route_36055 :
    ∃ word, checkedSmallerUnitRoute ⟨52488, 36055, word⟩ = true := by
  have segment1 : checkedComparisonWord (52488, 36055) "OOOIIIDIDIIICOHHHHHHOOII" =
      some ((2916, 2003), [(41472, 28487)]) := by decide +kernel
  have segment2 : checkedComparisonWord (2916, 2003) "DDIDIIDIICOHOHHHHHOHHDDD" =
      some ((1944, 1336), [(6144, 4219)]) := by decide +kernel
  have segment3 : checkedComparisonWord (1944, 1336) "DIIDDDDDDIICOHOOOOOOHOHH" =
      some ((236196, 162248), [(49152, 33763)]) := by decide +kernel
  have segment4 : checkedComparisonWord (236196, 162248) "HHDDI" =
      some ((157464, 108165), []) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  refine ⟨_, checked_smaller_unit_route_of_certificate path4 ?_⟩
  intro c member
  change c ∈ [(41472, 28487), (6144, 4219), (49152, 33763)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

private theorem route_46423 :
    ∃ word, checkedSmallerUnitRoute ⟨157464, 46423, word⟩ = true := by
  have segment1 : checkedComparisonWord (157464, 46423) "OOOIIIDIDIIICOHHHHHHOOII" =
      some ((8748, 2579), [(124416, 36679)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 2579) "DDICOOOHHIDIIDIDICOOHHHH" =
      some ((26244, 7736), [(23328, 6877), (62208, 18337)]) := by decide +kernel
  have segment3 : checkedComparisonWord (26244, 7736) "HHDDDDIDICOOHHOOOIIIIDID" =
      some ((279936, 82514), [(93312, 27505)]) := by decide +kernel
  have segment4 : checkedComparisonWord (279936, 82514) "IDIDIIICOHHHHHHHHHHOOOII" =
      some ((972, 287), [(147456, 43463)]) := by decide +kernel
  have segment5 : checkedComparisonWord (972, 287) "DDDDICOOOOOHHIDIIICOHHHH" =
      some ((6561, 1937), [(10368, 3061), (23328, 6887)]) := by decide +kernel
  have segment6 : checkedComparisonWord (6561, 1937) "IDIIDIIDDIDDDDICOOOOOHOO" =
      some ((2519424, 742760), [(98304, 28981)]) := by decide +kernel
  have segment7 : checkedComparisonWord (2519424, 742760) "HHHOHHODDI" =
      some ((472392, 139269), []) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  have path5 := checked_comparison_word_append path4 segment5
  have path6 := checked_comparison_word_append path5 segment6
  have path7 := checked_comparison_word_append path6 segment7
  refine ⟨_, checked_smaller_unit_route_of_certificate path7 ?_⟩
  intro c member
  change c ∈ [(124416, 36679), (23328, 6877), (62208, 18337), (93312, 27505), (147456, 43463), (10368, 3061), (23328, 6887), (98304, 28981)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem route_55495 :
    ∃ word, checkedSmallerUnitRoute ⟨157464, 55495, word⟩ = true := by
  have segment1 : checkedComparisonWord (157464, 55495) "OOOIIIDIDIIICOHHHHHHOOII" =
      some ((8748, 3083), [(124416, 43847)]) := by decide +kernel
  have segment2 : checkedComparisonWord (8748, 3083) "DDIDIIICOHHHHHOHHDDIDIDI" =
      some ((3456, 1217), [(13824, 4871)]) := by decide +kernel
  have segment3 : checkedComparisonWord (3456, 1217) "IDDDICOOOOHOHHOHHOIIDIDI" =
      some ((15552, 5473), [(12288, 4325)]) := by decide +kernel
  have segment4 : checkedComparisonWord (15552, 5473) "COOHHHHDDIDIDIDIDIIICOHH" =
      some ((27648, 9728), [(15552, 5473), (24576, 8647)]) := by decide +kernel
  have segment5 : checkedComparisonWord (27648, 9728) "HHHHHHHHHOICODDIDIIDDDDD" =
      some ((18432, 6496), [(54, 19)]) := by decide +kernel
  have segment6 : checkedComparisonWord (18432, 6496) "DDDICOOOOOOOOOHHHHHHDDI" =
      some ((472392, 166485), [(98304, 34645)]) := by decide +kernel
  have path2 := checked_comparison_word_append segment1 segment2
  have path3 := checked_comparison_word_append path2 segment3
  have path4 := checked_comparison_word_append path3 segment4
  have path5 := checked_comparison_word_append path4 segment5
  have path6 := checked_comparison_word_append path5 segment6
  refine ⟨_, checked_smaller_unit_route_of_certificate path6 ?_⟩
  intro c member
  change c ∈ [(124416, 43847), (13824, 4871), (12288, 4325), (15552, 5473), (24576, 8647), (54, 19), (98304, 34645)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def eightDigitResidues : List Nat :=
  [17263, 34759, 36055]

private def nineDigitResidues : List Nat :=
  [3007, 10783, 32167, 46423, 55495]

def NineDigitUnitRouteCovered (q : Nat) : Prop :=
  q % 52488 ∈ eightDigitResidues ∨ q % 157464 ∈ nineDigitResidues

private theorem eight_digit_route_at {r : Nat} (member : r ∈ eightDigitResidues) :
    ∃ word, checkedSmallerUnitRoute ⟨52488, r, word⟩ = true := by
  simp only [eightDigitResidues, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact route_17263
  · exact route_34759
  · exact route_36055

private theorem nine_digit_route_at {r : Nat} (member : r ∈ nineDigitResidues) :
    ∃ word, checkedSmallerUnitRoute ⟨157464, r, word⟩ = true := by
  simp only [nineDigitResidues, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact route_3007
  · exact route_10783
  · exact route_32167
  · exact route_46423
  · exact route_55495

theorem nine_digit_route_failure_has_smaller_unit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (shortcutOdd : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {q : Nat}
    (covered : NineDigitUnitRouteCovered q) (fails : FailedTripling label q) :
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p < q ∧ FailedTripling label p := by
  rcases covered with eight | nine
  · obtain ⟨word, checked⟩ := eight_digit_route_at eight
    exact checked_route_has_smaller_unit label halve shortcutOdd checked rfl fails
  · obtain ⟨word, checked⟩ := nine_digit_route_at nine
    exact checked_route_has_smaller_unit label halve shortcutOdd checked rfl fails

end CollatzResearch

#print axioms CollatzResearch.nine_digit_route_failure_has_smaller_unit
