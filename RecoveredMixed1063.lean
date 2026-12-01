import SmallerUnitRoutes

namespace CollatzResearch

-- Check short ordinary paths separately, then compose their charged segments.
private theorem segment1 :
    ∃ word, checkedComparisonWord (177147, 3590) word = some ((6561, 134), [(41472, 839)]) := by
  have first : checkedPath (177147, 3590)
      [.inverseOdd, .inverseOdd, .inverseOdd, .double, .inverseOdd, .double, .inverseOdd, .inverseOdd,
        .inverseOdd]
        = some (41472, 839) := by decide
  have last : checkedPath (124416, 2517)
      [.odd, .half, .half, .half, .half, .half, .half, .odd, .odd] = some (6561, 134) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment2 :
    ∃ word, checkedComparisonWord (6561, 134) word = some ((2187, 44), [(9216, 185)]) := by
  have first : checkedPath (6561, 134)
      [.inverseOdd, .inverseOdd, .double, .double, .inverseOdd, .double, .inverseOdd, .inverseOdd, .double,
        .inverseOdd]
        = some (9216, 185) := by decide
  have last : checkedPath (27648, 555)
      [.odd, .odd, .half, .odd, .half, .odd, .half, .half, .half, .half] = some (2187, 44) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment3 :
    ∃ word, checkedComparisonWord (2187, 44) word = some ((6561, 131), [(1458, 29)]) := by
  have first : checkedPath (2187, 44)
      [.inverseOdd] = some (1458, 29) := by decide
  have last : checkedPath (4374, 87)
      [.odd] = some (6561, 131) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment4 :
    ∃ word, checkedComparisonWord (6561, 131) word = some ((19683, 395), [(27648, 551)]) := by
  have first : checkedPath (6561, 131)
      [.double, .double, .double, .double, .inverseOdd, .inverseOdd, .double, .inverseOdd, .inverseOdd,
        .inverseOdd]
        = some (27648, 551) := by decide
  have last : checkedPath (82944, 1653)
      [.odd, .half, .half, .half, .half, .odd, .odd, .half, .odd, .odd] = some (19683, 395) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment5 :
    ∃ word, checkedComparisonWord (19683, 395) word = some ((6561, 130), [(6144, 121)]) := by
  have first : checkedPath (19683, 395)
      [.inverseOdd, .inverseOdd, .double, .inverseOdd, .inverseOdd, .inverseOdd, .double, .inverseOdd,
        .inverseOdd, .double, .inverseOdd]
        = some (6144, 121) := by decide
  have last : checkedPath (18432, 363)
      [.odd, .odd, .half, .odd, .half, .odd, .odd, .half, .half, .odd, .half] = some (6561, 130) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment6 :
    ∃ word, checkedComparisonWord (6561, 130) word = some ((19683, 388), [(41472, 817)]) := by
  have first : checkedPath (6561, 130)
      [.double, .inverseOdd, .inverseOdd, .double, .double, .double, .inverseOdd, .double, .inverseOdd]
        = some (41472, 817) := by decide
  have last : checkedPath (124416, 2451)
      [.odd, .odd, .half, .half, .odd, .odd, .half, .half, .half] = some (19683, 388) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment7 :
    ∃ word, checkedComparisonWord (19683, 388) word = some ((243, 5), [(49152, 967)]) := by
  have first : checkedPath (19683, 388)
      [.double, .double, .double, .inverseOdd, .inverseOdd, .inverseOdd, .double, .inverseOdd, .double,
        .inverseOdd, .double, .inverseOdd, .inverseOdd, .inverseOdd]
        = some (49152, 967) := by decide
  have last : checkedPath (147456, 2901)
      [.odd, .half, .half, .half, .half, .half, .half, .half, .half, .odd, .half, .odd, .half, .half]
        = some (243, 5) := by decide
  exact checked_comparison_word_of_two_paths first last

private theorem segment8 :
    ∃ word, checkedComparisonWord (243, 5) word = some ((59049, 1196), [(49152, 995)]) := by
  have first : checkedPath (243, 5)
      [.double, .double, .double, .double, .inverseOdd, .inverseOdd, .double, .double, .double, .double,
        .double, .double, .inverseOdd, .inverseOdd]
        = some (49152, 995) := by decide
  have last : checkedPath (147456, 2985)
      [.odd, .half, .odd, .odd, .odd, .odd, .odd, .odd, .half, .odd, .half, .half, .half, .half]
        = some (59049, 1196) := by decide
  exact checked_comparison_word_of_two_paths first last

theorem recovered_mixed_1063_route : ∃ word, checkedSmallerUnitRoute ⟨52488, 1063, word⟩ = true := by
  obtain ⟨_, h1⟩ := segment1
  obtain ⟨_, h2⟩ := segment2
  obtain ⟨_, h3⟩ := segment3
  obtain ⟨_, h4⟩ := segment4
  obtain ⟨_, h5⟩ := segment5
  obtain ⟨_, h6⟩ := segment6
  obtain ⟨_, h7⟩ := segment7
  obtain ⟨_, h8⟩ := segment8
  have first := checked_comparison_word_append (checked_comparison_word_append h1 h2)
    (checked_comparison_word_append h3 h4)
  have last := checked_comparison_word_append (checked_comparison_word_append h5 h6)
    (checked_comparison_word_append h7 h8)
  have combined := checked_comparison_word_append first last
  have before : checkedPath (52488, 1063) [.odd, .odd, .odd] = some (177147, 3590) := by decide
  have after : checkedPath (59049, 1196) [.double, .double, .inverseOdd] = some (157464, 3189) := by decide
  obtain ⟨word, accepted⟩ := checked_comparison_word_rebase before combined after
  refine ⟨word, checked_smaller_unit_route_of_certificate accepted ?_⟩
  intro c member
  change c ∈ [(41472, 839), (9216, 185), (1458, 29), (27648, 551), (6144, 121), (41472, 817), (49152, 967), (49152, 995)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end CollatzResearch

#print axioms CollatzResearch.recovered_mixed_1063_route
