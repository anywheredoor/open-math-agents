import RoundedReturnSearch

namespace CollatzResearch

private theorem count_from_0 : (List.range' 0 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 5 := by
  decide

private theorem count_from_8 : (List.range' 8 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 4 := by
  decide

private theorem count_from_16 : (List.range' 16 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 4 := by
  decide

private theorem count_from_24 : (List.range' 24 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 3 := by
  decide

private theorem count_from_32 : (List.range' 32 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 5 := by
  decide

private theorem count_from_40 : (List.range' 40 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 2 := by
  decide

private theorem count_from_48 : (List.range' 48 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 4 := by
  decide

private theorem count_from_56 : (List.range' 56 8).countP (fun r => roundedReturnBy 8 (4 * r + 3)) = 2 := by
  decide

/-- Count the eight-step returns among the 64 residue classes that begin
with two odd shortcuts. -/
theorem rounded_returns_by_eight_count :
    ((List.range 64).countP (fun r => roundedReturnBy 8 (4 * r + 3))) = 29 := by
  have pieces : List.range 64 =
      List.range' 0 8 ++
      List.range' 8 8 ++
      List.range' 16 8 ++
      List.range' 24 8 ++
      List.range' 32 8 ++
      List.range' 40 8 ++
      List.range' 48 8 ++
      List.range' 56 8 := by decide
  rw [pieces]
  simp only [List.countP_append, count_from_0, count_from_8, count_from_16, count_from_24, count_from_32, count_from_40, count_from_48, count_from_56]

#print axioms rounded_returns_by_eight_count

end CollatzResearch
