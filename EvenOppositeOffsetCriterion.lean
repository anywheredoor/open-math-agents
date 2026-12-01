import OppositeUnitOffsetDescent
import AffineDirectedGapPath

namespace CollatzResearch

private def evenOffsetGap : DirectedLabelGap := ⟨6, 1, 2, 7⟩

private def evenOffsetCap (r : Nat) : AffineBranch :=
  scaledAffineBranch 95 (18, 6 * r + 3)

private theorem even_offset_path_0 :
    GapPathCertificate evenOffsetGap (evenOffsetCap 0) (18, 4) (18, 3) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (18, 4)) (finish := (216, 47))
      "DDDDDIROOHH" (by decide))
    ((GapPathCertificate.segment (start := (216, 47)) (finish := (18, 3))
      "IRIROHOHHI" (by decide)))

private theorem even_offset_path_1 :
    GapPathCertificate evenOffsetGap (evenOffsetCap 1) (18, 10) (18, 9) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (18, 10)) (finish := (3456, 1916))
      "DDDDDDDIROO" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (3456, 1916)) (finish := (576, 308))
      "HHIROHHIRDD" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (576, 308)) (finish := (108, 56))
      "IROOHRIROHH" (by decide))
    ((GapPathCertificate.segment (start := (108, 56)) (finish := (18, 9))
      "HHI" (by decide)))))

private theorem even_offset_path_2 :
    GapPathCertificate evenOffsetGap (evenOffsetCap 2) (18, 16) (18, 15) :=
  GapPathCertificate.trans (GapPathCertificate.segment (start := (18, 16)) (finish := (1536, 1333))
      "DDDIRODDDDI" (by decide))
    (GapPathCertificate.trans (GapPathCertificate.segment (start := (1536, 1333)) (finish := (288, 247))
      "ROOHHIRIROH" (by decide))
    ((GapPathCertificate.segment (start := (288, 247)) (finish := (18, 15))
      "ROHHHHI" (by decide))))

private theorem even_offset_path (r : Nat) (small : r < 3) :
    GapPathCertificate evenOffsetGap (evenOffsetCap r) (18, 6 * r + 4) (18, 6 * r + 3) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · exact even_offset_path_0
  · exact even_offset_path_1
  · exact even_offset_path_2

/-- The even-center comparisons used for an odd triple are bounded
by a fixed multiple of that original triple. -/
theorem rising_boundary_converges_from_bounded_even_offsets (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat)
    (transfer : ∀ a, 0 < a → a % 2 = 0 → 3 * a - 1 ≤ 95 * (6 * k + 3) →
      label (3 * a + 1) = true → label (3 * a - 1) = true)
    (good : label (6 * k + 4) = true) : label (6 * k + 3) = true := by
  let r := k % 3
  let j := k / 3
  have fit : r + 3 * j = k := Nat.mod_add_div k 3
  have start : affineValue (18, 6 * r + 4) j = 6 * k + 4 := by
    dsimp only [affineValue]
    omega
  have finish : affineValue (18, 6 * r + 3) j = 6 * k + 3 := by
    dsimp only [affineValue]
    omega
  have cap : affineValue (evenOffsetCap r) j = 95 * (6 * k + 3) :=
    (affineValue_scaled 95 _ j).trans (congrArg (95 * ·) finish)
  rw [← start] at good
  rw [← finish]
  apply gap_path_certificate_sound label halve odd_step j _ (even_offset_path r (Nat.mod_lt k (by decide))) good
  intro n bits room bound present
  change n % 6 = 1 at bits
  change 7 ≤ n at room
  rw [cap] at bound
  let a := 2 * (n / 6)
  have upper : 3 * a + 1 = n := by omega
  have lower : 3 * a - 1 = n - 2 := by omega
  change label (n - 2) = true
  rw [← lower]
  exact transfer a (by omega) (by omega) (by rwa [lower]) (upper.symm ▸ present)

theorem rising_boundary_converges_from_even_opposite_offsets (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    (transfer : ∀ a, 0 < a → a % 2 = 0 → label (3 * a + 1) = true → label (3 * a - 1) = true)
    (k : Nat) (good : label (6 * k + 4) = true) : label (6 * k + 3) = true :=
  rising_boundary_converges_from_bounded_even_offsets label halve odd_step k
    (fun a positive even _ => transfer a positive even) good

#print axioms rising_boundary_converges_from_bounded_even_offsets
#print axioms rising_boundary_converges_from_even_opposite_offsets

end CollatzResearch
