import OddGapDirectRoutesA
import OddGapDirectRoutesB
import OddGapDirectRoutesC

namespace CollatzResearch

private def directRisingRoutes : List DirectRisingRoute :=
  directRisingRoutesA ++ directRisingRoutesB ++ directRisingRoutesC

private def directRisingCovered (r : Nat) : Bool :=
  directRisingRoutes.any fun route => r % route.modulus == route.residue

private theorem direct_cover_0 : ∀ r ∈ List.range 72, directRisingCovered r = true := by decide
private theorem direct_cover_72 : ∀ r ∈ List.range 72, directRisingCovered (72 + r) = true := by decide
private theorem direct_cover_144 : ∀ r ∈ List.range 72, directRisingCovered (144 + r) = true := by decide
private theorem direct_cover_216 : ∀ r ∈ List.range 72, directRisingCovered (216 + r) = true := by decide
private theorem direct_cover_288 : ∀ r ∈ List.range 72, directRisingCovered (288 + r) = true := by decide
private theorem direct_cover_360 : ∀ r ∈ List.range 72, directRisingCovered (360 + r) = true := by decide

private theorem direct_rising_coverage {r : Nat} (bound : r < 432) : directRisingCovered r = true := by
  by_cases first : r < 72
  · exact direct_cover_0 r (List.mem_range.mpr first)
  by_cases second : r < 144
  · have hit := direct_cover_72 (r - 72) (List.mem_range.mpr (by omega))
    rwa [show 72 + (r - 72) = r by omega] at hit
  by_cases third : r < 216
  · have hit := direct_cover_144 (r - 144) (List.mem_range.mpr (by omega))
    rwa [show 144 + (r - 144) = r by omega] at hit
  by_cases fourth : r < 288
  · have hit := direct_cover_216 (r - 216) (List.mem_range.mpr (by omega))
    rwa [show 216 + (r - 216) = r by omega] at hit
  by_cases fifth : r < 360
  · have hit := direct_cover_288 (r - 288) (List.mem_range.mpr (by omega))
    rwa [show 288 + (r - 288) = r by omega] at hit
  have hit := direct_cover_360 (r - 360) (List.mem_range.mpr (by omega))
  rwa [show 360 + (r - 360) = r by omega] at hit

/-- An odd multiple of three needs only gap-three comparisons through
229 times the original input. -/
theorem rising_boundary_converges_from_direct_odd_gap (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (k : Nat)
    (ranked : ∀ x, x % 18 = 17 → x ≤ 229 * (6 * k + 3) → label (x + 3) = true → label x = true)
    (good : label (6 * k + 4) = true) : label (6 * k + 3) = true := by
  have covered := direct_rising_coverage (Nat.mod_lt k (by decide : 0 < 432))
  unfold directRisingCovered at covered
  obtain ⟨route, _, hit⟩ := List.any_eq_true.mp covered
  have hit_eq : (k % 432) % route.modulus = route.residue := beq_iff_eq.mp hit
  have fit : k % route.modulus = route.residue :=
    (Nat.mod_mod_of_dvd k route.divides).symm.trans hit_eq
  let t := k / route.modulus
  have form : route.residue + route.modulus * t = k := by rw [← fit]; exact Nat.mod_add_div _ _
  have start : affineValue (6 * route.modulus, 6 * route.residue + 4) t = 6 * k + 4 := by
    rw [← form]
    simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
    omega
  have finish : affineValue (6 * route.modulus, 6 * route.residue + 3) t = 6 * k + 3 := by
    rw [← form]
    simp only [affineValue, Nat.mul_add, Nat.mul_assoc]
    omega
  have cap : affineValue (directRisingCap route.modulus route.residue) t = 229 * (6 * k + 3) :=
    (affineValue_scaled 229 _ t).trans (congrArg (229 * ·) finish)
  rw [← start] at good
  rw [← finish]
  apply gap_path_certificate_sound label halve odd_step t _ route.path good
  intro n bits room bound present
  change n % 18 = 2 at bits
  change 20 ≤ n at room
  change n - 3 ≤ affineValue (directRisingCap route.modulus route.residue) t at bound
  change label (n - 3) = true
  rw [cap] at bound
  exact ranked (n - 3) (by omega) bound
    ((congrArg label (Nat.sub_add_cancel (by omega : 3 ≤ n))).trans present)

#print axioms rising_boundary_converges_from_direct_odd_gap

end CollatzResearch
