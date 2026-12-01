import Mathlib

namespace BSD.CongruentHeights57715

abbrev shortCandidate (a b : ℕ) : Prop :=
  0 < b ∧ b < a ∧ a ≤ 110 ∧ Nat.gcd a b = 1 ∧
    let z := a * b * (a - b) * (a + b)
    z % 57715 = 0 ∧ ∃ k : Fin 51, k.val ^ 2 = z / 57715

set_option maxRecDepth 4096 in
/-- Every short candidate has a factor divisible by 97 among a, b, a-b,
and a+b. These are the five possible cases once a and b are bounded. -/
theorem short_candidate_sieve (b : Fin 111) :
    (shortCandidate 97 b.val → b.val = 63) ∧
    (shortCandidate b.val 97 → False) ∧
    (shortCandidate (b.val + 97) b.val → False) ∧
    (shortCandidate (97 - b.val) b.val → b.val = 17) ∧
    (shortCandidate (194 - b.val) b.val → False) := by
  revert b
  decide

theorem short_candidate_numerators :
    (80^2 + 17^2)^2 = (6689^2 : ℕ) ∧
    (97^2 + 63^2)^2 / 4 = (6689^2 : ℕ) := by decide

def cyclotomic : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![4, 4, 8, 10; 4, 9, 8, 11; 8, 8, 12, 12; 10, 11, 12, 8]

def anticyclotomic : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![0, 8, 3, 7; 5, 0, 6, 1; 10, 7, 0, 1; 6, 12, 12, 0]

def heightDeterminant {R : Type*} [CommRing R] (H : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, H (σ i) i

theorem heightDeterminant_eq_det {R : Type*} [CommRing R] (H : Matrix (Fin 4) (Fin 4) R) :
    heightDeterminant H = H.det := by rw [Matrix.det_apply]; rfl

/-- The four auxiliary anticyclotomic height functionals separate the base lattice modulo 13. -/
theorem auxiliary_cross_height_determinant :
    (!![12, 7, 8, 4; 0, 5, 11, 2; 0, 8, 5, 11; 2, 8, 0, 3] :
      Matrix (Fin 4) (Fin 4) (ZMod 13)).det = 6 := by
  rw [← heightDeterminant_eq_det]
  decide

theorem height_pencil_residue (v : ZMod 13) :
    heightDeterminant (cyclotomic + (8 * v) • anticyclotomic) =
      5 + 11 * v^2 + 12 * v^4 := by
  revert v
  decide

theorem residue_pencil_has_no_projective_zero :
    (∀ v : ZMod 13, 5 + 11 * v^2 + 12 * v^4 ≠ 0) ∧
    heightDeterminant (8 • anticyclotomic) = 12 := by decide

theorem quartic_discriminant_and_norm_nonsquares :
    (∀ r : ZMod 13, r^2 ≠ 2) ∧ (∀ r : ZMod 13, r^2 ≠ 5) := by decide

private def cyclotomic29 : Matrix (Fin 4) (Fin 4) (ZMod 29) :=
  !![25, 17, 2, 11; 17, 6, 9, 22; 2, 9, 5, 14; 11, 22, 14, 23]

private def anticyclotomic29 : Matrix (Fin 4) (Fin 4) (ZMod 29) :=
  !![0, 10, 10, 23; 19, 0, 1, 17; 19, 28, 0, 17; 6, 12, 12, 0]

theorem height_pencil_at_29 (u : ZMod 29) :
    heightDeterminant (u • cyclotomic29 + (17 : ZMod 29) • anticyclotomic29) =
      20 * u^4 + 10 * u^2 + 7 := by
  revert u
  decide

theorem projective_roots_at_29 :
    heightDeterminant cyclotomic29 = 20 ∧
    (∀ u : ZMod 29, 20 * u^4 + 10 * u^2 + 7 = 0 ↔
      u = 7 ∨ u = 9 ∨ u = 20 ∨ u = 22) := by
  decide

theorem normalized_leading_term_at_29 :
    (∀ x : ZMod 29, x^2 ≠ -3) ∧
      (1 - 26 : ZMod 29)^2 * 32 * heightDeterminant cyclotomic29 = 3 := by
  decide

private def restrictedHeightMatrix {n : ℕ} (height : Matrix (Fin 4) (Fin 4) (ZMod n))
    (ratios : Fin 3 → ZMod n) : Matrix (Fin 3) (Fin 3) (ZMod n) :=
  fun i j => height i.succ j.succ - ratios i * height 0 j.succ -
    ratios j * height i.succ 0 + ratios i * ratios j * height 0 0

private def height169 : Matrix (Fin 4) (Fin 4) (ZMod 169) :=
  !![108, 81, 58, 14; 18, 48, 160, 6; 166, 155, 51, 85; 45, 29, 56, 86]

private def height841 : Matrix (Fin 4) (Fin 4) (ZMod 841) :=
  !![315, 622, 230, 576; 369, 731, 316, 601; 35, 166, 759, 158; 635, 429, 44, 168]

theorem restricted_height_determinant_13 :
    (∀ i : Fin 3, 61 * (![11, 160, 72] : Fin 3 → ZMod 169) i = ![164, 127, 167] i) ∧
      (restrictedHeightMatrix height169 ![11, 160, 72]).det = 52 := by
  constructor
  · decide
  · rw [Matrix.det_fin_three]
    decide

theorem restricted_height_determinant_29 :
    (∀ i : Fin 3, 501 * (![113, 101, 480] : Fin 3 → ZMod 841) i = ![266, 141, 795] i) ∧
      (restrictedHeightMatrix height841 ![113, 101, 480]).det = 333 := by
  constructor
  · decide
  · rw [Matrix.det_fin_three]
    decide

theorem cyclotomic_logarithm_dual_residue_13 :
    cyclotomic.mulVec ![1, 6, 12, 8] = (![9, 8, 10, 11] : Fin 4 → ZMod 13) ∧
    (![9, 8, 10, 11] : Fin 4 → ZMod 13) ⬝ᵥ ![1, 6, 12, 8] = 5 ∧
    (cyclotomic + (8 : ZMod 13) • anticyclotomic).mulVec ![5, 0, 7, 12] =
      (![9, 8, 10, 11] : Fin 4 → ZMod 13) ∧
    (cyclotomic + (8 : ZMod 13) • anticyclotomic).transpose.mulVec ![10, 8, 0, 12] =
      (![9, 8, 10, 11] : Fin 4 → ZMod 13) := by
  decide

/-- The cyclotomic height stays invertible on the kernel of the local
logarithm. The ratios give the strict basis with first coordinates removed. -/
theorem point_motive_strict_cyclotomic_13 :
    (∀ i : Fin 3, 9 * (![11, 4, 7] : Fin 3 → ZMod 13) i = ![8, 10, 11] i) ∧
    (restrictedHeightMatrix cyclotomic ![11, 4, 7]).det = 4 := by
  constructor
  · decide
  · rw [Matrix.det_fin_three]
    decide

theorem cyclotomic_logarithm_dual_residue_29 :
    cyclotomic29.mulVec ![27, 26, 20, 1] = (![8, 5, 25, 12] : Fin 4 → ZMod 29) ∧
    (![8, 5, 25, 12] : Fin 4 → ZMod 29) ⬝ᵥ ![27, 26, 20, 1] = 17 ∧
    (cyclotomic29 + (17 : ZMod 29) • anticyclotomic29).mulVec ![17, 2, 0, 2] =
      (![8, 5, 25, 12] : Fin 4 → ZMod 29) ∧
    (cyclotomic29 + (17 : ZMod 29) • anticyclotomic29).transpose.mulVec ![0, 14, 0, 18] =
      (![8, 5, 25, 12] : Fin 4 → ZMod 29) := by
  decide

theorem restricted_pencil_residue_13 (u : ZMod 13) :
    (restrictedHeightMatrix (u • cyclotomic + (8 : ZMod 13) • anticyclotomic)
      ![11, 4, 7]).det = 4 * u^3 + 9 * u := by
  simp only [Matrix.det_fin_three]
  revert u
  decide

theorem restricted_pencil_residue_29 (u : ZMod 29) :
    (restrictedHeightMatrix (u • cyclotomic29 + (17 : ZMod 29) • anticyclotomic29)
      ![26, 14, 16]).det = 18 * u^3 + 25 * u := by
  simp only [Matrix.det_fin_three]
  revert u
  decide

theorem restricted_pencil_roots_13 (u : ZMod 13) :
    (4 * u^3 + 9 * u = 0 ↔ u = 0 ∨ u = 1 ∨ u = -1) ∧
    (4 * u^3 + 9 * u = 0 → 12 * u^2 + 9 ≠ 0) := by
  revert u
  decide

theorem restricted_pencil_roots_29 (u : ZMod 29) :
    (18 * u^3 + 25 * u = 0 ↔ u = 0) ∧
    u^2 ≠ -3 ∧
    (18 * u^3 + 25 * u = 0 → 20 * u^4 + 10 * u^2 + 7 ≠ 0) := by
  revert u
  decide

private def strictCyclotomic169 : Matrix (Fin 3) (Fin 3) (ZMod 169) :=
  !![28, 2, 38; 2, 168, 28; 38, 28, 38]

private def strictCyclotomic841 : Matrix (Fin 3) (Fin 3) (ZMod 841) :=
  !![333, 641, 642; 641, 760, 556; 642, 556, 242]

private def strictAnticyclotomic169 : Matrix (Fin 3) (Fin 3) (ZMod 169) :=
  !![0, 144, 61; 25, 0, 43; 108, 126, 0]

private def strictAnticyclotomic841 : Matrix (Fin 3) (Fin 3) (ZMod 841) :=
  !![0, 152, 644; 689, 0, 638; 197, 203, 0]

theorem restricted_pencil_second_digits :
    strictCyclotomic169.det = 108 ∧ strictCyclotomic841.det = 685 ∧
    (strictCyclotomic169 + strictAnticyclotomic169).det - strictCyclotomic169.det = 113 ∧
    (strictCyclotomic841 + strictAnticyclotomic841).det - strictCyclotomic841.det = 489 ∧
    (108 : ZMod 169) * 79^3 + 113 * 79 = 0 ∧
    (108 : ZMod 169) * 90^3 + 113 * 90 = 0 := by
  simp only [Matrix.det_fin_three]
  decide

theorem anticyclotomic_norm_direction_13 :
    let w : Fin 3 → ZMod 169 := ![147, 43, 1]
    strictAnticyclotomic169.mulVec w = 0 ∧
      (strictAnticyclotomic169 0 1 : ZMod 169) * 27 = 1 ∧
      w ⬝ᵥ strictCyclotomic169.mulVec w = 74 ∧
      -((![11, 160, 72] : Fin 3 → ZMod 169) ⬝ᵥ w) = 50 := by
  decide

theorem anticyclotomic_norm_direction_29 :
    let w : Fin 3 → ZMod 841 := ![812, 372, 1]
    strictAnticyclotomic841.mulVec w = 0 ∧
      (strictAnticyclotomic841 0 1 : ZMod 841) * 83 = 1 ∧
      w ⬝ᵥ strictCyclotomic841.mulVec w = 516 ∧
      -((![113, 101, 480] : Fin 3 → ZMod 841) ⬝ᵥ w) = 547 := by
  decide

private def relaxedHeightCofactors {n : ℕ} (height : Matrix (Fin 4) (Fin 4) (ZMod n))
    (ratios : Fin 3 → ZMod n) : Fin 4 → ZMod n :=
  fun j => (-1) ^ j.val *
    (Matrix.of fun (i k : Fin 3) =>
      height i.succ (j.succAbove k) - ratios i * height 0 (j.succAbove k)).det

private def directions13 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![2, 12, 11, 3; 3, 7, 7, 5; 4, 0, 3, 7; 8, 9, 0, 7]

private def directions29 : Matrix (Fin 4) (Fin 4) (ZMod 29) :=
  !![24, 7, 21, 17; 6, 0, 22, 13; 17, 2, 0, 2; 0, 14, 0, 18]

theorem elliptic_unit_directions_13 :
    (∀ j : Fin 4,
      relaxedHeightCofactors cyclotomic ![11, 4, 7] j = directions13 0 j ∧
      relaxedHeightCofactors ((8 : ZMod 13) • anticyclotomic) ![11, 4, 7] j = directions13 1 j ∧
      relaxedHeightCofactors (cyclotomic + (8 : ZMod 13) • anticyclotomic) ![11, 4, 7] j =
        directions13 2 j ∧
      relaxedHeightCofactors (cyclotomic - (8 : ZMod 13) • anticyclotomic) ![11, 4, 7] j =
        directions13 3 j) ∧
    heightDeterminant directions13 = 5 := by
  simp only [relaxedHeightCofactors, Matrix.det_fin_three]
  decide

theorem elliptic_unit_directions_29 :
    (∀ j : Fin 4,
      relaxedHeightCofactors cyclotomic29 ![26, 14, 16] j = directions29 0 j ∧
      relaxedHeightCofactors ((17 : ZMod 29) • anticyclotomic29) ![26, 14, 16] j = directions29 1 j ∧
      relaxedHeightCofactors (cyclotomic29 + (17 : ZMod 29) • anticyclotomic29) ![26, 14, 16] j =
        directions29 2 j ∧
      relaxedHeightCofactors (cyclotomic29 - (17 : ZMod 29) • anticyclotomic29) ![26, 14, 16] j =
        directions29 3 j) ∧
    heightDeterminant directions29 = 5 := by
  simp only [relaxedHeightCofactors, Matrix.det_fin_three]
  decide

private def heegnerHeight169 : Matrix (Fin 4) (Fin 4) (ZMod 169) :=
  !![108, 134, 112, 114; 134, 48, 73, 102; 112, 73, 51, 155; 114, 102, 155, 86]

theorem genus_rational_height_determinant : heegnerHeight169.det = 57 := by
  rw [Matrix.det_apply]
  decide

/-- The two pencil tests for the genus-field conductor slopes. The first uses
the companion cyclotomic height 18 modulo 169. The second uses the candidate
height values from the three finite reductions. -/
theorem genus_tower_pencil_residues :
    let v : Fin 4 → ZMod 169 := ![142, 33, 47, 4]
    let dual : Fin 4 → ZMod 169 := ![76, 89, 59, 161]
    heegnerHeight169.mulVec dual = v ∧ v ⬝ᵥ dual = 77 ∧
      (restrictedHeightMatrix cyclotomic ![6, 5, 9]).det = 8 ∧
      (18 * 5 : ZMod 13) = 77 ∧
      (∀ x : ZMod 13, x ^ 2 ≠ 5 ∧ x ^ 2 ≠ 8 ∧ x ^ 2 ≠ 11 ∧ x ^ 2 ≠ 2) := by
  dsimp
  rw [Matrix.det_fin_three]
  decide

/-- The second digit separates the cyclotomic Kato direction from the genus trace. -/
theorem kato_genus_cross_height_second_digit :
    let k : Fin 4 → ZMod 169 := ![53, 71, 25, 164]
    heegnerHeight169.mulVec k = ![61, 164, 127, 167] ∧
      (![142, 33, 47, 4] : Fin 4 → ZMod 169) ⬝ᵥ k = 39 ∧
      (![39, 57, 63, 106] : Fin 4 → ZMod 169) ⬝ᵥ k = 61 ∧
      (![65, 151, 5, 154] : Fin 4 → ZMod 169) ⬝ᵥ k = 1 ∧
      (![28, 164, 78, 16] : Fin 4 → ZMod 169) ⬝ᵥ k = 126 := by
  decide

/-- The two one-place dual directions and the reflected norm direction span the
kernel of the divided logarithm modulo 13. Adding the Kato direction spans the full space. -/
theorem cm_and_kato_direction_determinant :
    (!![1, 6, 12, 8; 5, 0, 7, 12; 10, 8, 0, 12; 11, 4, 4, 1] :
      Matrix (Fin 4) (Fin 4) (ZMod 13)).det = 2 := by
  rw [← heightDeterminant_eq_det]
  decide

/-- The restricted cyclotomic quadratic form on the affine line cut out by
the genus height, divided logarithm, and the detector at 103. -/
theorem genus_detector_cyclotomic_form (t : ZMod 13) :
    let z : Fin 4 → ZMod 13 := ![4 + 11 * t, 7 + 11 * t, 9 + t, t]
    (![12, 7, 8, 4] : Fin 4 → ZMod 13) ⬝ᵥ z = 0 ∧
      (![1, 9, 5, 2] : Fin 4 → ZMod 13) ⬝ᵥ z = 8 ∧
      (![9, 8, 10, 11] : Fin 4 → ZMod 13) ⬝ᵥ z = 0 ∧
      z ⬝ᵥ cyclotomic.mulVec z = 6 * (t - 6) * (t - 10) := by
  revert t
  decide

/-- The two strict directions in the companion-21 field have an anisotropic
cyclotomic height form already over the residue field. -/
theorem companion21_strict_cyclotomic_form :
    let ell : Fin 4 → ZMod 169 := ![61, 164, 127, 167]
    let v : Fin 4 → ZMod 169 := ![65, 151, 5, 154]
    let x : Fin 4 → ZMod 169 := ![76, 40, 1, 0]
    let y : Fin 4 → ZMod 169 := ![78, 140, 0, 1]
    (v ⬝ᵥ x = 0 ∧ v ⬝ᵥ y = 0 ∧ ell ⬝ᵥ x = 0 ∧ ell ⬝ᵥ y = 0) ∧
      (x ⬝ᵥ heegnerHeight169.mulVec x = 5 ∧ x ⬝ᵥ heegnerHeight169.mulVec y = 106 ∧
        y ⬝ᵥ heegnerHeight169.mulVec y = 88) ∧
      (5 * 88 - 106 ^ 2 : ZMod 169) = 20 ∧
      (∀ a b : ZMod 13, 5 * a ^ 2 + 4 * a * b + 10 * b ^ 2 = 0 → a = 0 ∧ b = 0) := by
  decide

private def heegnerHeight841 : Matrix (Fin 4) (Fin 4) (ZMod 841) :=
  !![315, 75, 553, 185; 75, 731, 241, 515; 553, 241, 759, 101; 185, 515, 101, 168]

theorem auxiliary_heegner_restricted_cyclotomic_13 :
    let logs : Fin 4 → ZMod 169 := ![61, 164, 127, 167]
    (73 : ZMod 169) * (-4825799) * 94^2 = 11 ∧
    heightDeterminant (fun i j => heegnerHeight169 i j - 73 * logs i * logs j) = 65 := by
  decide

theorem auxiliary_heegner_restricted_cyclotomic_29 :
    let logs : Fin 4 → ZMod 841 := ![501, 266, 141, 795]
    (679 : ZMod 841) * (-4825799) * 358^2 = 247 ∧
    heightDeterminant (fun i j => heegnerHeight841 i j - 679 * logs i * logs j) = 783 := by
  decide

private def binaryHeightMatrix {n : ℕ} (height : Matrix (Fin 4) (Fin 4) (ZMod n))
    (x y : Fin 4 → ZMod n) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  !![x ⬝ᵥ height.mulVec x, x ⬝ᵥ height.mulVec y;
     y ⬝ᵥ height.mulVec x, y ⬝ᵥ height.mulVec y]

theorem auxiliary_heegner_cross_height_13 :
    let cross : Fin 4 → ZMod 169 := ![28, 164, 78, 16]
    let logs : Fin 4 → ZMod 169 := ![61, 164, 127, 167]
    let x : Fin 4 → ZMod 169 := ![19, 122, 1, 0]
    let y : Fin 4 → ZMod 169 := ![62, 80, 0, 1]
    cross ⬝ᵥ x = 0 ∧ cross ⬝ᵥ y = 0 ∧ logs ⬝ᵥ x = 0 ∧ logs ⬝ᵥ y = 0 ∧
    (cross 0 * logs 1 - cross 1 * logs 0) * 42 = 1 ∧
    binaryHeightMatrix heegnerHeight169 x y = !![147, 99; 99, 94] ∧
    (binaryHeightMatrix heegnerHeight169 x y).det = 130 ∧
    (restrictedHeightMatrix heegnerHeight169 ![30, 39, 73]).det = 43 := by
  simp only [Matrix.det_fin_two, Matrix.det_fin_three]
  decide

theorem auxiliary_heegner_cross_height_29 :
    let cross : Fin 4 → ZMod 841 := ![396, 105, 789, 167]
    let logs : Fin 4 → ZMod 841 := ![501, 266, 141, 795]
    let x : Fin 4 → ZMod 841 := ![704, 365, 1, 0]
    let y : Fin 4 → ZMod 841 := ![102, 687, 0, 1]
    cross ⬝ᵥ x = 0 ∧ cross ⬝ᵥ y = 0 ∧ logs ⬝ᵥ x = 0 ∧ logs ⬝ᵥ y = 0 ∧
    binaryHeightMatrix heegnerHeight841 x y = !![587, 137; 137, 579] ∧
    (binaryHeightMatrix heegnerHeight841 x y).det = 683 ∧
    (restrictedHeightMatrix heegnerHeight841 ![236, 620, 79]).det = 649 := by
  simp only [Matrix.det_fin_two, Matrix.det_fin_three]
  decide

private def cubicDarmonWeight {p : ℕ} (i : ZMod p) : ZMod p :=
  (i.val.choose 3 : ZMod p)

theorem first_layer_cubic_darmon_13 (i : ZMod 13) :
    cubicDarmonWeight (i - 3) - 3 * cubicDarmonWeight (i - 2) +
      3 * cubicDarmonWeight (i - 1) - cubicDarmonWeight i = -1 := by
  revert i
  decide

theorem first_layer_cubic_darmon_29 (i : ZMod 29) :
    cubicDarmonWeight (i - 3) - 3 * cubicDarmonWeight (i - 2) +
      3 * cubicDarmonWeight (i - 1) - cubicDarmonWeight i = -1 := by
  revert i
  decide

theorem heegner_first_layer_detectors :
    heightDeterminant (!![2, 8, 0, 3; 1, 7, 2, 1; 1, 2, 11, 8; 1, 4, 4, 12] :
      Matrix (Fin 4) (Fin 4) (ZMod 13)) = 5 ∧
    heightDeterminant (!![19, 18, 6, 22; 1, 13, 3, 3; 1, 3, 26, 27; 1, 10, 22, 0] :
      Matrix (Fin 4) (Fin 4) (ZMod 29)) = 26 := by
  decide

/-- A negative functional equation forces vanishing on the fixed specialization. -/
theorem vanishes_on_fixed_specialization {R A : Type*} [CommRing R] [CommRing A]
    [IsDomain A] [NeZero (2 : A)] (σ : R →+* R) (specialize : R →+* PowerSeries A)
    (fixed : specialize.comp σ = specialize) (f multiplier : R)
    (functionalEquation : σ f = multiplier * f)
    (negativeSign : PowerSeries.constantCoeff (specialize multiplier) = -1) :
    specialize f = 0 := by
  have multiplier_ne_one : specialize multiplier ≠ 1 := by
    intro h
    rw [h, map_one] at negativeSign
    have two_eq_zero : (2 : A) = 0 := by linear_combination negativeSign
    exact NeZero.ne (2 : A) two_eq_zero
  have relation : specialize (σ f) = specialize f := DFunLike.congr_fun fixed f
  rw [functionalEquation, map_mul] at relation
  have hzero : (1 - specialize multiplier) * specialize f = 0 := by
    rw [sub_mul, one_mul, relation, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr multiplier_ne_one.symm)

end BSD.CongruentHeights57715

#print axioms BSD.CongruentHeights57715.short_candidate_sieve
#print axioms BSD.CongruentHeights57715.short_candidate_numerators
#print axioms BSD.CongruentHeights57715.auxiliary_cross_height_determinant
#print axioms BSD.CongruentHeights57715.genus_tower_pencil_residues
#print axioms BSD.CongruentHeights57715.genus_rational_height_determinant
#print axioms BSD.CongruentHeights57715.kato_genus_cross_height_second_digit
#print axioms BSD.CongruentHeights57715.cm_and_kato_direction_determinant
#print axioms BSD.CongruentHeights57715.genus_detector_cyclotomic_form
#print axioms BSD.CongruentHeights57715.companion21_strict_cyclotomic_form
#print axioms BSD.CongruentHeights57715.height_pencil_residue
#print axioms BSD.CongruentHeights57715.residue_pencil_has_no_projective_zero
#print axioms BSD.CongruentHeights57715.quartic_discriminant_and_norm_nonsquares
#print axioms BSD.CongruentHeights57715.height_pencil_at_29
#print axioms BSD.CongruentHeights57715.projective_roots_at_29
#print axioms BSD.CongruentHeights57715.normalized_leading_term_at_29
#print axioms BSD.CongruentHeights57715.restricted_height_determinant_13
#print axioms BSD.CongruentHeights57715.restricted_height_determinant_29
#print axioms BSD.CongruentHeights57715.cyclotomic_logarithm_dual_residue_13
#print axioms BSD.CongruentHeights57715.point_motive_strict_cyclotomic_13
#print axioms BSD.CongruentHeights57715.cyclotomic_logarithm_dual_residue_29
#print axioms BSD.CongruentHeights57715.restricted_pencil_residue_13
#print axioms BSD.CongruentHeights57715.restricted_pencil_residue_29
#print axioms BSD.CongruentHeights57715.restricted_pencil_roots_13
#print axioms BSD.CongruentHeights57715.restricted_pencil_roots_29
#print axioms BSD.CongruentHeights57715.restricted_pencil_second_digits
#print axioms BSD.CongruentHeights57715.anticyclotomic_norm_direction_13
#print axioms BSD.CongruentHeights57715.anticyclotomic_norm_direction_29
#print axioms BSD.CongruentHeights57715.elliptic_unit_directions_13
#print axioms BSD.CongruentHeights57715.elliptic_unit_directions_29
#print axioms BSD.CongruentHeights57715.auxiliary_heegner_restricted_cyclotomic_13
#print axioms BSD.CongruentHeights57715.auxiliary_heegner_restricted_cyclotomic_29
#print axioms BSD.CongruentHeights57715.auxiliary_heegner_cross_height_13
#print axioms BSD.CongruentHeights57715.auxiliary_heegner_cross_height_29
#print axioms BSD.CongruentHeights57715.first_layer_cubic_darmon_13
#print axioms BSD.CongruentHeights57715.first_layer_cubic_darmon_29
#print axioms BSD.CongruentHeights57715.heegner_first_layer_detectors
#print axioms BSD.CongruentHeights57715.vanishes_on_fixed_specialization
