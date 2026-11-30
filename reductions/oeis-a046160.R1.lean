import OMAStatements.S_oeis_a046160
import Mathlib

/-!
# Off-plane bends in Soddy's bowl

The forward direction follows from the reflection orbit of a signed gap column.
Strict descent of the coordinate sum is well founded and locally confluent by the
braid relation. It gives a unique terminal gap column, and every nonterminal gap
column has positive coordinates. The resulting inequalities exclude off-plane
bends below five other than the seed bend two.

The two remaining hypotheses give orbit witnesses for the two admissible residue
classes above the seed bend.
-/

namespace OMA.R_oeis_a046160_R1

open OMA.S_oeis_a046160

private theorem offPlane_two_or_gt_three {b : ℤ} (h : occursOffPlane b) : b = 2 ∨ 3 < b := by
  have five_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
    (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i

  /- The signed packing gap against a seed sphere, up to a positive scale. -/
  let gap (j : Fin 5) : Column := fun i => if i = j then -1 else 1

  let colSum (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

  let pair (a b : Column) : ℤ :=
    3 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) - colSum a * colSum b

  have pair_reflect (a b : Column) (j : Fin 5) :
      pair (reflect a j) (reflect b j) = pair a b := by
    rcases five_cases j with h | h | h | h | h <;> subst j <;>
      norm_num [pair, colSum, reflect, Function.update_apply, Fin.ext_iff] <;> ring

  have pair_after (a b : Column) (w : List (Fin 5)) :
      pair (columnAfter a w) (columnAfter b w) = pair a b := by
    induction w with
    | nil => rfl
    | cons j w ih => simpa only [columnAfter, pair_reflect] using ih

  have pair_gap (c : Column) (j : Fin 5) : pair (gap j) c = -6 * c j := by
    rcases five_cases j with h | h | h | h | h <;> subst j <;>
      dsimp only [pair, colSum, gap] <;> norm_num [Fin.ext_iff] <;> ring

  /- A word fixing a gap column also fixes the original coordinate of that seed sphere. -/
  have fixed_gap_preserves_label (w : List (Fin 5)) (j : Fin 5) (c : Column)
      (h : columnAfter (gap j) w = gap j) : columnAfter c w j = c j := by
    have hp := pair_after (gap j) c w
    rw [h, pair_gap, pair_gap] at hp
    omega

  have column_linear (a b : Column) (p q : ℤ) (w : List (Fin 5)) :
      columnAfter (fun i => p * a i + q * b i) w =
        fun i => p * columnAfter a w i + q * columnAfter b w i := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [columnAfter, ih, columnAfter, columnAfter]
      funext i
      simp only [reflect, Function.update_apply]
      split <;> ring

  let inverseBends : Column := fun i => if i = 0 ∨ i = 3 ∨ i = 4 then 1 else 0

  have outer_gap (w : List (Fin 5)) (i : Fin 5) :
      2 * columnAfter (gap 0) w i = columnAfter bends w i - columnAfter inverseBends w i := by
    have h₁ : (fun j => 2 * gap 0 j + 0 * gap 0 j) =
        fun j => 1 * bends j + (-1) * inverseBends j := by
      funext j
      rcases five_cases j with h | h | h | h | h <;> subst j <;>
        dsimp only [gap, inverseBends] <;> norm_num [bends, Fin.ext_iff]
    have hh := congrFun (congrArg (fun a => columnAfter a w) h₁) i
    simp only [column_linear] at hh
    simpa only [one_mul, zero_mul, add_zero, neg_one_mul, sub_eq_add_neg] using hh

  have north_gap (w : List (Fin 5)) (i : Fin 5) :
      columnAfter (gap 2) w i = columnAfter inverseBends w i + columnAfter weightedHeights w i := by
    have h₁ : gap 2 = fun j => 1 * inverseBends j + 1 * weightedHeights j := by
      funext j
      rcases five_cases j with h | h | h | h | h <;> subst j <;>
        dsimp only [gap, inverseBends] <;> norm_num [weightedHeights, Fin.ext_iff]
    have hh := congrFun (congrArg (fun a => columnAfter a w) h₁) i
    simp only [column_linear] at hh
    simpa only [one_mul] using hh

  have south_gap (w : List (Fin 5)) (i : Fin 5) :
      columnAfter (gap 1) w i = columnAfter inverseBends w i - columnAfter weightedHeights w i := by
    have h₁ : gap 1 = fun j => 1 * inverseBends j + (-1) * weightedHeights j := by
      funext j
      rcases five_cases j with h | h | h | h | h <;> subst j <;>
        dsimp only [gap, inverseBends] <;> norm_num [weightedHeights, Fin.ext_iff]
    have hh := congrFun (congrArg (fun a => columnAfter a w) h₁) i
    simp only [column_linear] at hh
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hh

  /- The whole gap vector either remains at its seed or has only positive coordinates. -/
  let GapOrbit : Prop := ∀ (w : List (Fin 5)) (j : Fin 5),
    columnAfter (gap j) w = gap j ∨ ∀ i, 0 < columnAfter (gap j) w i

  have gap_positive_of_changed_bend (h : GapOrbit) {w : List (Fin 5)} {j i : Fin 5}
      (hb : columnAfter bends w i ≠ bends j) : 0 < columnAfter (gap j) w i := by
    rcases h w j with fixed | positive
    · by_cases hij : i = j
      · subst i
        exact (hb (fixed_gap_preserves_label w j bends fixed)).elim
      · simp [fixed, gap, hij]
    · exact positive i

  have reflect_at (c : Column) (i : Fin 5) :
      reflect c i i = colSum c - 2 * c i := by simp [reflect, colSum]

  have reflect_off (c : Column) {i j : Fin 5} (h : j ≠ i) :
      reflect c i j = c j := by simp [reflect, h]

  have colSum_reflect (c : Column) (i : Fin 5) :
      colSum (reflect c i) = 2 * colSum c - 3 * c i := by
    rcases five_cases i with h | h | h | h | h <;> subst i <;>
      norm_num [colSum, reflect, Function.update_apply, Fin.ext_iff] <;> ring

  have reflect_twice (c : Column) (i : Fin 5) :
      reflect (reflect c i) i = c := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [reflect_at, colSum_reflect]
      ring
    · simp only [reflect_off _ h]

  have reflect_braid (c : Column) {i j : Fin 5} (hij : i ≠ j) :
      reflect (reflect (reflect c i) j) i = reflect (reflect (reflect c j) i) j := by
    funext k
    by_cases hki : k = i
    · subst k
      simp only [reflect_at, reflect_off _ hij, reflect_off _ hij.symm, colSum_reflect]
      ring
    by_cases hkj : k = j
    · subst k
      simp only [reflect_at, reflect_off _ hij, reflect_off _ hij.symm, colSum_reflect]
      ring
    · simp only [reflect_off _ hki, reflect_off _ hkj]

  /- Strict descent in the sum of the column coordinates. -/
  let Down (a b : Column) : Prop := ∃ i, b = reflect a i ∧ colSum b < colSum a

  have down_if (c : Column) (i : Fin 5) (h : colSum c < 3 * c i) :
      Down c (reflect c i) :=
    ⟨i, rfl, by rw [colSum_reflect]; omega⟩

  have down_after_distinct (a : Column) {i j : Fin 5} (hij : i ≠ j)
      (hi : colSum a < 3 * a i) (hj : colSum a < 3 * a j) :
      Down (reflect a i) (reflect (reflect a i) j) ∧
      Down (reflect (reflect a i) j) (reflect (reflect (reflect a i) j) i) := by
    constructor
    · apply down_if
      rw [colSum_reflect, reflect_off _ hij.symm]
      omega
    · apply down_if
      rw [colSum_reflect, colSum_reflect, reflect_off _ hij.symm, reflect_off _ hij, reflect_at]
      omega

  /- Two strict descent moves meet after at most two further strict moves. -/
  have down_locally_confluent {a b c : Column} (hab : Down a b) (hac : Down a c) :
      Relation.Join (Relation.ReflTransGen Down) b c := by
    obtain ⟨i, rfl, hi⟩ := hab
    obtain ⟨j, rfl, hj⟩ := hac
    by_cases h : i = j
    · subst j
      exact ⟨_, .refl, .refl⟩
    rw [colSum_reflect] at hi hj
    obtain ⟨hi₁, hi₂⟩ := down_after_distinct a h (by omega) (by omega)
    obtain ⟨hj₁, hj₂⟩ := down_after_distinct a (Ne.symm h) (by omega) (by omega)
    refine ⟨_, (.single hi₁ : Relation.ReflTransGen Down _ _).tail hi₂, ?_⟩
    rw [reflect_braid a h]
    exact (.single hj₁ : Relation.ReflTransGen Down _ _).tail hj₂

  let Admissible (c : Column) : Prop :=
    pair c c = 6 ∧ 0 < colSum c ∧ ∀ i, c i % 2 = 1

  have odd_sq_ge_one {n : ℤ} (h : n % 2 = 1) : 1 ≤ n ^ 2 := by
    have hn : n ≠ 0 := by omega
    have hs : n ^ 2 ≠ 0 := fun h0 => hn (sq_eq_zero_iff.mp h0)
    have hnneg := sq_nonneg n
    omega

  have sum_gap (j : Fin 5) : colSum (gap j) = 3 := by
    rcases five_cases j with h | h | h | h | h <;> subst j <;>
      dsimp only [colSum, gap] <;> norm_num [Fin.ext_iff]

  have gap_valid (j : Fin 5) : Admissible (gap j) := by
    refine ⟨?_, by rw [sum_gap]; decide, ?_⟩
    · rw [pair_gap]
      norm_num [gap]
    · intro i
      by_cases h : i = j <;> norm_num [gap, h]

  have admissible_reflect {c : Column} (h : Admissible c) (i : Fin 5) :
      Admissible (reflect c i) := by
    obtain ⟨hq, hs, hodd⟩ := h
    have hsumodd : colSum c % 2 = 1 := by
      have h0 := hodd 0
      have h1 := hodd 1
      have h2 := hodd 2
      have h3 := hodd 3
      have h4 := hodd 4
      unfold colSum
      omega
    refine ⟨(pair_reflect c c i).trans hq, ?_, ?_⟩
    · rw [colSum_reflect]
      by_contra! hn
      have hm : 0 ≤ (3 * c i - 2 * colSum c) * (3 * c i + 2 * colSum c) :=
        mul_nonneg (by omega) (by omega)
      have hle :
          c i ^ 2 + 4 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 := by
        rcases five_cases i with hi | hi | hi | hi | hi <;> subst i <;>
          nlinarith only [odd_sq_ge_one (hodd 0), odd_sq_ge_one (hodd 1),
            odd_sq_ge_one (hodd 2), odd_sq_ge_one (hodd 3), odd_sq_ge_one (hodd 4)]
      dsimp [pair] at hq
      nlinarith only [hm, hle, hq, sq_nonneg (colSum c)]
    · intro j
      by_cases hj : j = i
      · subst j
        rw [reflect_at]
        omega
      · rw [reflect_off _ hj]
        exact hodd j

  have down_valid {x y : Column} (hx : Admissible x) (hxy : Down x y) :
      Admissible y := by
    obtain ⟨i, rfl, _⟩ := hxy
    exact admissible_reflect hx i

  have down_measure {x y : Column} (hx : Admissible x) (hxy : Down x y) :
      (measure (fun c : Column => (colSum c).toNat)).rel y x := by
    change (colSum y).toNat < (colSum x).toNat
    obtain ⟨_, _, hlt⟩ := hxy
    exact (Int.toNat_lt_toNat hx.2.1).mpr hlt

  have down_confluent (x : Column) (hx : Admissible x) {y z : Column}
      (hxy : Relation.ReflTransGen Down x y) (hxz : Relation.ReflTransGen Down x z) :
      Relation.Join (Relation.ReflTransGen Down) y z := by
    revert y z
    revert hx
    induction x using (measure (fun c : Column => (colSum c).toNat)).wf.induction with
    | h x ih =>
      intro hx y z hxy hxz
      rcases hxy.cases_head with rfl | ⟨y', hy', hyy⟩
      · exact ⟨z, hxz, .refl⟩
      rcases hxz.cases_head with rfl | ⟨z', hz', hzz⟩
      · exact ⟨y, .refl, hxy⟩
      obtain ⟨d, hyd, hzd⟩ := down_locally_confluent hy' hz'
      obtain ⟨u, hyu, hdu⟩ := ih y' (down_measure hx hy') (down_valid hx hy') hyy hyd
      obtain ⟨v, hzv, huv⟩ := ih z' (down_measure hx hz') (down_valid hx hz') hzz (hzd.trans hdu)
      exact ⟨v, hyu.trans huv, hzv⟩

  have gap_terminal (j : Fin 5) (y : Column) : ¬ Down (gap j) y := by
    rintro ⟨i, rfl, hi⟩
    rw [colSum_reflect, sum_gap] at hi
    by_cases hij : i = j <;> norm_num [gap, hij] at hi

  have equal_sum_reflection (x : Column) (i : Fin 5)
      (h : colSum (reflect x i) = colSum x) : reflect x i = x := by
    rw [colSum_reflect] at h
    funext j
    by_cases hj : j = i
    · subst j
      rw [reflect_at]
      omega
    · exact reflect_off _ hj

  have gap_descends (j : Fin 5) (w : List (Fin 5)) :
      Admissible (columnAfter (gap j) w) ∧
        Relation.ReflTransGen Down (columnAfter (gap j) w) (gap j) := by
    induction w with
    | nil => exact ⟨gap_valid j, .refl⟩
    | cons i w ih =>
      obtain ⟨hadm, hpath⟩ := ih
      let x := columnAfter (gap j) w
      change Admissible (reflect x i) ∧ Relation.ReflTransGen Down (reflect x i) (gap j)
      refine ⟨admissible_reflect hadm i, ?_⟩
      rcases lt_trichotomy (colSum (reflect x i)) (colSum x) with hlo | heq | hhi
      · have hd : Down x (reflect x i) := ⟨i, rfl, hlo⟩
        obtain ⟨y, hxy, hjy⟩ := down_confluent x hadm (.single hd) hpath
        have hey : y = gap j := (Relation.reflTransGen_iff_eq (gap_terminal j)).mp hjy
        simpa only [hey] using hxy
      · rw [equal_sum_reflection x i heq]
        exact hpath
      · exact hpath.head ⟨i, (reflect_twice x i).symm, hhi⟩

  have rises_from_gap_or_positive (j : Fin 5) {x y : Column}
      (hxy : Down x y) (hy : y = gap j ∨ ∀ i, 0 < y i) : ∀ i, 0 < x i := by
    obtain ⟨i, ey, hsize⟩ := hxy
    have ex : x = reflect y i := by rw [ey, reflect_twice]
    have hxi : y i < x i := by
      calc
        y i = colSum x - 2 * x i := by rw [ey, reflect_at]
        _ < x i := by rw [ey, colSum_reflect] at hsize; omega
    rcases hy with hgap | hp
    · rw [hgap] at ex hsize
      have hij : i = j := by
        by_contra! hne
        rw [ex, colSum_reflect, sum_gap] at hsize
        norm_num [gap, hne] at hsize
      subst i
      intro k
      rw [ex]
      by_cases hk : k = j
      · subst k
        rw [reflect_at, sum_gap]
        norm_num [gap]
      · rw [reflect_off _ hk]
        simp [gap, hk]
    · intro k
      by_cases hk : k = i
      · subst k
        exact (hp i).trans hxi
      · rw [ex, reflect_off _ hk]
        exact hp k

  have gap_path_good (j : Fin 5) {x : Column}
      (hpath : Relation.ReflTransGen Down x (gap j)) :
      x = gap j ∨ ∀ i, 0 < x i := by
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | head step _ ih => exact Or.inr (rises_from_gap_or_positive j step ih)

  /- Every gap in the orbit is either its starting column or strictly positive. -/
  have gap_orbit : GapOrbit := fun w j => gap_path_good j (gap_descends j w).2

  by_cases hb2 : b = 2
  · exact Or.inl hb2
  right
  obtain ⟨w, i, hb, hh⟩ := h
  have ho : 0 < columnAfter (gap 0) w i := by
    rcases gap_orbit w 0 with fixed | positive
    · by_cases hi : i = 0
      · subst i
        exact (hh ((fixed_gap_preserves_label w 0 weightedHeights fixed).trans (by decide))).elim
      · simp [fixed, gap, hi]
    · exact positive i
  have hn := gap_positive_of_changed_bend gap_orbit (w := w) (i := i) (j := 2) (by
    rw [hb, show bends 2 = 2 by decide]
    exact hb2)
  have hs := gap_positive_of_changed_bend gap_orbit (w := w) (i := i) (j := 1) (by
    rw [hb, show bends 1 = 2 by decide]
    exact hb2)
  have eo := outer_gap w i
  rw [hb] at eo
  have en := north_gap w i
  have es := south_gap w i
  omega

private theorem bend_residue (w : List (Fin 5)) (i : Fin 5) :
    columnAfter bends w i % 3 = 0 ∨ columnAfter bends w i % 3 = 2 := by
  have preserve (w : List (Fin 5)) : ∀ j, columnAfter bends w j % 3 = bends j % 3 := by
    induction w with
    | nil => intro j; rfl
    | cons i w ih =>
      have h0 := ih 0
      have h1 := ih 1
      have h2 := ih 2
      have h3 := ih 3
      have h4 := ih 4
      have seed : (bends 0 + bends 1 + bends 2 + bends 3 + bends 4) % 3 = 0 := by decide
      intro j
      by_cases hj : j = i
      · subst j
        simp only [columnAfter, reflect, Function.update_self]
        have hi := ih i
        omega
      · simpa [columnAfter, reflect, Function.update_of_ne hj] using ih j
  rw [preserve w i]
  exact (by decide : ∀ j : Fin 5, bends j % 3 = 0 ∨ bends j % 3 = 2) i

private theorem seed_offPlane : occursOffPlane 2 :=
  ⟨[], 1, by decide, by decide⟩

/-- Witnesses for the bends congruent to two, after the seed sphere. -/
def H1 : Prop := ∀ b : ℤ, 5 ≤ b → b % 3 = 2 → occursOffPlane b

/-- Witnesses for the positive multiples of three above the equatorial bend. -/
def H2 : Prop := ∀ b : ℤ, 6 ≤ b → b % 3 = 0 → occursOffPlane b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046160.main := by
  intro h1 h2 b
  constructor
  · intro hb
    have hlarge := offPlane_two_or_gt_three hb
    obtain ⟨w, i, rfl, _⟩ := hb
    exact ⟨by omega, by omega, bend_residue w i⟩
  · rintro ⟨hpos, hne, hzero | htwo⟩
    · exact h2 b (by omega) hzero
    · by_cases hb : b = 2
      · simpa only [hb] using seed_offPlane
      · exact h1 b (by omega) htwo

end OMA.R_oeis_a046160_R1
