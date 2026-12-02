import OMAStatements.S_mo_409188

/- The complex number (x²+y²) + 4iz packages the fourth power of the
Korányi gauge as its squared norm. Complex norm subadditivity proves the
gauge triangle inequality. The two strict comparisons are rational. -/

open ComplexConjugate
open OMA.S_mo_409188

namespace KoranyiProof

noncomputable def gauge (g : H) : ℝ := Real.sqrt (Real.sqrt (rho g))

noncomputable def horizontal (g : H) : ℂ := ⟨g.1, g.2.1⟩

noncomputable def mixed (g : H) : ℂ := ⟨g.1 ^ 2 + g.2.1 ^ 2, 4 * g.2.2⟩

private theorem mixed_mul (g h : H) :
    mixed (hmul g h) = mixed g + mixed h + 2 * (conj (horizontal g) * horizontal h) := by
  apply Complex.ext <;>
    simp [mixed, horizontal, hmul, Complex.mul_re, Complex.mul_im] <;> ring

private theorem gauge_eq (g : H) : gauge g = Real.sqrt ‖mixed g‖ := by
  unfold gauge
  rw [Complex.norm_def]
  congr 2
  unfold rho mixed Complex.normSq
  dsimp
  ring

private theorem horizontal_norm_le (g : H) :
    ‖horizontal g‖ ≤ Real.sqrt ‖mixed g‖ := by
  have hr : (mixed g).re ≤ ‖mixed g‖ := Complex.re_le_norm (mixed g)
  rw [Complex.norm_def, Complex.normSq]
  apply Real.sqrt_le_sqrt
  simpa [horizontal, mixed, pow_two] using hr

private theorem gauge_mul_le (g h : H) : gauge (hmul g h) ≤ gauge g + gauge h := by
  have hg := horizontal_norm_le g
  have hh := horizontal_norm_le h
  have hp := mul_le_mul hg hh (Complex.norm_nonneg _) (Real.sqrt_nonneg _)
  have hg2 := Real.sq_sqrt (Complex.norm_nonneg (mixed g))
  have hh2 := Real.sq_sqrt (Complex.norm_nonneg (mixed h))
  have hupper :
      ‖mixed (hmul g h)‖ ≤ ‖mixed g‖ + ‖mixed h‖ + 2 * ‖horizontal g‖ * ‖horizontal h‖ := by
    rw [mixed_mul]
    calc
      _ ≤ ‖mixed g + mixed h‖ + ‖(2 : ℂ) * (conj (horizontal g) * horizontal h)‖ :=
        Complex.norm_add_le' _ _
      _ ≤ _ := by
        rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj, Complex.norm_ofNat]
        linarith [Complex.norm_add_le' (mixed g) (mixed h)]
  have hs : ‖mixed (hmul g h)‖ ≤ (Real.sqrt ‖mixed g‖ + Real.sqrt ‖mixed h‖) ^ 2 := by
    nlinarith
  simp only [gauge_eq]
  exact (Real.sqrt_le_sqrt hs).trans (by
    rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])

private theorem assoc_step (a b c : H) : hmul (hmul a b) c = hmul a (hmul b c) := by
  apply Prod.ext
  · simp [hmul]; ring
  apply Prod.ext
  · simp [hmul]; ring
  · simp [hmul]; ring

private theorem unit_step (a : H) : hmul 0 a = a ∧ hmul a 0 = a := by
  rcases a with ⟨x, y, z⟩
  simp [hmul]

private theorem inverse_step (a : H) : hmul (hinv a) a = 0 ∧ hmul a (hinv a) = 0 := by
  rcases a with ⟨x, y, z⟩
  simp [hmul, hinv, Prod.ext_iff]
  ring

private theorem left_difference (a b c : H) :
    hmul (hinv (hmul a b)) (hmul a c) = hmul (hinv b) c := by
  apply Prod.ext
  · simp [hmul, hinv]
  apply Prod.ext
  · simp [hmul, hinv]
  · simp [hmul, hinv]; ring

private theorem diff_symm (a b : H) :
    rho (hmul (hinv a) b) = rho (hmul (hinv b) a) := by
  simp [rho, hmul, hinv]
  ring

private theorem rho_nonneg (a : H) : 0 ≤ rho a := by
  unfold rho
  positivity

private theorem gauge_zero (a : H) : gauge a = 0 ↔ a = 0 := by
  rw [gauge, Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (rho_nonneg _)]
  rcases a with ⟨x,y,z⟩
  simp only [rho, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor
  · intro hz
    have hz0 : z = 0 := by nlinarith [sq_nonneg (x ^ 2 + y ^ 2), sq_nonneg z]
    have hxy : x ^ 2 + y ^ 2 = 0 := by
      rw [hz0] at hz
      nlinarith [sq_nonneg (x ^ 2 + y ^ 2)]
    exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x], hz0⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

private theorem gauge_dil (t : ℝ) (ht : 0 < t) (a : H) :
    gauge (dil t a) = t * gauge a := by
  have h : rho (dil t a) = t ^ 4 * rho a := by
    simp [rho, dil]
    ring
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg _
  calc
    gauge (dil t a) = Real.sqrt (Real.sqrt ((t ^ 2) ^ 2 * rho a)) := by
      rw [gauge, h, ← pow_mul]
    _ = t * gauge a := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht2,
        Real.sqrt_mul ht2, Real.sqrt_sq ht.le]
      rfl

private theorem dilation_difference (t : ℝ) (a b : H) :
    hmul (hinv (dil t a)) (dil t b) = dil t (hmul (hinv a) b) := by
  apply Prod.ext
  · simp [hmul, hinv, dil]; ring
  apply Prod.ext
  · simp [hmul, hinv, dil]; ring
  · simp [hmul, hinv, dil]; ring

private theorem model : ModelChecks where
  assoc := assoc_step
  unit := unit_step
  inverse := inverse_step
  mul_smooth := by unfold hmul; fun_prop
  inv_smooth := by unfold hinv; fun_prop
  commutator_central := by
    intro a b c
    apply Prod.ext
    · simp [hmul, hinv]
    apply Prod.ext
    · simp [hmul, hinv]
    · simp [hmul, hinv]; ring
  metric_nonneg := fun _ _ => Real.sqrt_nonneg _
  metric_zero := by
    intro a b
    change gauge (hmul (hinv a) b) = 0 ↔ a = b
    rw [gauge_zero]
    constructor
    · intro h
      have hh := congrArg (hmul a) h
      rwa [← assoc_step, (inverse_step a).2, (unit_step b).1, (unit_step a).2, eq_comm] at hh
    · rintro rfl
      exact (inverse_step a).1
  metric_symm := by
    intro a b
    unfold Kdist
    rw [diff_symm a b]
  metric_triangle := by
    intro a b c
    let x := hmul (hinv a) b
    let y := hmul (hinv b) c
    have h : hmul x y = hmul (hinv a) c := by
      dsimp [x,y]
      rw [assoc_step, ← assoc_step b, (inverse_step b).2, (unit_step c).1]
    have hg := gauge_mul_le x y
    rw [h] at hg
    exact hg
  metric_left := by
    intro a b c
    unfold Kdist
    rw [left_difference]
  metric_continuous := by unfold Kdist rho hmul hinv; fun_prop
  dil_smooth := by unfold dil; fun_prop
  dil_mul := by
    intro t a b
    apply Prod.ext
    · simp [hmul, dil]; ring
    apply Prod.ext
    · simp [hmul, dil]; ring
    · simp [hmul, dil]; ring
  dil_one := by
    rintro ⟨x,y,z⟩
    simp [dil]
  dil_comp := by
    intro s t a
    apply Prod.ext
    · simp [dil]; ring
    apply Prod.ext
    · simp [dil]; ring
    · simp [dil]; ring
  homothety := by
    intro t ht a b
    change gauge (hmul (hinv (dil t a)) (dil t b)) = t * gauge (hmul (hinv a) b)
    rw [dilation_difference, gauge_dil t ht]

private theorem dist_strict {a b c d : H} (h : rho (hmul (hinv a) b) < rho (hmul (hinv c) d)) :
    Kdist a b < Kdist c d := by
  exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (rho_nonneg _) h)

private theorem scale_zero (t : ℝ) : dil t 0 = 0 := by
  simp [dil]

private theorem scales_commute (s t : ℝ) (a : H) :
    dil s (dil t a) = dil t (dil s a) := by
  rw [← model.dil_comp, mul_comm, model.dil_comp]

private theorem separated_cell (M : ℝ) (hM : 0 < M) :
    ∃ a g : H, M < Kdist 0 a ∧ Kdist 0 g < Kdist a g ∧
      Kdist a (dil (1 / 2) g) < Kdist 0 (dil (1 / 2) g) := by
  let a : H := (-1,0,-1)
  let g : H := (0,-2,-2)
  let s := M + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 1 < Kdist 0 a := by
    have hr : (1 : ℝ) < rho (hmul (hinv 0) a) := by norm_num [a, rho, hmul, hinv]
    have hfirst := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hr
    have hsecond := Real.sqrt_lt_sqrt (Real.sqrt_nonneg 1) hfirst
    simpa [Kdist] using hsecond
  have hinside : Kdist 0 g < Kdist a g := by
    apply dist_strict
    norm_num [a, g, rho, hmul, hinv]
  have houtside : Kdist a (dil (1 / 2) g) < Kdist 0 (dil (1 / 2) g) := by
    apply dist_strict
    norm_num [a, g, rho, hmul, hinv, dil]
  refine ⟨dil s a, dil s g, ?_, ?_, ?_⟩
  · rw [← scale_zero s, model.homothety s hs]
    have h := mul_lt_mul_of_pos_left ha hs
    dsimp [s] at h ⊢
    linarith
  · rw [← scale_zero s, model.homothety s hs, model.homothety s hs]
    exact mul_lt_mul_of_pos_left hinside hs
  · rw [scales_commute (1 / 2) s, ← scale_zero s, model.homothety s hs, model.homothety s hs]
    exact mul_lt_mul_of_pos_left houtside hs

end KoranyiProof

theorem OMA.solution : type_of% @OMA.S_mo_409188.main :=
  ⟨KoranyiProof.model, KoranyiProof.separated_cell⟩
