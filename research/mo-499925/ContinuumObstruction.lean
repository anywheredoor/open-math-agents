import Mathlib

/-!
# The Erdős–Hajnal graph at the continuum is not countably colorable

The ordered shift-graph construction is from Todorcevic, *Combinatorial
Dichotomies in Set Theory*, Proposition 8.14, with a separating binary
coordinate in place of a separating rational. The successor-cardinal
family used here is constructed by diagonalization.
-/

namespace EHContinuum

open Cardinal Set

private noncomputable def separator (A B : Set ℕ) : ℕ × Bool := by
  classical
  exact if h : ∃ k : ℕ, ((k ∈ A) ↔ (k ∈ B)) → False then
    (h.choose, decide (h.choose ∈ A))
  else (0, false)

private theorem separator_ne {A B C : Set ℕ} (hAB : A ≠ B) (hBC : B ≠ C) :
    separator A B ≠ separator B C := by
  classical
  have separated {X Y : Set ℕ} (h : X ≠ Y) :
      ∃ k : ℕ, ((k ∈ X) ↔ (k ∈ Y)) → False := by
    by_contra! h'
    exact h (Set.ext (fun k ↦ (h' k).1))
  have hab := separated hAB
  have hbc := separated hBC
  intro h
  rw [separator, dif_pos hab, separator, dif_pos hbc] at h
  have hk : hab.choose = hbc.choose := congrArg Prod.fst h
  have hb : decide (hab.choose ∈ A) = decide (hab.choose ∈ B) := by
    simpa only [← hk] using congrArg Prod.snd h
  exact hab.choose_spec (decide_eq_decide.mp hb)

/-- Functions into the naturals are adjacent if they are different along a whole tail. -/
def graph (T : Type*) [Preorder T] : SimpleGraph (T → ℕ) where
  Adj f g := ∃ t : T, ∀ s ≥ t, f s ≠ g s
  symm := ⟨fun _ _ ⟨t, ht⟩ ↦ ⟨t, fun s hs ↦ (ht s hs).symm⟩⟩
  loopless := ⟨fun f ⟨t, ht⟩ ↦ ht t le_rfl (rfl : f t = f t)⟩

/-- A countable coloring of all tail-different functions would color the shift graph
on the index set of any tail-different family of binary sequences. -/
theorem card_le_continuum_of_tailColoring {T I : Type} [LinearOrder T] [LinearOrder I]
    (family : I → T → Set ℕ)
    (hd : ∀ ⦃i j : I⦄, i < j → ∃ t : T, ∀ s ≥ t, family i s ≠ family j s)
    (color : (graph T).Coloring ℕ) : #I ≤ #(Set ℕ) := by
  let label (i j : I) := color (fun s ↦ Encodable.encode (separator (family i s) (family j s)))
  have shift : ∀ ⦃i j k : I⦄, i < j → j < k → label i j ≠ label j k := by
    intro i j k hij hjk
    obtain ⟨t, ht⟩ := hd hij
    obtain ⟨u, hu⟩ := hd hjk
    apply color.valid
    refine ⟨max t u, fun s hs hEq ↦ ?_⟩
    exact separator_ne (ht s ((le_max_left ..).trans hs)) (hu s ((le_max_right ..).trans hs))
      (Encodable.encode_injective hEq)
  let outgoing (i : I) : Set ℕ := {n | ∃ j, i < j ∧ label i j = n}
  have separates {i j : I} (hij : i < j) : outgoing i ≠ outgoing j := by
    intro h
    have hmem : label i j ∈ outgoing i := ⟨j, hij, rfl⟩
    rw [h] at hmem
    obtain ⟨k, hjk, he⟩ := hmem
    exact shift hij hjk he.symm
  exact mk_le_of_injective (fun i j h ↦
    (lt_trichotomy i j).resolve_left (fun hij ↦ separates hij h) |>.resolve_right
      (fun hji ↦ separates hji h.symm))

private abbrev Continuum : Cardinal := #(Set ℕ)
private abbrev Coord := Continuum.ord.ToType
private abbrev Index := (Order.succ Continuum).ord.ToType

private theorem coord_infinite : ℵ₀ ≤ #Coord := by
  rw [mk_ord_toType, ← mk_nat]
  exact mk_le_of_injective (f := fun n : ℕ ↦ ({n} : Set ℕ)) Set.singleton_injective

private noncomputable def predecessorEmbedding (i : Index) : Set.Iio i ↪ Coord := by
  have h := Cardinal.mk_Iio_lt i (by simp [Ordinal.type_toType])
  rw [mk_ord_toType] at h
  apply Classical.choice
  apply (Cardinal.le_def _ _).mp
  rw [mk_ord_toType]
  exact Order.lt_succ_iff.mp h

private theorem early_range_small (i : Index) (s : Coord)
    (prev : ∀ j < i, Coord → Coord) :
    #{x : Coord | ∃ j : Set.Iio i, predecessorEmbedding i j ≤ s ∧ prev j j.2 s = x}
      < #Coord := by
  let P := {j : Set.Iio i // predecessorEmbedding i j ≤ s}
  let f : P → Coord := fun j ↦ prev j.1 j.1.2 s
  have hr : {x : Coord | ∃ j : Set.Iio i, predecessorEmbedding i j ≤ s ∧ prev j j.2 s = x} =
      Set.range f := by
    ext x
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j, j.2, hx⟩⟩
  rw [hr]
  refine Cardinal.mk_range_le.trans_lt (?_ : #P < #Coord)
  have hEmbed : #P ≤ #(Set.Iic s) := by
    exact mk_le_of_injective (f := fun j : P ↦
      (⟨predecessorEmbedding i j.1, j.2⟩ : Set.Iic s)) (fun _ _ h ↦
      Subtype.ext ((predecessorEmbedding i).injective (congrArg Subtype.val h)))
  exact hEmbed.trans_lt (Cardinal.mk_Iic_lt s (by simp [Ordinal.type_toType]) coord_infinite)

private theorem exists_unused (i : Index) (prev : ∀ j < i, Coord → Coord) (s : Coord) :
    ∃ x : Coord, ∀ j : Set.Iio i, predecessorEmbedding i j ≤ s → x ≠ prev j j.2 s := by
  classical
  by_contra! h
  have hAll : {x : Coord | ∃ j : Set.Iio i, predecessorEmbedding i j ≤ s ∧ prev j j.2 s = x} =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j, hj, he⟩ := h x
    exact ⟨j, hj, he.symm⟩
  have hSmall := early_range_small i s prev
  rw [hAll, mk_univ] at hSmall
  exact (lt_irrefl _) hSmall

private noncomputable def diagonal : Index → Coord → Coord :=
  wellFounded_lt.fix (C := fun _ ↦ Coord → Coord)
    (fun i prev s ↦ (exists_unused i prev s).choose)

private theorem diagonal_diff {i j : Index} (hij : i < j) :
    ∃ t : Coord, ∀ s ≥ t, diagonal i s ≠ diagonal j s := by
  refine ⟨predecessorEmbedding j ⟨i, hij⟩, fun s hs ↦ ?_⟩
  have hEq : diagonal j =
      fun s ↦ (exists_unused j (fun k _ ↦ diagonal k) s).choose :=
    WellFounded.fix_eq ..
  rw [hEq]
  exact ((exists_unused j (fun k _ ↦ diagonal k) s).choose_spec ⟨i, hij⟩ hs).symm

/-- The Erdős–Hajnal graph on the initial ordinal of cardinality continuum
has no coloring by the natural numbers. -/
theorem no_tailColoring_at_continuum :
    ¬ Nonempty ((graph Coord).Coloring ℕ) := by
  intro ⟨color⟩
  have e : Coord ↪ Set ℕ := Classical.choice ((Cardinal.le_def _ _).mp (by simp [Coord]))
  have h := card_le_continuum_of_tailColoring (fun i s ↦ e (diagonal i s))
    (fun {_ _} hij ↦
      let ⟨t, ht⟩ := diagonal_diff hij
      ⟨t, fun s hs hEq ↦ ht s hs (e.injective hEq)⟩) color
  rw [mk_ord_toType] at h
  exact (Order.lt_succ Continuum).not_ge h

open MeasureTheory
open scoped ENNReal

/-- A presentation of a proper uniform sigma-complete ideal whose positive quotient
has the sigma-finite chain condition. Two positive sets are incompatible precisely
when their intersection lies in the ideal. -/
def HasUniformSigmaFiniteIdeal (T : Type) : Prop :=
  ∃ (I : Set (Set T)) (rank : ℕ → Set (Set T)),
    ∅ ∈ I ∧ Set.univ ∉ I ∧
    (∀ ⦃A B : Set T⦄, A ⊆ B → B ∈ I → A ∈ I) ∧
    (∀ A : ℕ → Set T, (∀ n, A n ∈ I) → (⋃ n, A n) ∈ I) ∧
    (∀ A : Set T, #A < #T → A ∈ I) ∧
    (⋃ n, rank n) = Iᶜ ∧
    (∀ n (A : ℕ → Set T), (∀ i, A i ∈ rank n) →
      ¬ Pairwise (fun i j ↦ A i ∩ A j ∈ I))

/-- A uniform probability measure on all subsets yields the ideal hypothesis
in Proposition 8.9, by grouping positive sets according to a lower mass bound. -/
theorem uniformSigmaFiniteIdeal_of_probability {T : Type}
    (μ : @Measure T ⊤) (hμ : μ Set.univ = 1)
    (smallNull : ∀ A : Set T, #A < #T → μ A = 0) :
    HasUniformSigmaFiniteIdeal T := by
  let _ : MeasurableSpace T := ⊤
  let I : Set (Set T) := {A | μ A = 0}
  let rank (n : ℕ) : Set (Set T) := {A | (n : ℝ≥0∞)⁻¹ < μ A}
  refine ⟨I, rank, measure_empty, ?_, ?_, ?_, smallNull, ?_, ?_⟩
  · change μ Set.univ ≠ 0
    rw [hμ]
    exact one_ne_zero
  · intro A B hAB hB
    exact measure_mono_null hAB hB
  · exact fun _ hA ↦ measure_iUnion_null hA
  · ext A
    rw [Set.mem_iUnion]
    change (∃ n : ℕ, (n : ℝ≥0∞)⁻¹ < μ A) ↔ μ A ≠ 0
    exact ⟨fun ⟨_, h⟩ ↦ ne_of_gt (zero_le.trans_lt h), ENNReal.exists_inv_nat_lt⟩
  · intro n A hA hd
    have hMass : ∑' i, μ (A i) = μ (⋃ i, A i) :=
      (measure_iUnion₀ hd (fun i ↦
        (@MeasurableSpace.measurableSet_top _ (A i)).nullMeasurableSet)).symm
    have hTop : (⊤ : ℝ≥0∞) ≤ ∑' i, μ (A i) := by
      calc
        ⊤ = ∑' _ : ℕ, (n : ℝ≥0∞)⁻¹ :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
        _ ≤ ∑' i, μ (A i) := ENNReal.tsum_le_tsum (fun i ↦ (hA i).le)
    have h : (⊤ : ℝ≥0∞) ≤ 1 := hTop.trans (hMass.le.trans ((measure_mono (subset_univ _)).trans_eq hμ))
    simp at h

/-- In a universe with a uniform probability measure on the continuum,
the ideal hypothesis of Proposition 8.9 holds and its conclusion fails. -/
theorem probability_counterexample
    (μ : @Measure Coord ⊤) (hμ : μ Set.univ = 1)
    (smallNull : ∀ A : Set Coord, #A < #Coord → μ A = 0) :
    HasUniformSigmaFiniteIdeal Coord ∧ ¬ Nonempty ((graph Coord).Coloring ℕ) :=
  ⟨uniformSigmaFiniteIdeal_of_probability μ hμ smallNull, no_tailColoring_at_continuum⟩

end EHContinuum

#print axioms EHContinuum.no_tailColoring_at_continuum
#print axioms EHContinuum.probability_counterexample
