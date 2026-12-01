import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Set

namespace NavierStokesMaximal

/-- Glue unique strong curves starting from fixed data. The bounded continuation
    hypothesis is in the form of the Fourier-symbol continuation theorem. -/
theorem strongCurveDichotomy {E : Type*} [Inhabited E]
    (Strong : ℝ → (ℝ → E) → Prop) (boundedAt : ℝ → E → Prop)
    (restrict : ∀ {a b F}, 0 ≤ a → a ≤ b → Strong b F → Strong a F)
    (unique : ∀ {a F G}, Strong a F → Strong a G → EqOn F G (Icc 0 a))
    (congr : ∀ {a F G}, 0 ≤ a → Strong a G → EqOn F G (Icc 0 a) → Strong a F)
    (starts : ∃ a > 0, ∃ F, Strong a F)
    (extend : ∀ {a F}, 0 ≤ a → Strong a F → ∃ b > a, ∃ G, Strong b G)
    (continueBounded : ∀ {a}, 0 < a →
      (∃ M : ℝ, ∀ s ∈ Icc 0 a, ∀ G, Strong s G →
        ∀ t ∈ Icc 0 s, boundedAt M (G t)) → ∃ G, Strong a G) :
    ∃ F, (∀ t ≥ 0, Strong t F) ∨
      ∃ a > 0, (∀ t ∈ Ico 0 a, Strong t F) ∧ (∀ G, ¬ Strong a G) ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 a, ¬ boundedAt M (F t) := by
  classical
  let F : ℝ → E := fun t =>
    if h : ∃ G, Strong t G then (Classical.choose h) t else default
  have glue {a : ℝ} (ha : 0 ≤ a) (hex : ∃ G, Strong a G) : Strong a F := by
    obtain ⟨G, hG⟩ := hex
    apply congr ha hG
    intro t ht
    have hGt : Strong t G := restrict ht.1 ht.2 hG
    have h : ∃ H, Strong t H := ⟨G, hGt⟩
    simpa only [F, dif_pos h] using
      unique (Classical.choose_spec h) hGt (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  let A : Set ℝ := {a | 0 ≤ a ∧ ∃ G, Strong a G}
  obtain ⟨a₀, ha₀, F₀, hF₀⟩ := starts
  have ha₀A : a₀ ∈ A := ⟨ha₀.le, F₀, hF₀⟩
  refine ⟨F, ?_⟩
  by_cases hbdd : BddAbove A
  · let a := sSup A
    have ha : 0 < a := ha₀.trans_le (le_csSup hbdd ha₀A)
    have hbefore : ∀ t ∈ Ico 0 a, Strong t F := by
      intro t ht
      obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup ⟨a₀, ha₀A⟩ ht.2
      obtain ⟨_, G, hG⟩ := hb
      exact glue ht.1 ⟨G, restrict ht.1 htb.le hG⟩
    have hends : ∀ G, ¬ Strong a G := by
      intro G hG
      obtain ⟨b, hba, H, hH⟩ := extend ha.le hG
      have hbA : b ∈ A := ⟨ha.le.trans hba.le, H, hH⟩
      exact (not_lt_of_ge (le_csSup hbdd hbA)) hba
    refine Or.inr ⟨a, ha, hbefore, hends, ?_⟩
    intro M
    by_contra h
    have hbound : ∀ t ∈ Ico 0 a, boundedAt M (F t) := by
      intro t ht
      by_contra hbad
      exact h ⟨t, ht, hbad⟩
    have hBeforeBound : ∀ s ∈ Icc 0 a, ∀ G, Strong s G →
        ∀ t ∈ Icc 0 s, boundedAt M (G t) := by
      intro s hs G hG t ht
      have hsa : s < a := lt_of_le_of_ne hs.2 (fun hsa => hends G (hsa ▸ hG))
      have hEq := unique (glue hs.1 ⟨G, hG⟩) hG ht
      rw [← hEq]
      exact hbound t ⟨ht.1, ht.2.trans_lt hsa⟩
    obtain ⟨G, hG⟩ := continueBounded ha ⟨M, hBeforeBound⟩
    exact hends G hG
  · refine Or.inl ?_
    intro t ht
    obtain ⟨b, hb, htb⟩ := not_bddAbove_iff.mp hbdd t
    obtain ⟨_, G, hG⟩ := hb
    exact glue ht ⟨G, restrict ht htb.le hG⟩

end NavierStokesMaximal

#print axioms NavierStokesMaximal.strongCurveDichotomy
