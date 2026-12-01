import FormalConjectures.Wikipedia.CollatzConjecture
import TriplingBinaryCover
import TriplingResidues
import UnitNearOne
import SmallerUnitRoutes
import CycleAnchorCompression
import MixedUnitRoutes
import CycleSlopeBalance
import MixedHarmonicCharge
import UnitFailureHarmonic
import RelativeResidueDiscrepancy
import FailureCubicPeak
import DyadicFrontierMass
import TriplingPrefixTransfer
import NearbyReverseFailure
import NearbyReverseResidues
import ConvergentDyadicCone
import TernaryConeRank
import TernaryFloorAlignedHalf
import TernaryFloorBinaryPrefixes
import TernaryFloorEarlyPrefixJoins
import TernaryRiseCorridor
import TernaryRiseAdaptiveFloor
import TernaryRiseScaledRestrictions
import ElevenRiseMixedExits
import TernaryFloorBeforeConsecutiveOdds
import ReverseFailureOddRun
import PureOddRunExits
import OddThenRiseExits
import OddThenRisePrefixJoins
import EighthPrefixReset
import TernaryAlternatingComparison
import AlternatingResetEighteenJoins
import RoundedTernaryRank
import RoundedReturnSearch
import RoundedTernaryDenominatorOne
import RoundedSmallDenominators
import RoundedDenominatorFour
import RoundedGapThresholds
import RoundedPowerPlusTwo
import RoundedPowerOneValuation
import RoundedPowerOneComparisons
import RoundedPowerOneEvenClasses
import RoundedPowerOneSecondClock
import RoundedPowerOneEarlierCenter
import RoundedPowerOneFiftyClock
import RoundedPowerOneTriplingRows
import MinusOneLiftClockDescent
import ShortCoreTriplingContinuation
import ShortCoreShadowObstruction
import ShortCoreShadowExit
import OppositeUnitOffsetDescent
import EvenOppositeOffsetCriterion
import OppositeOffsetBinaryPhase
import OddNineOffsetCriterion
import OddNineOffsetDescent
import OddNineHighPhase
import OddNineTernaryMultipleDescent
import OddNineHighUpper
import OddNineTriplingDescent
import OddNineTriplingPrefixes
import OddNineReverseLadder
import OddNineTripleFrontier
import OddNineShiftedPrefix
import OddGapCutoff
import OddGapSmallRoutes
import OddGapTernaryDescent
import OddGapModerateRoutes
import RoundedOddMajority
import RoundedExhaustion
import RoundedExhaustionPreimages
import RoundedShortClocks
import RoundedLateClock
import RoundedModerateTailCoverage
import RoundedThinPrefix
import PowerOffsetNinthTransition
import PowerOffsetSignedComparisons
import PowerOffsetHalfExit
import PowerOffsetLowComparison
import PowerOffsetDirectMeeting
import AlternatingRiseTermination
import AlternatingRiseExitCriterion
import FirstBandTripling
import MultistepResidueDiscrepancy
import OddCountFibreBounds
import DyadicAnchorMismatch
import SteeperFailurePeak
import ExpandingBranchDescent
import NativeInverseDescent
import NegativeShadowDescent
import CrestDoublingBridge
import ExtendedBandFailureCount
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases

/-!
The directed tripling criterion for the pinned ordinary Collatz conjecture.
-/

namespace CollatzResearch

open CollatzConjecture
open scoped BigOperators

def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, collatzStep^[k] n = 1

noncomputable def convergenceLabel (n : ℕ) : Bool := by
  classical
  exact if ReachesOne n then true else false

theorem convergenceLabel_true (n : ℕ) : convergenceLabel n = true ↔ ReachesOne n := by
  classical
  simp [convergenceLabel]

theorem convergenceLabel_false (n : ℕ) : convergenceLabel n = false ↔ ¬ ReachesOne n := by
  classical
  simp [convergenceLabel]

private theorem ordinary_step_preserves_reachability (n : ℕ) :
    ReachesOne n ↔ ReachesOne (collatzStep n) := by
  constructor
  · rintro ⟨k, trace⟩
    cases k with
    | zero =>
      have start : n = 1 := by simpa using trace
      subst n
      exact ⟨2, by decide⟩
    | succ k =>
      exact ⟨k, by simpa only [Function.iterate_succ_apply] using trace⟩
  · rintro ⟨k, trace⟩
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using trace⟩

private theorem convergenceLabel_step (n : ℕ) :
    convergenceLabel n = convergenceLabel (collatzStep n) := by
  classical
  by_cases start : ReachesOne n
  · have next := (ordinary_step_preserves_reachability n).mp start
    simp only [convergenceLabel, if_pos start, if_pos next]
  · have next : ¬ ReachesOne (collatzStep n) :=
      fun hit => start ((ordinary_step_preserves_reachability n).mpr hit)
    simp only [convergenceLabel, if_neg start, if_neg next]

private theorem convergenceLabel_half (n : ℕ) :
    convergenceLabel (2 * n) = convergenceLabel n := by
  have parity : Even (2 * n) := ⟨n, by omega⟩
  have step : collatzStep (2 * n) = n := by
    simp [collatzStep, parity]
  simpa only [step] using convergenceLabel_step (2 * n)

private theorem convergenceLabel_odd (n : ℕ) :
    convergenceLabel (2 * n + 1) = convergenceLabel (3 * n + 2) := by
  have parity : ¬ Even (2 * n + 1) := by rw [Nat.even_iff]; omega
  have step : collatzStep (2 * n + 1) = 2 * (3 * n + 2) := by
    simp only [collatzStep, if_neg parity]
    omega
  rw [convergenceLabel_step (2 * n + 1), step, convergenceLabel_half]

private theorem convergenceLabel_shortcut (n : ℕ) : convergenceLabel (shortcut n) = convergenceLabel n := by
  by_cases parity : n % 2 = 0
  · have step : shortcut n = collatzStep n := by
      have even : Even n := Nat.even_iff.mpr parity
      simp only [shortcut, collatzStep, if_pos parity, if_pos even]
    rw [step]
    exact (convergenceLabel_step n).symm
  · have n_eq : n = 2 * (n / 2) + 1 := by omega
    have target : shortcut n = 3 * (n / 2) + 2 := by simp only [shortcut, if_neg parity]; omega
    have edge := convergenceLabel_odd (n / 2)
    exact (congrArg convergenceLabel target).trans (edge.symm.trans (congrArg convergenceLabel n_eq.symm))

/-- Specialization of the finite harmonic charging bound to the basin
of the exact, ordinary Collatz map. -/
theorem convergence_mixed_harmonic_le (N : Nat) :
    mixedHarmonicPrefix convergenceLabel N ≤ (9 : ℚ) / 2 *
      disagreementHarmonicPrefix convergenceLabel (2 * N + 1) :=
  mixed_harmonic_prefix_le convergenceLabel convergenceLabel_half convergenceLabel_odd N

/-- For the pinned ordinary Collatz basin, odd failure weight is bounded
by the failure weight on cofactors coprime to six. -/
theorem convergence_odd_failure_harmonic_le : ∃ C : ℕ, ∀ N,
    oddFailureHarmonicPrefix convergenceLabel N ≤ (C : ℚ) *
      unitFailureHarmonicPrefix convergenceLabel (65 * N) := by
  obtain ⟨C, bound⟩ := odd_failure_harmonic_prefix_le
  exact ⟨C, bound convergenceLabel convergenceLabel_half convergenceLabel_odd⟩

noncomputable def nonconvergenceWeight (n : Nat) : ℚ :=
  if n = 0 ∨ convergenceLabel n = true then 0 else 1

private theorem nonconvergence_weight_counts (X : Nat) :
    labelPrefixCount nonconvergenceWeight X = (falseStartPrefix convergenceLabel X).card := by
  classical
  symm
  calc
    _ = ∑ _n ∈ falseStartPrefix convergenceLabel X, (1 : ℚ) := by simp
    _ = ∑ n ∈ Finset.range (X + 1), (if 0 < n ∧ convergenceLabel n = false then (1 : ℚ) else 0) := by
      simp only [falseStartPrefix, Finset.sum_filter]
    _ = _ := by
      unfold labelPrefixCount
      apply Finset.sum_congr rfl
      intro n _
      by_cases zero : n = 0 <;> cases color : convergenceLabel n <;>
        simp [nonconvergenceWeight, zero, color, Nat.pos_iff_ne_zero]

private theorem nonconvergence_weight_first_support {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    (∀ n, 0 ≤ nonconvergenceWeight n ∧ nonconvergenceWeight n ≤ 1) ∧
    (∀ n, nonconvergenceWeight (2 * n) = nonconvergenceWeight n) ∧
    (∀ n, nonconvergenceWeight (2 * n + 1) = nonconvergenceWeight (3 * n + 2)) ∧
    (∀ n, nonconvergenceWeight (shortcut n) = nonconvergenceWeight n) ∧
    nonconvergenceWeight n₀ = 1 ∧
    (∀ n < n₀, nonconvergenceWeight n = 0) ∧
    (∀ x < 2 * n₀, 3 * labelPrefixCount nonconvergenceWeight x ≤
      labelPrefixCount nonconvergenceWeight (2 * x + 1)) ∧
    6 ≤ labelPrefixCount nonconvergenceWeight (3 * n₀ + 2) := by
  have values (n : Nat) : 0 ≤ nonconvergenceWeight n ∧ nonconvergenceWeight n ≤ 1 := by
    unfold nonconvergenceWeight
    split <;> norm_num
  have halve (n : Nat) : nonconvergenceWeight (2 * n) = nonconvergenceWeight n := by
    simp [nonconvergenceWeight, convergenceLabel_half, show 2 * n = 0 ↔ n = 0 by omega]
  have odd (n : Nat) : nonconvergenceWeight (2 * n + 1) = nonconvergenceWeight (3 * n + 2) := by
    simp [nonconvergenceWeight, convergenceLabel_odd]
  have stable (n : Nat) : nonconvergenceWeight (shortcut n) = nonconvergenceWeight n := by
    have zero : shortcut n = 0 ↔ n = 0 := by
      unfold shortcut
      split <;> omega
    simp [nonconvergenceWeight, convergenceLabel_shortcut, zero]
  have first : nonconvergenceWeight n₀ = 1 := by
    simp [nonconvergenceWeight, show n₀ ≠ 0 by omega, (convergenceLabel_false n₀).mpr counterexample]
  have earlier (n : Nat) (positive : 0 < n) (below : n < n₀) : convergenceLabel n = true :=
    (convergenceLabel_true n).mpr (smaller n positive below)
  refine ⟨values, halve, odd, stable, first, ?_, ?_, ?_⟩
  · intro n below
    by_cases zero : n = 0
    · simp [nonconvergenceWeight, zero]
    · simp [nonconvergenceWeight, (convergenceLabel_true n).mpr (smaller n (by omega) below)]
  · intro x band
    simp only [nonconvergence_weight_counts]
    exact_mod_cast false_prefix_triples_through_double convergenceLabel convergenceLabel_half convergenceLabel_odd
      (by omega) band earlier
  · have initial : n₀ ∈ falseStartPrefix convergenceLabel n₀ :=
      Finset.mem_filter.mpr ⟨by simp, by omega, (convergenceLabel_false n₀).mpr counterexample⟩
    have positive := Finset.card_pos.mpr ⟨n₀, initial⟩
    have empty : falseStartPrefix convergenceLabel ((3 * n₀ + 1) / 4) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n member
      obtain ⟨in_range, pos, bad⟩ := Finset.mem_filter.mp member
      have below := Finset.mem_range.mp in_range
      rw [earlier n pos (by omega)] at bad
      contradiction
    have growth := first_false_band_growth convergenceLabel convergenceLabel_half convergenceLabel_odd
      (X := n₀) (by omega) (by omega) earlier
    rw [empty, Finset.card_empty, Nat.add_zero] at growth
    rw [nonconvergence_weight_counts]
    exact_mod_cast (show 6 ≤ (falseStartPrefix convergenceLabel (3 * n₀ + 2)).card by omega)

/-- One and two shortcut steps at a controlled maximizing cutoff force
relative residue excesses for the actual nonconvergent set. -/
theorem least_counterexample_two_step_discrepancy {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      ((351 : ℚ) / 1000 * labelPrefixCount nonconvergenceWeight ((3 * x + 1) / 2) <
        labelResidueTwoCount nonconvergenceWeight ((3 * x + 1) / 2)) ∧
      ((18 : ℚ) / 25 * labelPrefixCount nonconvergenceWeight ((3 * x + 2) / 4) <
          labelResiduePrefixCount nonconvergenceWeight 3 1 ((3 * x + 2) / 4) +
            labelResiduePrefixCount nonconvergenceWeight 3 2 ((3 * x + 2) / 4) ∨
        (3 : ℚ) / 25 * labelPrefixCount nonconvergenceWeight ((9 * x + 5) / 4) <
          labelResiduePrefixCount nonconvergenceWeight 9 8 ((9 * x + 5) / 4)) := by
  obtain ⟨values, halve, odd, stable, first, skip, growth, six⟩ :=
    nonconvergence_weight_first_support large counterexample smaller
  exact invariant_label_two_step_discrepancy_after_double nonconvergenceWeight
    values halve odd stable large first skip growth six

/-- At a controlled cutoff for a least counterexample, every shortcut
depth with enough width forces a relative ternary concentration. -/
theorem least_counterexample_multistep_discrepancy {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      ∀ k, 3 ≤ k → 8 * 2 ^ k ≤ x →
      ∀ penalty rate : ℚ, 0 ≤ penalty → 1 ≤ rate →
        rate * (17 / 48 : ℚ) * (1 + (26 / 15 : ℚ) * penalty) = 1 →
      ∃ r < 2 ^ k, 0 < oddSteps k r ∧
        let o := oddSteps k r
        let m := (3 : Nat) ^ o
        let y := shortcutBranchCutoff k r x
        7 * m ≤ y ∧
        ((9 / 10 : ℚ) * rate ^ k * penalty ^ o *
            labelPrefixCount nonconvergenceWeight y <
          (m : ℚ) * labelResiduePrefixCount nonconvergenceWeight m (((shortcut^[k]) r) % m) y) := by
  obtain ⟨values, halve, odd, stable, first, skip, growth, six⟩ :=
    nonconvergence_weight_first_support large counterexample smaller
  exact invariant_label_multistep_discrepancy_after_double nonconvergenceWeight
    values halve odd stable large first skip growth six

/-- Six shortcut steps force more than nine percent relative excess over
the uniform share of a genuine ternary image residue. -/
theorem least_counterexample_six_step_concentration {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x r, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧ r < 64 ∧ 0 < oddSteps 6 r ∧
      let m := (3 : Nat) ^ oddSteps 6 r
      let y := shortcutBranchCutoff 6 r x
      7 * m ≤ y ∧ (109 / 100 : ℚ) * labelPrefixCount nonconvergenceWeight y <
        (m : ℚ) * labelResiduePrefixCount nonconvergenceWeight m (((shortcut^[6]) r) % m) y := by
  obtain ⟨x, lower, upper, concentrations⟩ := least_counterexample_multistep_discrepancy large counterexample smaller
  obtain ⟨r, residue, positive, width, excess⟩ := concentrations 6 (by decide) (by omega)
    1 (720 / 697) (by norm_num) (by norm_num) (by norm_num)
  let y := shortcutBranchCutoff 6 r x
  have mass : 0 ≤ labelPrefixCount nonconvergenceWeight y := by
    apply Finset.sum_nonneg
    intro n _
    unfold nonconvergenceWeight
    split <;> norm_num
  have slack : (109 / 100 : ℚ) ≤ (9 / 10 : ℚ) * (720 / 697 : ℚ) ^ 6 * (1 : ℚ) ^ oddSteps 6 r := by
    norm_num
  exact ⟨x, r, lower, upper, residue, positive, width, (mul_le_mul_of_nonneg_right slack mass).trans_lt excess⟩

/-- A least counterexample forces a prefix where over three quarters of
the nonconvergent starts have at least three odd steps in the first six. -/
theorem least_counterexample_six_step_odd_majority {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      (3 / 4 : ℚ) * labelPrefixCount nonconvergenceWeight x <
        ∑ n ∈ (Finset.range (x + 1)).filter (fun n => 3 ≤ oddSteps 6 n), nonconvergenceWeight n := by
  obtain ⟨values, halve, odd, stable, first, skip, growth, six⟩ :=
    nonconvergence_weight_first_support large counterexample smaller
  obtain ⟨x, lower, upper, positive, peak, _⟩ :=
    invariant_label_controlled_peak nonconvergenceWeight values halve odd large first skip growth six
  have zero : labelPrefixCount nonconvergenceWeight 0 = 0 := by simp [labelPrefixCount, skip 0 (by omega)]
  exact ⟨x, lower, upper, six_step_odd_majority_at_peak nonconvergenceWeight (fun n => (values n).1)
    stable zero (by omega) positive peak⟩

/-- A controlled prefix of a hypothetical nonconvergent basin contains
positive relative mass on branches with at least four odd shortcuts in six steps. -/
theorem least_counterexample_six_step_expanding_mass {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 2 * n₀ ≤ x ∧ 6 ^ 7 * x ^ 4 ≤ (3 * n₀ + 2) ^ 11 ∧
      (7 / 1000 : ℚ) * labelPrefixCount nonconvergenceWeight x <
        ∑ n ∈ (Finset.range (x + 1)).filter (fun n => 4 ≤ oddSteps 6 n), nonconvergenceWeight n := by
  obtain ⟨values, _, _, stable, _, skip, growth, six⟩ :=
    nonconvergence_weight_first_support large counterexample smaller
  obtain ⟨x, lower, upper, positive, peak⟩ :=
    invariant_label_steeper_peak nonconvergenceWeight values large skip growth six
  have zero : labelPrefixCount nonconvergenceWeight 0 = 0 := by
    simp [labelPrefixCount, skip 0 (by omega)]
  exact ⟨x, lower, upper, six_step_expanding_mass_at_steeper_peak
    nonconvergenceWeight (fun n => (values n).1) stable zero (by omega) positive peak⟩

/-- A least counterexample forces a unit residue modulo nine to contain
over twelve percent of the nonconvergent starts at one of two cutoffs. -/
theorem least_counterexample_unit_residue_nine_excess {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x Y r, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      (Y = (3 * x + 2) / 4 ∨ Y = (9 * x + 5) / 4) ∧ r < 9 ∧ r % 3 ≠ 0 ∧
      (3 : ℚ) / 25 * labelPrefixCount nonconvergenceWeight Y <
        labelResiduePrefixCount nonconvergenceWeight 9 r Y := by
  obtain ⟨x, lower, upper, _, excess | excess⟩ :=
    least_counterexample_two_step_discrepancy large counterexample smaller
  · obtain ⟨r, small, unit, count⟩ := unit_residue_nine_excess nonconvergenceWeight _ excess
    exact ⟨x, _, r, lower, upper, Or.inl rfl, small, unit, count⟩
  · exact ⟨x, _, 8, lower, upper, Or.inr rfl, by decide, by decide, excess⟩

/-- The least positive counterexample forces a residue-two excess with a
maximizing cutoff between twice the least start and the initial growth bound. -/
theorem least_counterexample_relative_residue_discrepancy_after_double {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      (351 : ℚ) / 1000 * labelPrefixCount nonconvergenceWeight ((3 * x + 1) / 2) <
        labelResidueTwoCount nonconvergenceWeight ((3 * x + 1) / 2) := by
  obtain ⟨x, lower, upper, first, _⟩ := least_counterexample_two_step_discrepancy large counterexample smaller
  exact ⟨x, lower, upper, first⟩

/-- The least positive counterexample forces a residue-two excess at a
finite cutoff beyond the first band. -/
theorem least_counterexample_relative_residue_discrepancy_after_first_band {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 3 * n₀ ≤ 2 * x + 1 ∧ x ≤ n₀ ^ 3 ∧
      (351 : ℚ) / 1000 * labelPrefixCount nonconvergenceWeight ((3 * x + 1) / 2) <
        labelResidueTwoCount nonconvergenceWeight ((3 * x + 1) / 2) := by
  obtain ⟨x, later, upper, excess⟩ :=
    least_counterexample_relative_residue_discrepancy_after_double large counterexample smaller
  have scaled : 4 * (3 * n₀ + 2) ≤ 13 * n₀ := by omega
  have cubic : 64 * (3 * n₀ + 2) ^ 3 ≤ 2197 * n₀ ^ 3 := by
    simpa only [mul_pow, show (4 : Nat) ^ 3 = 64 by decide, show (13 : Nat) ^ 3 = 2197 by decide]
      using Nat.pow_le_pow_left scaled 3
  exact ⟨x, by omega, by omega, excess⟩

/-- A least positive counterexample to the pinned map forces a relative
residue-two excess at a finite cutoff. -/
theorem least_counterexample_relative_residue_discrepancy {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, n₀ ≤ x ∧ x ≤ n₀ ^ 3 ∧
      (351 : ℚ) / 1000 * labelPrefixCount nonconvergenceWeight ((3 * x + 1) / 2) <
        labelResidueTwoCount nonconvergenceWeight ((3 * x + 1) / 2) := by
  obtain ⟨x, later, upper, excess⟩ :=
    least_counterexample_relative_residue_discrepancy_after_first_band large counterexample smaller
  exact ⟨x, by omega, upper, excess⟩

private theorem shortcutHitsOne_sound {n t : Nat} (hit : shortcutHitsOne t n = true) : ReachesOne n := by
  obtain ⟨u, _, reaches⟩ := shortcutHitsOne_timed hit
  have invariant := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd u n
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  rw [reaches, base] at invariant
  exact (convergenceLabel_true _).mp invariant.symm

set_option maxRecDepth 1600 in
set_option maxHeartbeats 900000 in
private theorem small_shortcut_hits_one (block : Fin 16) :
    ∀ digit : Fin 32, shortcutHitsOne 91 (32 * block.val + digit.val + 1) = true := by
  fin_cases block <;> decide

private theorem small_shortcut_hit {n : Nat} (positive : 0 < n) (small : n < 500) :
    shortcutHitsOne 91 n = true := by
  have hit := small_shortcut_hits_one ⟨(n - 1) / 32, by omega⟩ ⟨(n - 1) % 32, by omega⟩
  change shortcutHitsOne 91 (32 * ((n - 1) / 32) + (n - 1) % 32 + 1) = true at hit
  rwa [show 32 * ((n - 1) / 32) + (n - 1) % 32 + 1 = n by omega] at hit

private theorem small_reaches_one {n : Nat} (positive : 0 < n) (small : n < 500) : ReachesOne n :=
  shortcutHitsOne_sound (small_shortcut_hit positive small)

private theorem exists_least_counterexample (failed : ∃ z, 0 < z ∧ ¬ ReachesOne z) :
    ∃ n₀, 500 ≤ n₀ ∧ ¬ ReachesOne n₀ ∧ (∀ n, 0 < n → n < n₀ → ReachesOne n) := by
  classical
  let least := Nat.find failed
  obtain ⟨positive, bad⟩ : 0 < least ∧ ¬ ReachesOne least := Nat.find_spec failed
  have large : 500 ≤ least := by
    by_contra! small
    exact bad (small_reaches_one positive small)
  refine ⟨least, large, bad, ?_⟩
  intro n npos below
  by_contra earlier
  exact Nat.find_min failed below ⟨npos, earlier⟩

private theorem nonconvergence_weight_zero (all : (type_of% @CollatzConjecture.collatz_conjecture))
    (n : Nat) : nonconvergenceWeight n = 0 := by
  by_cases h : n = 0
  · simp [nonconvergenceWeight, h]
  · simp [nonconvergenceWeight, (convergenceLabel_true n).mpr (all n (Nat.pos_of_ne_zero h))]

/-- Collatz is equivalent to an upper bound for the relative share of
residue two among the actual nonconvergent starts at every finite cutoff. -/
theorem exact_target_iff_residue_two_share :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    ∀ X, labelResidueTwoCount nonconvergenceWeight X ≤
      (351 : ℚ) / 1000 * labelPrefixCount nonconvergenceWeight X := by
  constructor
  · intro all X
    simp [labelResidueTwoCount, labelPrefixCount, nonconvergence_weight_zero all]
  · intro bound n positive
    by_contra failed
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    obtain ⟨x, _, _, excess⟩ := least_counterexample_relative_residue_discrepancy large least_failed smaller
    exact (not_lt_of_ge (bound ((3 * x + 1) / 2))) excess

/-- A uniform relative upper bound on every unit residue modulo nine is
equivalent to the pinned ordinary Collatz conjecture. -/
theorem exact_target_iff_unit_residue_nine_share :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ X r, r < 9 → r % 3 ≠ 0 → labelResiduePrefixCount nonconvergenceWeight 9 r X ≤
        (3 : ℚ) / 25 * labelPrefixCount nonconvergenceWeight X := by
  constructor
  · intro all X r _ _
    simp [labelResiduePrefixCount, labelPrefixCount, nonconvergence_weight_zero all]
  · intro bound n positive
    by_contra fails
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, fails⟩
    obtain ⟨_, Y, r, _, _, _, small, unit, excess⟩ :=
      least_counterexample_unit_residue_nine_excess large least_failed smaller
    exact (not_lt_of_ge (bound Y r small unit)) excess

/-- A uniform relative upper bound on six-step odd counts is equivalent
to the pinned ordinary Collatz conjecture. -/
theorem exact_target_iff_six_step_odd_share :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔ ∀ x,
      (∑ n ∈ (Finset.range (x + 1)).filter (fun n => 3 ≤ oddSteps 6 n), nonconvergenceWeight n) ≤
        (3 / 4 : ℚ) * labelPrefixCount nonconvergenceWeight x := by
  constructor
  · intro all x
    simp [labelPrefixCount, nonconvergence_weight_zero all]
  · intro bound n positive
    by_contra failed
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    obtain ⟨x, _, _, excess⟩ := least_counterexample_six_step_odd_majority large least_failed smaller
    exact (not_lt_of_ge (bound x)) excess

private theorem nonconvergence_weight_dyadic_mismatch {block x : Nat} (positive : 0 < block)
    (vanishes : ∀ n < block, nonconvergenceWeight n = 0) :
    labelDyadicMismatch nonconvergenceWeight block x =
      ∑ n ∈ (Finset.range (x + 1)).filter
        (fun n => convergenceLabel (n / block) = true), nonconvergenceWeight n := by
  simp only [labelDyadicMismatch, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases small : n < block
  · simp [vanishes n small]
  have parent : n / block ≠ 0 := by
    have one : 1 ≤ n / block := (Nat.le_div_iff_mul_le positive).mpr (by omega)
    omega
  by_cases converges : convergenceLabel (n / block) = true <;>
    simp [nonconvergenceWeight, parent, converges]

/-- At one controlled cutoff, a proportion at least `1 - 2⁻ʲ` of
nonconvergent starts have a convergent aligned anchor in blocks of size
`4^j`, provided the block size is at most the least counterexample. -/
theorem least_counterexample_dyadic_anchor_mismatch {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, 2 * n₀ ≤ x ∧ 36 * x ≤ (3 * n₀ + 2) ^ 3 ∧
      0 < labelPrefixCount nonconvergenceWeight x ∧
      (∀ j, 4 ^ j ≤ n₀ →
        (1 - (1 / 2 : ℚ) ^ j) * labelPrefixCount nonconvergenceWeight x ≤
          ∑ n ∈ (Finset.range (x + 1)).filter
            (fun n => convergenceLabel (n / (4 ^ j)) = true), nonconvergenceWeight n) ∧
      (3661 / 12500 : ℚ) * labelPrefixCount nonconvergenceWeight x ≤
        ∑ n ∈ (Finset.range (x + 1)).filter
          (fun n => convergenceLabel (n / 2) = true), nonconvergenceWeight n ∧
      (11 / 16 : ℚ) * labelPrefixCount nonconvergenceWeight x <
        ∑ n ∈ (Finset.range (x + 1)).filter
          (fun n => convergenceLabel (n / 256) = true ∧ 3 ≤ oddSteps 6 n), nonconvergenceWeight n := by
  obtain ⟨values, halve, odd, stable, first, skip, growth, six⟩ :=
    nonconvergence_weight_first_support large counterexample smaller
  obtain ⟨x, lower, upper, mass, peak, _⟩ :=
    invariant_label_controlled_peak nonconvergenceWeight values halve odd large first skip growth six
  have positive : 0 < x := by omega
  have binary (n : Nat) : nonconvergenceWeight n = 0 ∨ nonconvergenceWeight n = 1 := by
    unfold nonconvergenceWeight
    split <;> simp
  have zero := skip 0 (by omega)
  have dyadic (j : Nat) (block : 4 ^ j ≤ n₀) :
      (1 - (1 / 2 : ℚ) ^ j) * labelPrefixCount nonconvergenceWeight x ≤
        ∑ n ∈ (Finset.range (x + 1)).filter
          (fun n => convergenceLabel (n / (4 ^ j)) = true), nonconvergenceWeight n := by
    rw [← nonconvergence_weight_dyadic_mismatch (by positivity)
      (fun n below => skip n (lt_of_lt_of_le below block))]
    exact label_dyadic_mismatch_at_peak nonconvergenceWeight binary zero positive peak j
  refine ⟨x, lower, upper, mass, dyadic, ?_, ?_⟩
  · rw [← nonconvergence_weight_dyadic_mismatch (by decide) (fun n below => skip n (by omega))]
    exact label_adjacent_mismatch_at_peak nonconvergenceWeight binary zero positive peak
  · have mismatch := dyadic 4 (by norm_num; omega)
    norm_num at mismatch
    have zero_mass : labelPrefixCount nonconvergenceWeight 0 = 0 := by
      simp [labelPrefixCount, zero]
    have majority := six_step_odd_majority_at_peak nonconvergenceWeight (fun n => (values n).1)
      stable zero_mass (by omega) mass peak
    have intersection := label_prefix_intersection_le_loss nonconvergenceWeight
      (fun n => (values n).1) x (fun n => convergenceLabel (n / 256) = true)
      (fun n => 3 ≤ oddSteps 6 n)
    linarith

/-- A relative upper bound on aligned adjacent basin disagreement is
equivalent to the pinned ordinary Collatz conjecture. -/
theorem exact_target_iff_adjacent_anchor_share :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔ ∀ x,
      (∑ n ∈ (Finset.range (x + 1)).filter
        (fun n => convergenceLabel (n / 2) = true), nonconvergenceWeight n) ≤
        (29 / 100 : ℚ) * labelPrefixCount nonconvergenceWeight x := by
  constructor
  · intro all x
    simp [labelPrefixCount, nonconvergence_weight_zero all]
  · intro bound n positive
    by_contra failed
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    obtain ⟨x, _, _, mass, _, disagreement, _⟩ :=
      least_counterexample_dyadic_anchor_mismatch large least_failed smaller
    have gap := mul_lt_mul_of_pos_right
      (show (29 / 100 : ℚ) < 3661 / 12500 by norm_num) mass
    exact (not_lt_of_ge ((bound x).trans' disagreement)) gap

/-- The least counterexample forces a relative abundance of distinct
directed tripling failures in a finite range. -/
theorem least_counterexample_forces_many_tripling_failures {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      (falseStartPrefix convergenceLabel x).card <
        18 * (oddTriplingFailurePrefix convergenceLabel ((2 * x + 1) / 3)).card := by
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  exact least_false_forces_many_directed_failures convergenceLabel convergenceLabel_half convergenceLabel_odd
    one large ((convergenceLabel_false n₀).mpr counterexample)
    (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

/-- The primitive count sharpens the relative lower bound at the cubic maximum. -/
theorem least_counterexample_forces_tripling_failures_above_nine_twentieths {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      9 * (falseStartPrefix convergenceLabel x).card <
        20 * (oddTriplingFailurePrefix convergenceLabel ((2 * x + 1) / 3)).card := by
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  exact least_false_forces_tripling_failures_above_nine_twentieths
    convergenceLabel convergenceLabel_half convergenceLabel_odd one large
    ((convergenceLabel_false n₀).mpr counterexample)
    (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

/-- Near the first possible counterexample there are at least as many
distinct directed failures as nonconvergent starts. -/
theorem first_counterexample_band_le_tripling_failures {n₀ X : Nat}
    (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    (falseStartPrefix convergenceLabel X).card ≤
      (oddTriplingFailurePrefix convergenceLabel ((2 * X + 1) / 3)).card :=
  first_false_band_le_directed_failures convergenceLabel convergenceLabel_half convergenceLabel_odd
    least_pos band (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

/-- For the pinned map, only the unexcluded cofactors in the two bands
are needed for the first-counterexample count. -/
theorem first_counterexample_band_le_remaining_tripling {n₀ X : Nat}
    (least_pos : 1 < n₀) (band : 2 * X + 1 < 3 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) (depth clock period : Nat) :
    (falseStartPrefix convergenceLabel X).card ≤
      ((oddTriplingFailurePrefix convergenceLabel ((2 * X + 1) / 3)).filter
        (fun q => firstBandTriplingEligible n₀ X depth clock period q = true)).card :=
  first_false_band_le_remaining_tripling convergenceLabel convergenceLabel_half convergenceLabel_odd
    least_pos band (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))
    depth clock period

/-- The two orientations of mixed triples start in separated ranges for the
ordinary Collatz basin. -/
theorem least_counterexample_mixed_orientation_gap {n₀ : Nat}
    (least_pos : 1 < n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    (∀ m < (n₀ - 1) / 2, ¬ mixedTriple convergenceLabel m) ∧
      mixedTriple convergenceLabel ((n₀ - 1) / 2) ∧ convergenceLabel ((n₀ - 1) / 2) = true ∧
      ∀ m < 4 * n₀, mixedTriple convergenceLabel m → convergenceLabel m = true :=
  first_mixed_triple_orientation_gap convergenceLabel convergenceLabel_half convergenceLabel_odd
    least_pos ((convergenceLabel_false n₀).mpr counterexample)
    (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

/-- A relative upper bound on the finite count of directed failures is
equivalent to the pinned conjecture. -/
theorem exact_target_iff_directed_failure_count :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    ∀ x, 18 * (oddTriplingFailurePrefix convergenceLabel ((2 * x + 1) / 3)).card ≤
      (falseStartPrefix convergenceLabel x).card := by
  constructor
  · intro all x
    classical
    have empty : oddTriplingFailurePrefix convergenceLabel ((2 * x + 1) / 3) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q belongs
      obtain ⟨_, positive, _, fails⟩ := Finset.mem_filter.mp belongs
      have reaches := all (3 * q) (by omega)
      exact (convergenceLabel_false (3 * q)).mp fails.2 reaches
    simp [empty]
  · intro bound n positive
    by_contra failed
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    obtain ⟨x, _, _, excess⟩ := least_counterexample_forces_many_tripling_failures large least_failed smaller
    exact (not_lt_of_ge (bound x)) excess

/-- A uniform relative bound of nine twentieths on directed failures
would suffice for the exact target. -/
theorem exact_target_iff_nine_twentieths_tripling_failure_count :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    ∀ x, 20 * (oddTriplingFailurePrefix convergenceLabel ((2 * x + 1) / 3)).card ≤
      9 * (falseStartPrefix convergenceLabel x).card := by
  constructor
  · intro all x
    have empty : oddTriplingFailurePrefix convergenceLabel ((2 * x + 1) / 3) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q belongs
      obtain ⟨_, positive, _, fails⟩ := mem_oddTriplingFailurePrefix.mp belongs
      exact (convergenceLabel_false (3 * q)).mp fails.2 (all (3 * q) (by omega))
    simp [empty]
  · intro bound n positive
    by_contra failed
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    obtain ⟨x, _, _, excess⟩ :=
      least_counterexample_forces_tripling_failures_above_nine_twentieths large least_failed smaller
    exact (not_lt_of_ge (bound x)) excess

/-- The pinned conjecture is equivalent to excluding an adjacent
nonconvergent-to-convergent transition at an odd multiple of three. -/
theorem exact_target_iff_no_rising_boundary :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ k, k % 6 = 3 → ¬ (¬ ReachesOne k ∧ ReachesOne (k + 1)) := by
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
  simpa only [convergenceLabel_true, convergenceLabel_false, ReachesOne] using
    all_true_iff_no_rising_boundary convergenceLabel convergenceLabel_half convergenceLabel_odd base

/-- It suffices to transfer convergence from the upper unit offset to the
lower one on two explicit progressions of centers. -/
theorem exact_target_iff_opposite_offsets_on_two_progressions :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      (∀ a, a % 8 = 5 → ReachesOne (3 * a + 1) → ReachesOne (3 * a - 1)) ∧
      (∀ a, a % 12 = 7 → ReachesOne (3 * a + 1) → ReachesOne (3 * a - 1)) := by
  constructor
  · intro all
    constructor <;> intro a bits _ <;> exact all _ (by omega)
  · rintro ⟨first, second⟩
    apply exact_target_iff_no_rising_boundary.mpr
    intro n residue ⟨bad, good⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
    have at_next : convergenceLabel (6 * k + 4) = true := (convergenceLabel_true _).mpr good
    have failed : convergenceLabel (6 * k + 3) = false := (convergenceLabel_false _).mpr bad
    rcases rising_boundary_has_opposite_unit_offset_failure convergenceLabel convergenceLabel_half convergenceLabel_odd
      k at_next failed with direct | other
    · exact (convergenceLabel_false _).mp direct.1
        (first (8 * k + 5) (by omega) ((convergenceLabel_true _).mp direct.2))
    · have comparison := opposite_unit_offset_one_mod_eight convergenceLabel convergenceLabel_half convergenceLabel_odd (2 * k + 1)
      rw [show 8 * (2 * k + 1) + 1 = 16 * k + 9 by omega, show 6 * (2 * k + 1) + 1 = 12 * k + 7 by omega] at comparison
      have smaller := comparison.mp other
      exact (convergenceLabel_false _).mp smaller.1
        (second (12 * k + 7) (by omega) ((convergenceLabel_true _).mp smaller.2))

theorem exact_target_iff_opposite_offsets_on_one_mod_four :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ a, a % 4 = 1 → ReachesOne (3 * a + 1) → ReachesOne (3 * a - 1) := by
  constructor
  · intro all a bits _
    exact all _ (by omega)
  · intro implication
    apply exact_target_iff_no_rising_boundary.mpr
    intro n residue ⟨bad, good⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
    have reject {a : Nat} (bits : a % 4 = 1) (pair : OppositeUnitOffsetFailure convergenceLabel a) : False :=
      (convergenceLabel_false _).mp pair.1 (implication a bits ((convergenceLabel_true _).mp pair.2))
    rcases rising_boundary_has_opposite_unit_offset_failure convergenceLabel convergenceLabel_half convergenceLabel_odd k
      ((convergenceLabel_true _).mpr good) ((convergenceLabel_false _).mpr bad) with first | second
    · exact reject (by omega) first
    · exact reject (by omega) second

/-- Even centers alone suffice for the opposite-offset implication. -/
theorem exact_target_iff_even_opposite_offsets :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ a, 0 < a → a % 2 = 0 → ReachesOne (3 * a + 1) → ReachesOne (3 * a - 1) := by
  constructor
  · intro all a positive _ _
    exact all _ (by omega)
  · intro implication
    apply exact_target_iff_no_rising_boundary.mpr
    intro n residue ⟨bad, good⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
    have transfer (a : Nat) (positive : 0 < a) (even : a % 2 = 0)
        (upper : convergenceLabel (3 * a + 1) = true) : convergenceLabel (3 * a - 1) = true :=
      (convergenceLabel_true _).mpr (implication a positive even ((convergenceLabel_true _).mp upper))
    exact bad ((convergenceLabel_true _).mp
      (rising_boundary_converges_from_even_opposite_offsets convergenceLabel convergenceLabel_half convergenceLabel_odd
        transfer k ((convergenceLabel_true _).mpr good)))

/-- The even-center condition is an implication between inputs three apart. -/
theorem exact_target_iff_offset_three_mod_nine :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ n, n % 9 = 8 → ReachesOne (n + 3) → ReachesOne n := by
  constructor
  · intro all n residue _
    exact all _ (by omega)
  · intro implication
    apply exact_target_iff_even_opposite_offsets.mpr
    intro a positive even upper
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have k_pos : 0 < k := by omega
    have high := convergenceLabel_odd (3 * k)
    have low := convergenceLabel_odd (3 * k - 1)
    rw [show 2 * (3 * k) + 1 = 3 * (2 * k) + 1 by omega, show 3 * (3 * k) + 2 = (9 * k - 1) + 3 by omega] at high
    rw [show 2 * (3 * k - 1) + 1 = 3 * (2 * k) - 1 by omega, show 3 * (3 * k - 1) + 2 = 9 * k - 1 by omega] at low
    have next : ReachesOne ((9 * k - 1) + 3) := (convergenceLabel_true _).mp (high.symm.trans ((convergenceLabel_true _).mpr upper))
    exact (convergenceLabel_true _).mp (low.trans ((convergenceLabel_true _).mpr (implication _ (by omega) next)))

/-- Only the odd members of the residue class are needed. -/
theorem exact_target_iff_odd_offset_three_mod_nine :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ n, n % 18 = 17 → ReachesOne (n + 3) → ReachesOne n := by
  constructor
  · intro all n bits _
    exact all n (by omega)
  · intro odd_transfer
    apply exact_target_iff_offset_three_mod_nine.mpr
    intro n bits good
    obtain ⟨k, rfl⟩ : ∃ k, n = 9 * k + 8 := ⟨n / 9, by omega⟩
    have transfer (x : Nat) (residue : x % 18 = 17) (upper : convergenceLabel (x + 3) = true) :
        convergenceLabel x = true :=
      (convergenceLabel_true _).mpr (odd_transfer x residue ((convergenceLabel_true _).mp upper))
    exact (convergenceLabel_true _).mp
      (offset_nine_transfer_from_odd convergenceLabel convergenceLabel_half convergenceLabel_odd transfer k
        ((convergenceLabel_true _).mpr good))

/-- The least obstruction to the odd criterion avoids two strict descents
and a direct orbit join. Large binary factors force the surviving phase. -/
theorem counterexample_has_least_odd_offset_three
    (bad : ¬ (type_of% @CollatzConjecture.collatz_conjecture)) :
    ∃ n, n % 18 = 17 ∧ OffsetThreeFailure convergenceLabel n ∧
      (∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x) ∧
      n % 432 ≠ 53 ∧ n % 576 ≠ 467 ∧ n % 1152 ≠ 917 ∧
      ∀ h u, 0 < h → 0 < u → u % 2 = 1 → n + 1 = 9 * ((2 : Nat) ^ (h + 2) * u) →
        let T := (3 : Nat) ^ (h + 3) * u
        T % 4 = 1 ∧ ReachesOne (T / 4) ∧ ¬ ReachesOne (9 * (T / 4) + 2) := by
  classical
  have exists_failure : ∃ n, n % 18 = 17 ∧ OffsetThreeFailure convergenceLabel n := by
    by_contra none
    apply bad (exact_target_iff_odd_offset_three_mod_nine.mpr ?_)
    intro n bits upper
    by_contra lower
    exact none ⟨n, bits, (convergenceLabel_false _).mpr lower, (convergenceLabel_true _).mpr upper⟩
  let n := Nat.find exists_failure
  obtain ⟨bits, failure⟩ : n % 18 = 17 ∧ OffsetThreeFailure convergenceLabel n := Nat.find_spec exists_failure
  have least (x : Nat) (lower : x < n) (residue : x % 18 = 17) : ¬ OffsetThreeFailure convergenceLabel x :=
    fun other => Nat.find_min exists_failure lower ⟨residue, other⟩
  refine ⟨n, bits, failure, least, ?_, ?_, ?_, ?_⟩
  · intro residue
    have form : n = 432 * (n / 432) + 53 := by omega
    have descent := odd_offset_three_descent_fifty_three convergenceLabel convergenceLabel_half convergenceLabel_odd (n / 432)
    rw [← form] at descent
    exact least _ (by omega) (by omega) (descent.mp failure)
  · intro residue
    have form : n = 576 * (n / 576) + 467 := by omega
    have descent := odd_offset_three_descent_four_sixty_seven convergenceLabel convergenceLabel_half convergenceLabel_odd (n / 576)
    rw [← form] at descent
    exact least _ (by omega) (by omega) (descent.mp failure)
  · intro residue
    have form : n = 1152 * (n / 1152) + 917 := by omega
    have excluded := odd_offset_three_cannot_fail_nine_seventeen convergenceLabel convergenceLabel_half
      convergenceLabel_odd (n / 1152)
    rw [← form] at excluded
    exact excluded failure
  · intro h u depth u_pos u_odd factor
    obtain ⟨form, initial⟩ : n = 9 * ((2 : Nat) ^ (h + 2) * u) - 1 ∧
        OffsetThreeFailure convergenceLabel (9 * ((2 : Nat) ^ (h + 2) * u) - 1) := by
      have form : n = 9 * ((2 : Nat) ^ (h + 2) * u) - 1 := by omega
      exact ⟨form, form ▸ failure⟩
    rcases odd_offset_three_binary_phase convergenceLabel convergenceLabel_half convergenceLabel_odd u_pos u_odd initial
      with smaller | ⟨phase, good, fails⟩
    · let z := (2 : Nat) ^ h * u
      have z_pos : 0 < z := Nat.mul_pos (Nat.two_pow_pos _) u_pos
      have scale : (2 : Nat) ^ (h + 2) * u = 4 * z := by
        dsimp only [z]
        rw [pow_add]
        change (2 ^ h * 4) * u = _
        ac_rfl
      rw [scale] at form
      have two_dvd : 2 ∣ (2 : Nat) ^ h := by simpa only [pow_one] using Nat.pow_dvd_pow 2 depth
      have z_even : z % 2 = 0 := Nat.mod_eq_zero_of_dvd (two_dvd.trans (dvd_mul_right _ _))
      exact (least (9 * (3 * z) - 1) (by omega) (by omega) smaller).elim
    · exact ⟨phase, (convergenceLabel_true _).mp good, (convergenceLabel_false _).mp fails⟩

/-- A least failure in the odd progression has a block of convergent
dyadic ancestors and corresponding convergent ternary endpoints. -/
theorem least_odd_offset_three_ancestral_good {n j t u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (j_pos : 0 < j) (t_pos : 0 < t) (u_pos : 0 < u) (factor : n + 1 = 9 * ((2 : Nat) ^ (2 * j + t) * u)) :
    ReachesOne (n / (2 : Nat) ^ j) ∧ ReachesOne ((3 : Nat) ^ (j + t + 2) * u - 1) := by
  let z := (2 : Nat) ^ t * u
  let b := (3 : Nat) ^ j * z
  have z_pos : 0 < z := Nat.mul_pos (Nat.two_pow_pos _) u_pos
  have b_pos : 0 < b := Nat.mul_pos (Nat.pow_pos (by decide)) z_pos
  have z_dvd : 2 ∣ z := (show 2 ∣ (2 : Nat) ^ t by simpa only [pow_one] using Nat.pow_dvd_pow 2 t_pos).trans
    (dvd_mul_right _ _)
  have even : b % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right z_dvd _)
  have lower : 9 * b - 1 < n := by
    have scale : (2 : Nat) ^ (2 * j + t) * u = (4 : Nat) ^ j * z := by
      rw [pow_add (2 : Nat) (2 * j), pow_mul, Nat.mul_assoc]
      rfl
    have core : b < (4 : Nat) ^ j * z := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) j_pos.ne') z_pos
    have scaled := Nat.mul_lt_mul_of_pos_left core (by decide : 0 < 9)
    rw [scale] at factor
    omega
  obtain ⟨walk_upper, walk_ancestor, walk_end⟩ := odd_nine_ancestral_paths j t u u_pos
  have enlarged : n + 3 = 9 * ((2 : Nat) ^ (2 * j + t) * u) + 2 := by omega
  rw [← enlarged] at walk_upper
  have stable := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
  have b_upper : convergenceLabel (9 * b + 2) = true :=
    (congrArg convergenceLabel walk_upper).symm.trans ((stable _ _).trans failure.2)
  have b_lower : convergenceLabel (9 * b - 1) = true := by
    cases color : convergenceLabel (9 * b - 1) with
    | false =>
      exact (least _ lower (by omega) ⟨color, by rwa [show 9 * b - 1 + 3 = 9 * b + 2 by omega]⟩).elim
    | true => rfl
  have expanded : n = (2 : Nat) ^ j * (9 * ((2 : Nat) ^ (j + t) * u)) - 1 := by
    have split : 9 * ((2 : Nat) ^ (2 * j + t) * u) = 2 ^ j * (9 * (2 ^ (j + t) * u)) := by
      rw [show 2 * j + t = j + (j + t) by omega, pow_add (2 : Nat) j (j + t)]
      ac_rfl
    rw [split] at factor
    omega
  have p_pos : 0 < 9 * ((2 : Nat) ^ (j + t) * u) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) u_pos)
  have ancestor : n / (2 : Nat) ^ j = 9 * ((2 : Nat) ^ (j + t) * u) - 1 := by
    rw [expanded, div_of_one_below_multiple (Nat.two_pow_pos _) p_pos]
  constructor
  · rw [ancestor]
    exact (convergenceLabel_true _).mp ((stable _ _).symm.trans ((congrArg convergenceLabel walk_ancestor).trans b_lower))
  · exact (convergenceLabel_true _).mp ((congrArg convergenceLabel walk_end).symm.trans ((stable _ _).trans b_lower))

theorem least_odd_offset_three_high_phase_excludes_join_rows {n h u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (depth : 0 < h) (u_pos : 0 < u) (factor : n + 1 = 9 * ((2 : Nat) ^ (h + 2) * u)) :
    ∀ row ∈ oddNinePhaseOneJoinRows, ((3 : Nat) ^ (h + 3) * u) % 2 ^ row.1 ≠ row.2 := by
  let T := (3 : Nat) ^ (h + 3) * u
  have aligned : n + 1 = 9 * ((2 : Nat) ^ (2 * 1 + h) * u) := by
    rw [show 2 * 1 + h = h + 2 by omega]
    exact factor
  have good := (least_odd_offset_three_ancestral_good failure least (j := 1) (t := h) (by decide) depth u_pos aligned).2
  rw [show 1 + h + 2 = h + 3 by omega] at good
  change ReachesOne (T - 1) at good
  have lower_walk : (shortcut^[h + 2]) n = 3 * T - 1 := by
    have form : n = (2 : Nat) ^ (h + 2) * (9 * u) - 1 := by
      rw [show 9 * ((2 : Nat) ^ (h + 2) * u) = 2 ^ (h + 2) * (9 * u) by ac_rfl] at factor
      omega
    rw [form, all_odd_stretch (Nat.mul_pos (by decide) u_pos)]
    congr 1
    change 3 ^ (h + 2) * (9 * u) = 3 * (3 ^ (h + 3) * u)
    rw [show h + 3 = h + 2 + 1 by omega, pow_succ (3 : Nat) (h + 2)]
    change 3 ^ (h + 2) * (9 * u) = 3 * ((3 ^ (h + 2) * 3) * u)
    change 3 ^ (h + 2) * ((3 * 3) * u) = _
    ac_rfl
  intro row listed bits
  have join := odd_nine_phase_one_join listed bits
  have stable := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
  have lower_bad : convergenceLabel (3 * T - 1) = false :=
    (congrArg convergenceLabel lower_walk).symm.trans ((stable _ _).trans failure.1)
  have lower_good : convergenceLabel (3 * T - 1) = true :=
    (stable _ _).symm.trans ((congrArg convergenceLabel join).trans ((stable _ _).trans ((convergenceLabel_true _).mpr good)))
  exact Bool.noConfusion (lower_bad.symm.trans lower_good)

private theorem odd_nine_ternary_descendant_bounds (j : Nat) :
    107495424 * j + 107495459 < 113246208 * j + 113246207 ∧
      75497472 * j + 75497471 < 113246208 * j + 113246207 ∧
      (107495424 * j + 107495459) % 18 = 17 ∧ (75497472 * j + 75497471) % 18 = 17 := by
  refine ⟨Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) (by decide),
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) (by decide), ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, show 107495424 % 18 = 0 by decide]
    simp
  · rw [Nat.add_mod, Nat.mul_mod, show 75497472 % 18 = 0 by decide]
    simp

/-- Deep binary factors of a least odd obstruction have a cofactor
coprime to three. -/
theorem least_odd_offset_three_deep_binary_cofactor_unit {n H u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (depth : 22 ≤ H) (factor : n + 1 = 9 * ((2 : Nat) ^ H * u)) : u % 3 ≠ 0 := by
  intro divisible
  have multiple : 3 * (2 : Nat) ^ 22 ∣ 2 ^ H * u := by
    rw [Nat.mul_comm 3]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 depth) (Nat.dvd_iff_mod_eq_zero.mpr divisible)
  obtain ⟨v, product⟩ := multiple
  have positive : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at product
    rw [product] at factor
    omega
  obtain ⟨j, rfl⟩ : ∃ j, v = j + 1 := ⟨v - 1, by omega⟩
  have expanded : n + 1 = 113246208 * j + 113246208 := by
    rw [factor, product, show 3 * (2 : Nat) ^ 22 = 12582912 by decide]
    ring
  have form : n = 113246208 * j + 113246207 := by omega
  have initial : OffsetThreeFailure convergenceLabel (113246208 * j + 113246207) := form ▸ failure
  obtain ⟨first, second, first_bits, second_bits⟩ := odd_nine_ternary_descendant_bounds j
  rw [← form] at first second
  rcases odd_nine_high_ternary_multiple_descends convergenceLabel convergenceLabel_half convergenceLabel_odd j initial
    with smaller | smaller
  · exact least _ first first_bits smaller
  · exact least _ second second_bits smaller

private theorem odd_nine_high_upper_bounds (k : Nat) (positive : 0 < k) :
    107495424 * k + 35 < 150994944 * k - 1 ∧ 127401984 * k + 35 < 150994944 * k - 1 ∧
      (107495424 * k + 35) % 18 = 17 ∧ (127401984 * k + 35) % 18 = 17 := by
  have first : 36 < 43499520 * k := (by decide : 36 < 43499520).trans_le (Nat.le_mul_of_pos_right _ positive)
  have second : 36 < 23592960 * k := (by decide : 36 < 23592960).trans_le (Nat.le_mul_of_pos_right _ positive)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, show 107495424 % 18 = 0 by decide]
    simp
  · rw [Nat.add_mod, Nat.mul_mod, show 127401984 % 18 = 0 by decide]
    simp

/-- Below a least odd obstruction with deep binary divisibility, the
smaller upper arm converges without any ternary assumption on the core. -/
theorem least_odd_offset_three_high_upper_good {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 24 ∣ w) : ReachesOne (2 * w + 1) := by
  obtain ⟨k, scale⟩ := depth
  have k_pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at scale
    rw [scale, Nat.mul_zero] at factor
    omega
  have expanded : n + 1 = 150994944 * k := by
    rw [factor, scale, show (2 : Nat) ^ 24 = 16777216 by decide, ← Nat.mul_assoc]
  have start : convergenceLabel (150994944 * k + 2) = true := by
    rw [← expanded]
    simpa only [Nat.add_assoc] using failure.2
  have form : n = 150994944 * k - 1 := by omega
  obtain ⟨first, second, first_bits, second_bits⟩ := odd_nine_high_upper_bounds k k_pos
  rw [← form] at first second
  rcases odd_nine_high_upper_transfer convergenceLabel convergenceLabel_half convergenceLabel_odd k start
    with p | q | good
  · exact (least _ first first_bits p).elim
  · exact (least _ second second_bits q).elim
  · rw [scale, show (2 : Nat) ^ 24 = 16777216 by decide, ← Nat.mul_assoc]
    exact (convergenceLabel_true _).mp good

/-- With deep binary divisibility, the least residue-17 obstruction
forces a smaller odd failure of the same offset comparison. -/
theorem least_odd_offset_three_high_has_smaller_gap {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 24 ∣ w) :
    4 * w - 1 < n ∧ (4 * w - 1) % 2 = 1 ∧ OffsetThreeFailure convergenceLabel (4 * w - 1) := by
  have positive : 0 < w := by omega
  have first := convergenceLabel_odd (2 * w - 1)
  rw [show 2 * (2 * w - 1) + 1 = 4 * w - 1 by omega,
    show 3 * (2 * w - 1) + 2 = 6 * w - 1 by omega] at first
  have second := convergenceLabel_odd (3 * w - 1)
  rw [show 2 * (3 * w - 1) + 1 = 6 * w - 1 by omega,
    show 3 * (3 * w - 1) + 2 = n by omega] at second
  have upper := convergenceLabel_half (2 * w + 1)
  rw [show 2 * (2 * w + 1) = 4 * w - 1 + 3 by omega] at upper
  have good := least_odd_offset_three_high_upper_good failure least factor depth
  exact ⟨by omega, by omega, first.trans (second.trans failure.1),
    upper.trans ((convergenceLabel_true _).mpr good)⟩

private theorem odd_nine_even_seventeen_form {w : Nat} (even : w % 2 = 0) (residue : w % 27 = 17) :
    w = 54 * (w / 54) + 44 := by
  have low := Nat.mod_mod_of_dvd w (by decide : 27 ∣ 54)
  have parity := Nat.mod_mod_of_dvd w (by decide : 2 ∣ 54)
  have limit := Nat.mod_lt w (by decide : 0 < 54)
  omega

private theorem odd_nine_even_twenty_three_form {w : Nat} (even : w % 2 = 0) (residue : w % 81 = 23) :
    w = 162 * (w / 162) + 104 := by
  have low := Nat.mod_mod_of_dvd w (by decide : 81 ∣ 162)
  have parity := Nat.mod_mod_of_dvd w (by decide : 2 ∣ 162)
  have limit := Nat.mod_lt w (by decide : 0 < 162)
  omega

theorem least_odd_offset_three_high_coprime_avoids_seventeen {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 24 ∣ w) : w % 27 ≠ 17 := by
  intro residue
  have two_dvd : 2 ∣ (2 : Nat) ^ 24 := by decide
  have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd (two_dvd.trans depth)
  let j := w / 54
  have core : w = 54 * j + 44 := odd_nine_even_seventeen_form even residue
  have form : n = 486 * j + 395 := by omega
  obtain ⟨upper, lower⟩ := odd_nine_coprime_seventeen_paths convergenceLabel convergenceLabel_half convergenceLabel_odd j
  have g : ReachesOne (2 * w + 1) := least_odd_offset_three_high_upper_good failure least factor depth
  rw [core, show 2 * (54 * j + 44) + 1 = 108 * j + 89 by omega] at g
  rw [← form] at lower
  exact least _ (by omega) (by omega)
    ⟨lower.trans failure.1, by simpa only [Nat.add_assoc] using upper.symm.trans ((convergenceLabel_true _).mpr g)⟩

theorem least_odd_offset_three_high_coprime_avoids_twenty_three {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 24 ∣ w) : w % 81 ≠ 23 := by
  intro residue
  have two_dvd : 2 ∣ (2 : Nat) ^ 24 := by decide
  have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd (two_dvd.trans depth)
  let j := w / 162
  have core : w = 162 * j + 104 := odd_nine_even_twenty_three_form even residue
  have form : n = 1458 * j + 935 := by omega
  obtain ⟨upper, lower⟩ := odd_nine_coprime_twenty_three_paths convergenceLabel convergenceLabel_half convergenceLabel_odd j
  have g : ReachesOne (2 * w + 1) := least_odd_offset_three_high_upper_good failure least factor depth
  rw [core, show 2 * (162 * j + 104) + 1 = 324 * j + 209 by omega] at g
  rw [← form] at lower
  exact least _ (by omega) (by omega)
    ⟨lower.trans failure.1, by simpa only [Nat.add_assoc] using upper.symm.trans ((convergenceLabel_true _).mpr g)⟩

/-- In the five-modulo-eighty-one class the core itself converges. -/
theorem least_odd_offset_three_high_five_core_good {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 24 ∣ w) (residue : w % 81 = 5) : ReachesOne w := by
  have good := (convergenceLabel_true _).mpr (least_odd_offset_three_high_upper_good failure least factor depth)
  have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ (2 : Nat) ^ 24).trans depth)
  exact (convergenceLabel_true _).mp (odd_nine_five_high_core_label convergenceLabel convergenceLabel_half
    convergenceLabel_odd least factor even residue good)

/-- Four ternary classes of the deep odd gap-three obstruction force a
smaller failing odd triple whose cofactor converges. -/
theorem least_odd_offset_three_high_smaller_tripling {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 24 ∣ w)
    (residue : w % 27 = 8 ∨ w % 27 = 26 ∨ w % 81 = 77 ∨ w % 81 = 5) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧ ReachesOne q ∧ ¬ ReachesOne (3 * q) := by
  have good := (convergenceLabel_true _).mpr (least_odd_offset_three_high_upper_good failure least factor depth)
  have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ (2 : Nat) ^ 24).trans depth)
  obtain ⟨q, positive, odd, smaller, base, triple⟩ := odd_nine_high_smaller_tripling_labels
    convergenceLabel convergenceLabel_half convergenceLabel_odd failure.1 least factor even good residue
  exact ⟨q, positive, odd, smaller, (convergenceLabel_true _).mp base, (convergenceLabel_false _).mp triple⟩

/-- In the five-modulo-eighty-one class the smaller tripling failure has
two periodic progressions of convergent binary prefixes. -/
theorem least_odd_offset_three_high_five_tripling_prefixes {n w H u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (depth : 24 ≤ H) (residue : w % 81 = 5) :
    ∃ q, 27 * q + 23 = 64 * w ∧ q % 2 = 1 ∧ 5 * (3 * q) < 4 * n ∧ ReachesOne u ∧ ¬ ReachesOne (3 * q) ∧
      ∀ j ≤ H + 2, (j % 18 = 0 ∨ j % 18 = 17) → ReachesOne (q / (2 : Nat) ^ j) := by
  have divisible : (2 : Nat) ^ 24 ∣ w := power ▸ ((Nat.pow_dvd_pow 2 depth).trans (dvd_mul_right _ _))
  have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ (2 : Nat) ^ 24).trans divisible)
  have upper := (convergenceLabel_true _).mpr (least_odd_offset_three_high_upper_good failure least factor divisible)
  obtain ⟨q, scale, odd, smaller, _, base, failed⟩ := odd_nine_five_high_tripling_labels
    convergenceLabel convergenceLabel_half convergenceLabel_odd failure.1 least factor even residue upper
  have extended : 27 * q + 23 = (2 : Nat) ^ (H + 6) * u := by
    rw [scale, power, pow_add, show (2 : Nat) ^ 6 = 64 by decide]
    ac_rfl
  have compare {j : Nat} :=
    odd_nine_tripling_prefix_labels convergenceLabel convergenceLabel_half convergenceLabel_odd (j := j) extended
  have core : convergenceLabel u = true := by
    have at_zero := compare (j := 0) (by omega) (Or.inl (by decide))
    simp only [pow_zero, Nat.div_one] at at_zero
    exact at_zero.symm.trans base
  refine ⟨q, scale, odd, smaller, (convergenceLabel_true _).mp core, (convergenceLabel_false _).mp failed, ?_⟩
  intro j room bits
  exact (convergenceLabel_true _).mp ((compare room bits).trans core)

/-- A smaller failing triple has a nearby failing prefix with a convergent parent.
If it is at depth five, its own triple converges. -/
theorem least_odd_offset_three_high_five_triple_frontier {n w H u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (depth : 24 ≤ H) (residue : w % 81 = 5) :
    ∃ p, 9 * p + 23 = 64 * w ∧ ¬ ReachesOne p ∧ ReachesOne (p / 64) ∧
      (∀ j, 6 ≤ j → j ≤ H + 2 → (j % 6 = 0 ∨ j % 6 = 1) → ReachesOne (p / (2 : Nat) ^ j)) ∧
      (ReachesOne (p / 2) ∨ (¬ ReachesOne (p / 32) ∧ ReachesOne (3 * (p / 32)) ∧ 40 * (p / 32) < n)) := by
  obtain ⟨q, scale, _, _, good_u, bad, _⟩ :=
    least_odd_offset_three_high_five_tripling_prefixes failure least factor power depth residue
  let p := 3 * q
  have coordinate : 9 * p + 23 = 64 * w := by omega
  have divisible : (2 : Nat) ^ 24 ∣ w := power ▸ ((Nat.pow_dvd_pow 2 depth).trans (dvd_mul_right _ _))
  have four : 4 ∣ w := (by decide : 4 ∣ (2 : Nat) ^ 24).trans divisible
  have good_w := least_odd_offset_three_high_five_core_good failure least factor divisible residue
  obtain ⟨six, short⟩ := odd_nine_triple_short_prefix_labels convergenceLabel convergenceLabel_half
    convergenceLabel_odd coordinate four
  have bound : 9 * (p / 32) + 1 = 2 * w := by
    have form : p = 64 * (p / 64) + 33 := by omega
    omega
  have extended : 9 * p + 23 = (2 : Nat) ^ (H + 6) * u := by
    rw [coordinate, power, pow_add, show (2 : Nat) ^ 6 = 64 by decide]
    ac_rfl
  have deep_prefixes (j : Nat) (far : 6 ≤ j) (room : j ≤ H + 2) (bits : j % 6 = 0 ∨ j % 6 = 1) :
      ReachesOne (p / (2 : Nat) ^ j) := by
    have same := odd_nine_triple_periodic_prefix_label convergenceLabel convergenceLabel_half convergenceLabel_odd
      extended far room bits
    exact (convergenceLabel_true _).mp (same.trans ((convergenceLabel_true _).mpr good_u))
  refine ⟨p, coordinate, bad, (convergenceLabel_true _).mp (six.trans ((convergenceLabel_true _).mpr good_w)),
    deep_prefixes, ?_⟩
  cases color : convergenceLabel (w / 2 + 1) with
  | true =>
    have parent := (short 1 (by decide) (by decide)).trans color
    exact Or.inl ((convergenceLabel_true _).mp parent)
  | false =>
    have low := (short 5 (by decide) (by decide)).trans color
    have triple := odd_nine_triple_depth_five_triple_label convergenceLabel convergenceLabel_odd coordinate
    exact Or.inr ⟨(convergenceLabel_false _).mp low,
      (convergenceLabel_true _).mp (triple.trans ((convergenceLabel_true _).mpr good_w)), by omega⟩

/-- A failing depth-five prefix forces a smaller shifted failure or a
failed tripling more than fifteen times smaller than the original input. -/
theorem odd_nine_bad_fifth_has_shift_or_tripling {p w n : Nat}
    (coordinate : 9 * p + 23 = 64 * w) (depth : 32 ∣ w) (residue : w % 81 = 5)
    (factor : n + 1 = 9 * w) (bad : ¬ ReachesOne (p / 32)) :
    ¬ ReachesOne (w / 32 + 1) ∨
      ∃ s, s % 2 = 1 ∧ 81 * s = 16 * w + 1 ∧ 15 * (3 * s) < n ∧ ReachesOne s ∧ ¬ ReachesOne (3 * s) := by
  by_cases shifted : ReachesOne (w / 32 + 1)
  · right
    obtain ⟨s, odd, packed, triple, base⟩ := odd_nine_triple_depth_five_comparison convergenceLabel
      convergenceLabel_half convergenceLabel_odd coordinate depth residue
    have even : w % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ 32).trans depth)
    have large : 14 < w := by omega
    exact ⟨s, odd, packed, by omega, (convergenceLabel_true _).mp (base.trans ((convergenceLabel_true _).mpr shifted)),
      (convergenceLabel_false _).mp (triple.trans ((convergenceLabel_false _).mpr bad))⟩
  · exact Or.inl shifted

/-- The high binary phase forces a run of reverse-tripling failures, with a
convergent half and convergent triple at every site of the run. -/
theorem least_odd_offset_three_reverse_ladder {n w H u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (depth : 3 ≤ H) :
    ∀ i, i + 1 ≤ H →
      let x := (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1
      x % 8 = 7 ∧ ¬ ReachesOne x ∧ ReachesOne (x / 2) ∧ ReachesOne (3 * x) := by
  have w_pos : 0 < w := by omega
  have u_pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at power
    omega
  have aligned : n + 1 = 9 * ((2 : Nat) ^ (2 * 1 + (H - 2)) * u) := by
    rw [show 2 * 1 + (H - 2) = H by omega, ← power]
    exact factor
  have n_half := (least_odd_offset_three_ancestral_good failure least (j := 1) (t := H - 2)
    (by decide) (by omega) u_pos aligned).1
  simp only [pow_one] at n_half
  have even : w % 2 = 0 := by
    rw [power]
    have d : 2 ∣ (2 : Nat) ^ H := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ H)
    exact Nat.mod_eq_zero_of_dvd (d.trans (dvd_mul_right _ _))
  have first := convergenceLabel_odd (w - 1)
  rw [show 2 * (w - 1) + 1 = 2 * w - 1 by omega, show 3 * (w - 1) + 2 = 3 * w - 1 by omega] at first
  have second := convergenceLabel_odd (3 * (w / 2) - 1)
  rw [show 2 * (3 * (w / 2) - 1) + 1 = 3 * w - 1 by omega,
    show 3 * (3 * (w / 2) - 1) + 2 = n / 2 by omega] at second
  have good : convergenceLabel (2 * w - 1) = true := first.trans (second.trans ((convergenceLabel_true _).mpr n_half))
  have bad_first := convergenceLabel_odd (2 * w - 1)
  rw [show 2 * (2 * w - 1) + 1 = 4 * w - 1 by omega, show 3 * (2 * w - 1) + 2 = 6 * w - 1 by omega] at bad_first
  have bad_second := convergenceLabel_odd (3 * w - 1)
  rw [show 2 * (3 * w - 1) + 1 = 6 * w - 1 by omega, show 3 * (3 * w - 1) + 2 = n by omega] at bad_second
  have bad : convergenceLabel (4 * w - 1) = false := bad_first.trans (bad_second.trans failure.1)
  intro i clock
  let t := H + 1 - i
  have upper : i + t = H + 1 := by omega
  have a : (2 : Nat) ^ (i + t) * u = 2 * w := by rw [upper, pow_succ', Nat.mul_assoc, ← power]
  have b : (2 : Nat) ^ (i + t + 1) * u = 4 * w := by
    rw [pow_succ', Nat.mul_assoc, a]
    omega
  obtain ⟨bits, fail, parent, triple⟩ := odd_run_reverse_tripling convergenceLabel convergenceLabel_half
    convergenceLabel_odd (i := i) (t := t) u_pos (by omega) (by rwa [b]) (by rwa [a])
  have exponent : t + 1 = H + 2 - i := by omega
  rw [exponent] at bits fail parent triple
  exact ⟨bits, (convergenceLabel_false _).mp fail, (convergenceLabel_true _).mp parent, (convergenceLabel_true _).mp triple⟩

/-- The earlier good ancestor block transports to every site on the
reverse tripling run that still has sufficient binary precision. -/
theorem least_odd_offset_three_reverse_ladder_good_ancestors {n w H u i j : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u)
    (positive : 0 < j) (depth : 2 * j + 1 ≤ H) (room : i + j ≤ H + 2) :
    ReachesOne (((2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1) / 2 ^ j) := by
  have u_pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at power
    omega
  have aligned : n + 1 = 9 * ((2 : Nat) ^ (2 * j + (H - 2 * j)) * u) := by
    rwa [show 2 * j + (H - 2 * j) = H by omega, ← power]
  have original := (least_odd_offset_three_ancestral_good failure least positive (by omega) u_pos aligned).1
  have coordinate : 2 ^ j * ((2 : Nat) ^ (H - j) * (3 ^ 2 * u)) = 9 * w := by
    rw [← Nat.mul_assoc, ← pow_add, show j + (H - j) = H by omega,
      show (3 : Nat) ^ 2 = 9 by decide, power]
    ac_rfl
  have form : n = 2 ^ j * ((2 : Nat) ^ (H - j) * (3 ^ 2 * u)) - 1 := by rw [coordinate]; omega
  have suffix_pos : 0 < (2 : Nat) ^ (H - j) * (3 ^ 2 * u) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide) u_pos)
  rw [form, div_of_one_below_multiple (Nat.two_pow_pos _) suffix_pos] at original
  have starting := odd_run_label_eq convergenceLabel convergenceLabel_half convergenceLabel_odd
    (i := 2) (t := H - j) u_pos
  rw [show 2 + (H - j) = H + 2 - j by omega] at starting
  have carried := odd_run_prefix_label_eq convergenceLabel convergenceLabel_half convergenceLabel_odd
    (i := i) (j := j) (t := H + 2 - i - j) u_pos
  rw [show H + 2 - i - j + j = H + 2 - i by omega,
    show i + (H + 2 - i - j) = H + 2 - j by omega] at carried
  exact (convergenceLabel_true _).mp (carried.trans (starting.trans ((convergenceLabel_true _).mpr original)))

/-- A least odd gap-three failure forces convergence of all positive starts
below a fixed fraction of that failure. -/
theorem least_odd_offset_three_converges_below_cutoff {n m : Nat}
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (room : 687 * m < n) : ∀ x, 0 < x → x ≤ m → ReachesOne x := by
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
  have ranked (x : Nat) (bits : x % 18 = 17) (bound : x ≤ 687 * m)
      (good : convergenceLabel (x + 3) = true) : convergenceLabel x = true := by
    cases shade : convergenceLabel x with
    | true => rfl
    | false => exact (least x (bound.trans_lt room) bits ⟨shade, good⟩).elim
  intro x positive cap
  exact (convergenceLabel_true x).mp (all_true_through_of_bounded_odd_gap convergenceLabel convergenceLabel_half
    convergenceLabel_odd base m ranked x positive cap)

/-- The exact rank is slightly sharper than the homogeneous cutoff. -/
theorem least_odd_offset_three_converges_at_direct_rank {n m : Nat}
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (room : 229 * (8 * m + 1) < 3 * n) : ∀ x, 0 < x → x ≤ m → ReachesOne x := by
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
  have ranked (x : Nat) (bits : x % 18 = 17) (bound : 3 * x ≤ 229 * (8 * m + 1))
      (good : convergenceLabel (x + 3) = true) : convergenceLabel x = true := by
    cases shade : convergenceLabel x with
    | true => rfl
    | false => exact (least x (by omega) bits ⟨shade, good⟩).elim
  intro x positive cap
  exact (convergenceLabel_true x).mp (all_true_through_of_direct_gap_rank convergenceLabel convergenceLabel_half
    convergenceLabel_odd base m ranked x positive cap)

private theorem convergenceLabel_dyadic_lift (s x : Nat) :
    convergenceLabel ((2 : Nat) ^ s * x) = convergenceLabel x := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ' (2 : Nat), Nat.mul_assoc, convergenceLabel_half, ih]

/-- The cutoff forces convergence of small multiples of the cofactor and of their dyadic lifts. -/
theorem least_odd_offset_three_core_multiples_converge {n w H u a j : Nat}
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u)
    (positive : 0 < a) (margin : 687 * a + 2 ≤ 9 * (2 : Nat) ^ H) :
    ReachesOne ((2 : Nat) ^ j * (a * u)) := by
  have u_pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at power
    omega
  have bound := Nat.mul_le_mul_right u margin
  rw [Nat.add_mul, Nat.mul_assoc 687 a u, Nat.mul_assoc 9, ← power, ← factor] at bound
  have two : 2 ≤ 2 * u := (Nat.le_mul_of_pos_right _ u_pos)
  have room : 687 * (a * u) < n := by omega
  have small := least_odd_offset_three_converges_below_cutoff least room _ (Nat.mul_pos positive u_pos) le_rfl
  exact (convergenceLabel_true _).mp ((convergenceLabel_dyadic_lift j (a * u)).trans
    ((convergenceLabel_true _).mpr small))

/-- High binary divisibility forces the whole core to converge in every ternary class. -/
theorem least_odd_offset_three_large_binary_core_converges {n w H u : Nat}
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (depth : 7 ≤ H) : ReachesOne w := by
  have margin : 687 * 1 + 2 ≤ 9 * (2 : Nat) ^ H :=
    (by decide : 687 * 1 + 2 ≤ 9 * (2 : Nat) ^ 7).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) depth))
  simpa only [Nat.one_mul, ← power] using
    (least_odd_offset_three_core_multiples_converge (j := H) least factor power (by decide) margin)

/-- Five further ternary classes are excluded by paths starting below the quantitative cutoff. -/
theorem least_odd_offset_three_avoids_deep_ternary_classes {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (depth : (2 : Nat) ^ 26 ∣ w) :
    w % 2187 ≠ 1427 ∧ w % 2187 ≠ 1019 ∧ w % 6561 ≠ 2845 ∧ w % 6561 ≠ 4130 ∧ w % 6561 ≠ 4847 := by
  have ranked (x : Nat) (size : x < n) (bits : x % 18 = 17)
      (good : convergenceLabel (x + 3) = true) : convergenceLabel x = true := by
    cases shade : convergenceLabel x with
    | true => rfl
    | false => exact (least x size bits ⟨shade, good⟩).elim
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
  have reject (bits : w % 2187 = 1427 ∨ w % 2187 = 1019 ∨ w % 6561 = 2845 ∨ w % 6561 = 4130 ∨ w % 6561 = 4847) :
      False := by
    have good := odd_gap_converges_on_small_route_classes convergenceLabel convergenceLabel_half convergenceLabel_odd
      base factor depth bits ranked
    exact Bool.noConfusion (failure.1.symm.trans good)
  exact ⟨fun first => reject (Or.inl first), fun second => reject (Or.inr (Or.inl second)),
    fun third => reject (Or.inr (Or.inr (Or.inl third))), fun fourth => reject (Or.inr (Or.inr (Or.inr (Or.inl fourth)))),
    fun fifth => reject (Or.inr (Or.inr (Or.inr (Or.inr fifth))))⟩

/-- The ternary factor gives an exact residue obstruction at any depth at
which the remaining core lies below the least-failure cutoff. -/
theorem least_odd_offset_three_ternary_descent_guard {n w H k u : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (3 : Nat) ^ k * ((2 : Nat) ^ H * u))
    (depth : 2 ≤ k) (scale : 689 ≤ 9 * ((3 : Nat) ^ k * (2 : Nat) ^ H)) :
    (((2 : Nat) ^ (k + 3)) * ((2 : Nat) ^ H * u)) % 9 ≠ 1 := by
  intro residue
  have u_pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero, Nat.mul_zero] at power
    omega
  have expanded : n + 1 = (9 * ((3 : Nat) ^ k * (2 : Nat) ^ H)) * u := by
    rw [factor, power]
    ac_rfl
  have bound := Nat.mul_le_mul_right u scale
  rw [← expanded] at bound
  have small : 687 * u < n := by omega
  have core_good := (convergenceLabel_true _).mpr
    (least_odd_offset_three_converges_below_cutoff least small u u_pos le_rfl)
  obtain ⟨smaller, bits, upper, comparison⟩ := odd_gap_ternary_descent_data convergenceLabel convergenceLabel_half
    convergenceLabel_odd (power ▸ factor) (Nat.mul_pos (Nat.two_pow_pos _) u_pos) depth residue
  refine least _ smaller bits ⟨comparison.trans failure.1, ?_⟩
  rw [upper, ← Nat.mul_assoc, ← pow_add, convergenceLabel_dyadic_lift]
  exact core_good

/-- Four ternary factors suffice for the residue obstruction with no extra binary hypothesis. -/
theorem least_odd_offset_three_high_ternary_descent_guard {n w k z : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (3 : Nat) ^ k * z) (depth : 4 ≤ k) :
    (((2 : Nat) ^ (k + 3)) * z) % 9 ≠ 1 := by
  have margin : 689 ≤ 9 * (3 : Nat) ^ k :=
    (by decide : 689 ≤ 9 * (3 : Nat) ^ 4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) depth))
  simpa only [pow_zero, Nat.one_mul, Nat.mul_one] using
    (least_odd_offset_three_ternary_descent_guard (H := 0) failure least factor
      (by simpa only [pow_zero, Nat.one_mul] using power) (by omega)
      (by simpa only [pow_zero, Nat.mul_one] using margin))

/-- The two ternary factors in nine combine with fourteen from the core
to put the fully compressed input below the exact rank cutoff. -/
theorem least_odd_offset_three_ternary_factor_bound {n w : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) : ¬ (3 : Nat) ^ 14 ∣ w := by
  intro depth
  obtain ⟨z, power⟩ := depth
  have z_pos : 0 < z := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at power
    omega
  let m := (2 : Nat) ^ 16 * z - 1
  have aligned : n + 1 = (3 : Nat) ^ 16 * z := by
    rw [factor, power, ← Nat.mul_assoc, show 9 * (3 : Nat) ^ 14 = (3 : Nat) ^ 16 by decide]
  have linked := odd_gap_full_ternary_compression_label convergenceLabel convergenceLabel_half convergenceLabel_odd
    aligned z_pos
  have n_size : n + 1 = 43046721 * z := by rwa [show (3 : Nat) ^ 16 = 43046721 by decide] at aligned
  have m_form : m = 65536 * z - 1 := by dsimp only [m]; rw [show (2 : Nat) ^ 16 = 65536 by decide]
  have m_pos : 0 < m := by omega
  have room : 229 * (8 * m + 1) < 3 * n := by omega
  have good := (convergenceLabel_true m).mpr (least_odd_offset_three_converges_at_direct_rank least room m m_pos le_rfl)
  exact Bool.noConfusion (good.symm.trans (linked.trans failure.1))

/-- A checked residue exclusion can be applied to a compressed failing input.
Every comparison in the certificate then stays below the original failure. -/
theorem least_odd_offset_three_compressed_route_impossible {n w k z : Nat} (route : CutoffResidueRoute)
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (3 : Nat) ^ k * z)
    (depth : (2 : Nat) ^ route.depth ∣ (2 : Nat) ^ k * z)
    (residue : ((2 : Nat) ^ k * z) % route.modulus = route.residue) : False := by
  have z_pos : 0 < z := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at power
    omega
  let v := (2 : Nat) ^ k * z
  let m := 9 * v - 1
  have v_pos : 0 < v := Nat.mul_pos (Nat.two_pow_pos _) z_pos
  have aligned : m + 1 = 9 * v := by omega
  obtain ⟨_, bound, comp⟩ := odd_gap_ternary_compression_data convergenceLabel convergenceLabel_half
    convergenceLabel_odd (power ▸ factor) z_pos
  have ranked (x : Nat) (size : x < m) (bits : x % 18 = 17)
      (good : convergenceLabel (x + 3) = true) : convergenceLabel x = true := by
    cases shade : convergenceLabel x with
    | true => rfl
    | false => exact (least x (size.trans_le bound) bits ⟨shade, good⟩).elim
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
  have good := cutoff_residue_route_converges convergenceLabel convergenceLabel_half convergenceLabel_odd
    base route aligned depth residue ranked
  exact Bool.noConfusion (good.symm.trans (comp.trans failure.1))

/-- All checked short-depth residue exclusions apply after any legal ternary compression. -/
theorem least_odd_offset_three_rejects_moderate_compression_routes {n w k z : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (3 : Nat) ^ k * z) :
    moderateCutoffRoutes.any (cutoffResidueMatches ((2 : Nat) ^ k * z)) = false := by
  cases hit : moderateCutoffRoutes.any (cutoffResidueMatches ((2 : Nat) ^ k * z)) with
  | false => rfl
  | true =>
    obtain ⟨route, _, checked⟩ := List.any_eq_true.mp hit
    have tests : ((2 : Nat) ^ k * z) % (2 : Nat) ^ route.depth = 0 ∧
        ((2 : Nat) ^ k * z) % route.modulus = route.residue := by
      simpa only [cutoffResidueMatches, Bool.and_eq_true, beq_iff_eq] using checked
    exact (least_odd_offset_three_compressed_route_impossible route failure least factor power
      (Nat.dvd_iff_mod_eq_zero.mpr tests.1) tests.2).elim

/-- The seventeen-modulo-twenty-seven class is excluded by four binary
factors in the compressed coefficient. -/
theorem least_odd_offset_three_compressed_avoids_seventeen {n w k z : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (3 : Nat) ^ k * z)
    (depth : 16 ∣ (2 : Nat) ^ k * z) : ((2 : Nat) ^ k * z) % 27 ≠ 17 := by
  intro residue
  exact least_odd_offset_three_compressed_route_impossible cutoffRoute_4_27_17 failure least factor power depth residue

private theorem least_odd_offset_three_reverse_ladder_full_prefix {n w H u i J : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (depth : 3 ≤ H)
    (clock : i + 1 ≤ H) (window : 2 * J + 1 ≤ H) (precision : i + J ≤ H + 2)
    (small : 687 * (((2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1) / 2 ^ (J + 1)) < n) :
    let x := (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1
    x ∈ falseDyadicFrontierPrefix convergenceLabel x ∧ ReachesOne (3 * x) := by
  let x := (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1
  obtain ⟨bits, bad, _, triple⟩ := least_odd_offset_three_reverse_ladder failure least factor power depth i clock
  have positive : 0 < x := by omega
  have failed := (convergenceLabel_false x).mpr bad
  refine ⟨Finset.mem_filter.mpr ⟨mem_falseStartPrefix.mpr ⟨le_rfl, positive, failed⟩, ?_⟩, triple⟩
  apply (no_false_dyadic_ancestor_iff convergenceLabel x).mpr
  intro j j_pos prefix_pos
  apply (convergenceLabel_true _).mpr
  by_cases near : j ≤ J
  · exact least_odd_offset_three_reverse_ladder_good_ancestors failure least factor power j_pos (by omega) (by omega)
  · have divisor : (2 : Nat) ^ (J + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact least_odd_offset_three_converges_below_cutoff least small _ prefix_pos
      (Nat.div_le_div_left divisor (Nat.two_pow_pos _))

private theorem odd_offset_reverse_ladder_growth {n w H u i : Nat}
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (clock : i ≤ H + 2) :
    2 * ((2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1) < 2 ^ i * (n + 1) := by
  have w_pos : 0 < w := by omega
  have bound : (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1 ≤ 2 ^ i * (4 * w) := calc
    _ ≤ (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) := Nat.sub_le _ _
    _ ≤ (2 : Nat) ^ (H + 2 - i) * ((2 ^ 2) ^ i * u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ = (2 : Nat) ^ i * (4 * w) := by
      rw [← pow_mul, ← Nat.mul_assoc, ← pow_add, show H + 2 - i + 2 * i = i + 2 + H by omega,
        pow_add (2 : Nat) (i + 2) H, pow_add (2 : Nat) i 2, power]
      change (2 ^ i * 4 * 2 ^ H) * u = _
      ac_rfl
  calc
    _ ≤ 2 * (2 ^ i * (4 * w)) := Nat.mul_le_mul_left _ bound
    _ = (2 : Nat) ^ i * (8 * w) := by
      rw [show 8 * w = 2 * (4 * w) by omega]
      ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

/-- Sufficiently early sites of the deep odd run are genuine first false
binary prefixes, and their triples and successors converge. -/
theorem least_odd_offset_three_reverse_ladder_is_frontier {n w H u i : Nat}
    (failure : OffsetThreeFailure convergenceLabel n)
    (least : ∀ x < n, x % 18 = 17 → ¬ OffsetThreeFailure convergenceLabel x)
    (factor : n + 1 = 9 * w) (power : w = (2 : Nat) ^ H * u) (depth : 2 * i + 17 ≤ H) :
    let x := (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1
    x ∈ falseDyadicFrontierPrefix convergenceLabel x ∧ ReachesOne (3 * x) ∧ ReachesOne (x + 1) := by
  let x := (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) - 1
  let J := i + 8
  let low := x / (2 : Nat) ^ (J + 1)
  have n_pos : 0 < n := by omega
  have size : 2 * x < (2 : Nat) ^ i * (n + 1) := odd_offset_reverse_ladder_growth factor power (by omega)
  have scale : (2 : Nat) ^ (J + 1) = 2 ^ i * 512 := by
    rw [show J + 1 = i + 9 by omega, pow_add]
    rfl
  have divide : 1024 * low < n + 1 := by
    have prefix_bound : (2 : Nat) ^ (J + 1) * low ≤ x := Nat.mul_div_le _ _
    have estimate : (2 : Nat) ^ i * (1024 * low) ≤ 2 * x := by
      have doubled := Nat.mul_le_mul_left 2 prefix_bound
      rw [scale] at doubled
      simpa only [show 1024 = 2 * 512 by decide, Nat.mul_assoc, Nat.mul_left_comm 2 (2 ^ i)] using doubled
    exact Nat.lt_of_mul_lt_mul_left (estimate.trans_lt size)
  have small : 687 * low < n := by omega
  obtain ⟨frontier, triple⟩ := least_odd_offset_three_reverse_ladder_full_prefix failure least factor power
    (by omega) (by omega) (by omega) (by omega) small
  refine ⟨frontier, triple, ?_⟩
  have u_pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at power
    omega
  have three_pos : 0 < (3 : Nat) ^ i := Nat.pow_pos (by decide)
  have factor_pow : (2 : Nat) ^ (2 * i + 17) = 2 ^ 17 * (2 ^ 2) ^ i := by
    rw [Nat.add_comm (2 * i) 17, pow_add, pow_mul]
  have margin : 687 * (3 : Nat) ^ i + 2 ≤ 9 * (2 : Nat) ^ H := calc
    _ ≤ 689 * (3 : Nat) ^ i := by omega
    _ ≤ 689 * ((2 : Nat) ^ 2) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ (9 * (2 : Nat) ^ 17) * ((2 : Nat) ^ 2) ^ i := Nat.mul_le_mul_right _ (by decide)
    _ = 9 * (2 : Nat) ^ (2 * i + 17) := by rw [factor_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) depth)
  have successor : x + 1 = (2 : Nat) ^ (H + 2 - i) * (3 ^ i * u) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos three_pos u_pos))
  rw [successor]
  exact least_odd_offset_three_core_multiples_converge least factor power three_pos margin

theorem least_opposite_offset_failure_avoids_three_descent_classes
    (failure : ∃ a, 0 < a ∧ OppositeUnitOffsetFailure convergenceLabel a) :
    ∃ a, 1 < a ∧ OppositeUnitOffsetFailure convergenceLabel a ∧
      a % 8 ≠ 1 ∧ a % 16 ≠ 12 ∧ a % 32 ≠ 13 := by
  classical
  let a := Nat.find failure
  obtain ⟨positive, labels⟩ : 0 < a ∧ OppositeUnitOffsetFailure convergenceLabel a := Nat.find_spec failure
  have a_one : 1 < a := by
    by_contra! small
    have one : a = 1 := by omega
    rw [one] at labels
    exact (convergenceLabel_false _).mp labels.1 ⟨1, by decide⟩
  have reject {b : Nat} (b_pos : 0 < b) (smaller : b < a) (pair : OppositeUnitOffsetFailure convergenceLabel b) : False :=
    Nat.find_min failure smaller ⟨b_pos, pair⟩
  refine ⟨a, a_one, labels, ?_, ?_, ?_⟩
  · intro bits
    have form : a = 8 * (a / 8) + 1 := by omega
    have comparison := opposite_unit_offset_one_mod_eight convergenceLabel convergenceLabel_half convergenceLabel_odd (a / 8)
    rw [← form] at comparison
    exact reject (by omega) (by omega) (comparison.mp labels)
  · intro bits
    have form : a = 16 * (a / 16) + 12 := by omega
    have comparison := opposite_unit_offset_twelve_mod_sixteen convergenceLabel convergenceLabel_half convergenceLabel_odd (a / 16)
    rw [← form] at comparison
    exact reject (by omega) (by omega) (comparison.mp labels)
  · intro bits
    have form : a = 32 * (a / 32) + 13 := by omega
    have comparison := opposite_unit_offset_thirteen_mod_thirty_two convergenceLabel convergenceLabel_half convergenceLabel_odd (a / 32)
    rw [← form] at comparison
    exact reject (by omega) (by omega) (comparison.mp labels)

/-- In a least even-center obstruction, a deep binary factor can survive
the three-quarter descent only in the other ternary phase. -/
theorem counterexample_has_even_opposite_offset_phase
    (bad : ¬ (type_of% @CollatzConjecture.collatz_conjecture)) :
    ∃ a, 0 < a ∧ a % 2 = 0 ∧ OppositeUnitOffsetFailure convergenceLabel a ∧
      ∀ h u, 0 < h → 0 < u → u % 2 = 1 → a = (2 : Nat) ^ (h + 2) * u →
        let T := (3 : Nat) ^ (h + 2) * u
        T % 4 = 1 ∧ ReachesOne (T / 4) ∧ ¬ ReachesOne (9 * (T / 4) + 2) := by
  classical
  have failure : ∃ a, 0 < a ∧ a % 2 = 0 ∧ OppositeUnitOffsetFailure convergenceLabel a := by
    by_contra none
    apply bad (exact_target_iff_even_opposite_offsets.mpr ?_)
    intro a positive even upper
    by_contra lower
    exact none ⟨a, positive, even, (convergenceLabel_false _).mpr lower, (convergenceLabel_true _).mpr upper⟩
  let a := Nat.find failure
  obtain ⟨positive, even, labels⟩ : 0 < a ∧ a % 2 = 0 ∧ OppositeUnitOffsetFailure convergenceLabel a := Nat.find_spec failure
  refine ⟨a, positive, even, labels, ?_⟩
  intro h u depth u_pos u_odd form
  have initial := labels
  rw [form] at initial
  rcases opposite_offset_binary_phase_descent convergenceLabel convergenceLabel_half convergenceLabel_odd
    u_pos u_odd initial with smaller | ⟨phase, good, fails⟩
  · let z := (2 : Nat) ^ h * u
    have z_pos : 0 < z := Nat.mul_pos (Nat.two_pow_pos _) u_pos
    have lower : 3 * z < a := by
      have a_form : a = 4 * z := by
        rw [form, pow_add]
        dsimp only [z]
        change (2 ^ h * 4) * u = 4 * (2 ^ h * u)
        ac_rfl
      rw [a_form]
      omega
    have two_dvd : 2 ∣ (2 : Nat) ^ h := by simpa only [pow_one] using Nat.pow_dvd_pow 2 depth
    have b_even : (3 * z) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (two_dvd.trans (dvd_mul_right _ _)) _)
    exact (Nat.find_min failure lower ⟨Nat.mul_pos (by decide) z_pos, b_even, smaller⟩).elim
  · exact ⟨phase, (convergenceLabel_true _).mp good, (convergenceLabel_false _).mp fails⟩

/-- Earlier even centers force convergence of a block of dyadic ancestors
of the failing odd predecessor `2*a-1`. -/
theorem least_even_opposite_offset_has_convergent_ancestor {a j t u : Nat}
    (failure : OppositeUnitOffsetFailure convergenceLabel a)
    (least : ∀ b, 0 < b → b % 2 = 0 → b < a → ¬ OppositeUnitOffsetFailure convergenceLabel b)
    (j_pos : 0 < j) (t_pos : 0 < t) (u_pos : 0 < u) (form : a = (2 : Nat) ^ (2 * j + t) * u) :
    ReachesOne ((2 : Nat) ^ (j + t + 1) * u - 1) := by
  let z := (2 : Nat) ^ t * u
  let b := (3 : Nat) ^ j * z
  have z_pos : 0 < z := Nat.mul_pos (Nat.two_pow_pos _) u_pos
  have b_pos : 0 < b := Nat.mul_pos (Nat.pow_pos (by decide)) z_pos
  have two_dvd : 2 ∣ (2 : Nat) ^ t := by simpa only [pow_one] using Nat.pow_dvd_pow 2 t_pos
  have b_even : b % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (two_dvd.trans (dvd_mul_right _ _)) _)
  have smaller : b < a := by
    have a_form : a = (4 : Nat) ^ j * z := by
      rw [form, pow_add (2 : Nat) (2 * j), pow_mul, Nat.mul_assoc]
      rfl
    rw [a_form]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) j_pos.ne') z_pos
  obtain ⟨upper, lower⟩ := opposite_offset_ancestor_paths j t u u_pos
  rw [← form] at upper
  have stable := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
  have b_good : convergenceLabel (3 * b + 1) = true :=
    (congrArg convergenceLabel upper).symm.trans ((stable _ _).trans failure.2)
  have lower_good : convergenceLabel (3 * b - 1) = true := by
    cases value : convergenceLabel (3 * b - 1) with
    | false => exact (least b b_pos b_even smaller ⟨value, b_good⟩).elim
    | true => rfl
  exact (convergenceLabel_true _).mp ((stable _ _).symm.trans ((congrArg convergenceLabel lower).trans lower_good))

#print axioms exact_target_iff_opposite_offsets_on_two_progressions
#print axioms exact_target_iff_opposite_offsets_on_one_mod_four
#print axioms exact_target_iff_even_opposite_offsets
#print axioms exact_target_iff_offset_three_mod_nine
#print axioms exact_target_iff_odd_offset_three_mod_nine
#print axioms counterexample_has_least_odd_offset_three
#print axioms least_odd_offset_three_ancestral_good
#print axioms least_odd_offset_three_high_phase_excludes_join_rows
#print axioms least_odd_offset_three_deep_binary_cofactor_unit
#print axioms least_odd_offset_three_high_upper_good
#print axioms least_odd_offset_three_high_has_smaller_gap
#print axioms least_odd_offset_three_high_coprime_avoids_seventeen
#print axioms least_odd_offset_three_high_coprime_avoids_twenty_three
#print axioms least_odd_offset_three_high_smaller_tripling
#print axioms least_odd_offset_three_high_five_core_good
#print axioms least_odd_offset_three_high_five_tripling_prefixes
#print axioms least_odd_offset_three_high_five_triple_frontier
#print axioms odd_nine_bad_fifth_has_shift_or_tripling
#print axioms least_odd_offset_three_reverse_ladder
#print axioms least_odd_offset_three_reverse_ladder_good_ancestors
#print axioms least_odd_offset_three_converges_below_cutoff
#print axioms least_odd_offset_three_converges_at_direct_rank
#print axioms least_odd_offset_three_core_multiples_converge
#print axioms least_odd_offset_three_large_binary_core_converges
#print axioms least_odd_offset_three_avoids_deep_ternary_classes
#print axioms least_odd_offset_three_ternary_descent_guard
#print axioms least_odd_offset_three_high_ternary_descent_guard
#print axioms least_odd_offset_three_ternary_factor_bound
#print axioms least_odd_offset_three_rejects_moderate_compression_routes
#print axioms least_odd_offset_three_compressed_avoids_seventeen
#print axioms least_odd_offset_three_reverse_ladder_is_frontier
#print axioms least_opposite_offset_failure_avoids_three_descent_classes
#print axioms counterexample_has_even_opposite_offset_phase
#print axioms least_even_opposite_offset_has_convergent_ancestor

/-- The pinned conjecture is equivalent to the tripling implications on
positive odd cofactors prime to three. -/
theorem exact_target_iff_unit_tripling :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ q, 0 < q → q % 2 = 1 → q % 3 ≠ 0 → ReachesOne q → ReachesOne (3 * q) := by
  constructor
  · intro all q positive _ _ _
    exact all (3 * q) (by omega)
  · intro units n positive
    by_contra bad
    have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
    obtain ⟨q, qp, qo, _, q_fails⟩ := false_has_failed_tripling_below_twice convergenceLabel
      convergenceLabel_half convergenceLabel_odd base positive ((convergenceLabel_false n).mpr bad)
    obtain ⟨u, up, uo, unit, _, failure⟩ := failed_tripling_has_unit_failure convergenceLabel
      convergenceLabel_half convergenceLabel_odd qp qo q_fails
    exact (convergenceLabel_false _).mp failure.2 (units u up uo unit ((convergenceLabel_true u).mp failure.1))

private theorem shortcut_hits_one_of_reaches_one {n : Nat} (hit : ReachesOne n) :
    ∃ k, (shortcut^[k]) n = 1 := by
  obtain ⟨k, steps⟩ := hit
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => exact ⟨0, steps⟩
    | succ k =>
      have advanced : (collatzStep^[k]) (collatzStep n) = 1 := by
        simpa only [Function.iterate_succ_apply] using steps
      by_cases parity : n % 2 = 0
      · have even : Even n := Nat.even_iff.mpr parity
        have next : collatzStep n = shortcut n := by simp [collatzStep, shortcut, even, parity]
        rw [next] at advanced
        obtain ⟨m, hm⟩ := ih k (by omega) advanced
        exact ⟨m + 1, by simpa only [Function.iterate_succ_apply] using hm⟩
      · have odd : ¬ Even n := by rw [Nat.even_iff]; exact parity
        have next : collatzStep n = 3 * n + 1 := by simp [collatzStep, odd]
        cases k with
        | zero =>
          have impossible : collatzStep n = 1 := advanced
          rw [next] at impossible
          omega
        | succ k =>
          have imageEven : Even (3 * n + 1) := by rw [Nat.even_iff]; omega
          have pair : collatzStep (collatzStep n) = shortcut n := by
            rw [next]
            simp [collatzStep, shortcut, parity, imageEven]
          have later : (collatzStep^[k]) (shortcut n) = 1 := by
            simpa only [Function.iterate_succ_apply, pair] using advanced
          obtain ⟨m, hm⟩ := ih k (by omega) later
          exact ⟨m + 1, by simpa only [Function.iterate_succ_apply] using hm⟩

/-- The exact conjecture is equivalent to the existence of a uniform
smaller-unit comparison on some dyadic progression through each unit. -/
theorem exact_target_iff_unbounded_dyadic_words :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ q, 7 < q → q % 2 = 1 → q % 3 ≠ 0 → ∃ K, HasSmallerUnitWord (2 ^ K, q) := by
  constructor
  · intro all q above _ _
    obtain ⟨r, hr⟩ := shortcut_hits_one_of_reaches_one (all q (by omega))
    obtain ⟨t, ht⟩ := shortcut_hits_one_of_reaches_one (all (3 * q) (by omega))
    exact smaller_unit_word_from_two_hits above hr ht
  · intro allWords
    apply exact_target_iff_unit_tripling.mpr
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro positive odd unit good
      by_cases above : 7 < q
      · by_contra bad
        obtain ⟨K, word, charges, guards, accepted⟩ := allWords q above odd unit
        have source : convergenceLabel (affineValue (2 ^ K, q) 0) = true := by
          simpa [affineValue] using (convergenceLabel_true q).mpr good
        have target : convergenceLabel (affineValue (3 * 2 ^ K, 3 * q) 0) = false := by
          simpa [affineValue] using (convergenceLabel_false (3 * q)).mpr bad
        obtain ⟨c, member, fails⟩ := checked_comparison_word_failure convergenceLabel convergenceLabel_half
          convergenceLabel_odd accepted 0 source target
        obtain ⟨_, _, cunit, _, smaller⟩ := guards c member
        have failure : FailedTripling convergenceLabel c.2 := by simpa [affineValue] using fails
        have converges : ReachesOne (3 * c.2) := ih c.2 smaller (by omega) (by omega) (by omega)
          ((convergenceLabel_true c.2).mp failure.1)
        exact ((convergenceLabel_false (3 * c.2)).mp failure.2) converges
      · rcases (show q = 1 ∨ q = 5 ∨ q = 7 by omega) with rfl | rfl | rfl
        · exact ⟨7, by decide⟩
        · exact ⟨17, by decide⟩
        · exact ⟨7, by decide⟩

/-- The unit test after the certified routes, anchor descents and orbit joins. -/
theorem exact_target_iff_remaining_unit_tripling :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ q, 0 < q → q % 2 = 1 → q % 3 ≠ 0 →
        (∀ s a, 9 ≤ s → 0 < a → q ≠ 1 + 16 * 4 ^ s * a) →
        (∀ s a, 7 ≤ s → a % 2 = 1 → q ≠ 1 + 32 * 4 ^ s * a) →
        smallerUnitRouteCovered q = false → ¬ CycleAnchorCovered q → ¬ MixedUnitRouteCovered q →
        ¬ InitialOddRunThenTwoHalves q →
        ReachesOne q → ReachesOne (3 * q) := by
  constructor
  · intro all q positive _ _ _ _ _ _ _ _ _
    exact all (3 * q) (by omega)
  · intro tests
    apply exact_target_iff_unit_tripling.mpr
    intro q qp qo qu q_good
    by_contra q_bad
    classical
    let failsAtUnit (p : Nat) : Prop :=
      0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ FailedTripling convergenceLabel p
    have exists_bad : ∃ p, failsAtUnit p := ⟨q, qp, qo, qu,
      (convergenceLabel_true _).mpr q_good, (convergenceLabel_false _).mpr q_bad⟩
    let p := Nat.find exists_bad
    obtain ⟨pp, po, unit, failure⟩ : failsAtUnit p := Nat.find_spec exists_bad
    have reject {m : Nat} (mp : 0 < m) (mo : m % 2 = 1) (mu : m % 3 ≠ 0)
        (small : m < p) (mf : FailedTripling convergenceLabel m) : False :=
      Nat.find_min exists_bad small ⟨mp, mo, mu, mf⟩
    have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
    have outside_deep (s a : Nat) (deep : 9 ≤ s) (positive : 0 < a) : p ≠ 1 + 16 * 4 ^ s * a := by
      intro fit
      obtain ⟨m, mp, mo, mu, small, _, mf, _⟩ := deep_near_one_failure_has_smaller_unit_failure
        convergenceLabel convergenceLabel_half convergenceLabel_odd base (r := 0) deep positive
        (by simp) (by simpa only [← fit] using failure)
      exact reject mp mo mu (by simpa only [← fit] using small) mf
    have outside_odd (s a : Nat) (deep : 7 ≤ s) (odd : a % 2 = 1) : p ≠ 1 + 32 * 4 ^ s * a := by
      intro fit
      obtain ⟨m, mp, mo, mu, small, _, mf⟩ := odd_valuation_failure_has_smaller_unit_failure
        convergenceLabel convergenceLabel_half convergenceLabel_odd base deep odd
        (by simpa only [← fit] using failure)
      exact reject mp mo mu (by simpa only [← fit] using small) mf
    have uncovered : smallerUnitRouteCovered p = false := by
      cases row : smallerUnitRouteCovered p with
      | false => rfl
      | true =>
        obtain ⟨m, mp, mo, mu, small, mf⟩ := covered_failure_has_smaller_unit convergenceLabel
          convergenceLabel_half convergenceLabel_odd row failure
        exact (reject mp mo mu small mf).elim
    have no_anchor : ¬ CycleAnchorCovered p := by
      intro anchor
      obtain ⟨m, mp, mo, mu, small, mf⟩ := covered_anchor_failure_has_smaller_unit
        convergenceLabel convergenceLabel_shortcut anchor failure
      exact reject mp mo mu small mf
    have no_mixed : ¬ MixedUnitRouteCovered p := by
      intro mixed
      obtain ⟨m, mp, mo, mu, small, mf⟩ := mixed_residue_failure_has_smaller_unit
        convergenceLabel convergenceLabel_half convergenceLabel_odd mixed failure
      exact reject mp mo mu small mf
    have no_join : ¬ InitialOddRunThenTwoHalves p := by
      intro shape
      exact initial_odd_run_then_two_halves_rules_out_failure convergenceLabel
        convergenceLabel_half convergenceLabel_odd shape failure
    exact (convergenceLabel_false _).mp failure.2
      (tests p pp po unit outside_deep outside_odd uncovered no_anchor no_mixed no_join
        ((convergenceLabel_true _).mp failure.1))

theorem exact_target_iff_unit_tripling_outside_near_one_families :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ q, 0 < q → q % 2 = 1 → q % 3 ≠ 0 →
        (∀ s a, 9 ≤ s → 0 < a → q ≠ 1 + 16 * 4 ^ s * a) →
        (∀ s a, 7 ≤ s → a % 2 = 1 → q ≠ 1 + 32 * 4 ^ s * a) →
        ReachesOne q → ReachesOne (3 * q) := by
  constructor
  · intro all q positive _ _ _ _ _
    exact all (3 * q) (by omega)
  · intro tests
    apply exact_target_iff_remaining_unit_tripling.mpr
    intro q qp qo qu not_deep not_odd _ _ _ _ good
    exact tests q qp qo qu not_deep not_odd good

/-- It suffices to test triples of positive odd cofactors that pass both
the binary and ternary conditions for the least nonconvergent triple. -/
theorem exact_target_iff_remaining_triples_reach_one :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ q, 0 < q → q % 2 = 1 → q % 16 ≠ 1 → ¬ BinaryCoveredCofactor q →
        (∀ t, q = 486 * t + 91 →
          (t % 27 = 5 ∨ t % 27 = 14 ∨ t % 27 = 17 ∨ t % 27 = 23) ∧ t % 4 ≠ 2 ∧ t % 8 ≠ 1) →
        ReachesOne (3 * q) := by
  constructor
  · intro all q positive _ _ _ _
    exact all (3 * q) (by omega)
  · intro restricted
    apply exact_target_iff_no_rising_boundary.mpr
    intro k residue rise
    classical
    let badTriple (p : Nat) : Prop := 0 < p ∧ p % 2 = 1 ∧ convergenceLabel (3 * p) = false
    have some_bad : ∃ p, badTriple p := by
      have triple : 3 * (k / 3) = k := by omega
      have bad := (convergenceLabel_false k).mpr rise.1
      exact ⟨k / 3, by omega, by omega, (congrArg convergenceLabel triple).trans bad⟩
    let q := Nat.find some_bad
    obtain ⟨positive, odd, bad⟩ : badTriple q := Nat.find_spec some_bad
    have earlier (p : Nat) (pp : 0 < p) (po : p % 2 = 1) (smaller : p < q) :
        convergenceLabel (3 * p) = true := by
      cases color : convergenceLabel (3 * p) with
      | true => rfl
      | false => exact (Nat.find_min some_bad smaller ⟨pp, po, color⟩).elim
    have least : LeastFalseTriple convergenceLabel q := ⟨positive, odd, bad, earlier⟩
    have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, by simp⟩
    have uncovered : ¬ BinaryCoveredCofactor q := by
      intro covered
      obtain ⟨p, pp, po, smaller, fails⟩ := covered_false_triple_has_smaller_failure convergenceLabel
        convergenceLabel_half convergenceLabel_odd base covered bad
      have p_bad := fails.2
      rw [earlier p pp po smaller] at p_bad
      contradiction
    have large : 1 < q := by
      by_contra small
      have one : q = 1 := by omega
      have reaches_three : ReachesOne 3 := ⟨7, by decide⟩
      exact (convergenceLabel_false _).mp bad (by simpa only [one, Nat.mul_one] using reaches_three)
    have not_one : q % 16 ≠ 1 := fun residue => uncovered (cofactor_one_mod_sixteen_covered large residue)
    have ternary (t : Nat) (form : q = 486 * t + 91) :
        (t % 27 = 5 ∨ t % 27 = 14 ∨ t % 27 = 17 ∨ t % 27 = 23) ∧ t % 4 ≠ 2 ∧ t % 8 ≠ 1 := by
      rw [form] at least
      exact least_false_triple_91_mod_486_residual convergenceLabel convergenceLabel_half
        convergenceLabel_odd base t least
    exact (convergenceLabel_false _).mp bad (restricted q positive odd not_one uncovered ternary)

theorem least_failure_forces_rise {n : ℕ} (hn : 1 < n) (bad : ¬ ReachesOne n)
    (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    ∃ k, n ≤ k ∧ 3 * k ≤ 8 * n + 1 ∧ k % 6 = 3 ∧
      ¬ ReachesOne k ∧ ReachesOne (k + 1) := by
  simpa only [convergenceLabel_true, convergenceLabel_false] using
    least_false_localizes_rising_boundary convergenceLabel convergenceLabel_half
      convergenceLabel_odd hn ((convergenceLabel_false n).mpr bad)
      (fun m positive smaller => (convergenceLabel_true m).mpr (least m positive smaller))

theorem least_failure_forces_rise_below_twice {n : ℕ} (hn : 1 < n) (bad : ¬ ReachesOne n)
    (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    ∃ k, (k = n ∨ k = 2 * n + 1) ∧ k % 6 = 3 ∧ ¬ ReachesOne k ∧ ReachesOne (k + 1) := by
  obtain ⟨q, _, odd, which, failure⟩ :=
    least_false_has_failed_tripling_below_twice convergenceLabel convergenceLabel_half
      convergenceLabel_odd hn ((convergenceLabel_false n).mpr bad)
      (fun m positive smaller => (convergenceLabel_true m).mpr (least m positive smaller))
  have good := (ordinary_step_preserves_reachability q).mp ((convergenceLabel_true q).mp failure.1)
  have step : collatzStep q = 3 * q + 1 := by
    have parity : ¬ Even q := by rw [Nat.even_iff]; omega
    simp only [collatzStep, if_neg parity]
  exact ⟨3 * q, which, by omega, (convergenceLabel_false _).mp failure.2, step ▸ good⟩

theorem least_failure_avoids_sixtyfour_fifteen {n : ℕ} (bad : ¬ ReachesOne n)
    (least : ∀ m, 0 < m → m < n → ReachesOne m) : n % 64 ≠ 15 := by
  intro residue
  let t := n / 64
  have split : n = 64 * t + 15 := by dsimp [t]; omega
  have hit := least (54 * t + 13) (by omega) (by omega)
  have same := ordinary_smaller_representative_sixtyfour_fifteen convergenceLabel
    convergenceLabel_half convergenceLabel_odd t
  rw [← split, (convergenceLabel_true _).mpr hit] at same
  exact bad ((convergenceLabel_true n).mp same)

theorem least_failure_avoids_273_mod_1458 {n : ℕ} (bad : ¬ ReachesOne n)
    (least : ∀ m, 0 < m → m < n → ReachesOne m) : n % 1458 ≠ 273 := by
  intro residue
  let t := n / 1458
  have split : n = 1458 * t + 273 := by dsimp [t]; omega
  have hit := least (1024 * t + 191) (by omega) (by omega)
  have same := ordinary_smaller_representative_273 convergenceLabel
    convergenceLabel_half convergenceLabel_odd t
  rw [← split, (convergenceLabel_true _).mpr hit] at same
  exact bad ((convergenceLabel_true n).mp same)

/-- A least counterexample is in one of seven binary classes and is
outside the checked forward and inverse descent progressions. -/
theorem least_failure_avoids_expanding_branch_descents {n : Nat} (large : 500 ≤ n)
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    n % 64 ∈ sixStepHardResidues ∧ expandingBranchDescentCovered n = false := by
  have bad_label : convergenceLabel n = false := (convergenceLabel_false n).mpr bad
  have no_smaller (m : Nat) (positive : 0 < m) (below : m < n)
      (same : convergenceLabel m = convergenceLabel n) : False := by
    have good := (convergenceLabel_true m).mpr (least m positive below)
    rw [good, bad_label] at same
    contradiction
  have odd : n % 2 = 1 := by
    by_contra! h
    have form : n = 2 * (n / 2) := by omega
    have same : convergenceLabel (n / 2) = convergenceLabel n := by
      rw [← convergenceLabel_half (n / 2), ← form]
    exact no_smaller (n / 2) (by omega) (by omega) same
  have expands : 4 ≤ oddSteps 6 n := by
    by_contra! light
    obtain ⟨positive, below⟩ := six_step_small_odd_count_descends large light
    have same (k : Nat) : convergenceLabel ((shortcut^[k]) n) = convergenceLabel n := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', convergenceLabel_shortcut, ih]
    exact no_smaller _ positive below (same 6)
  have clear : expandingBranchDescentCovered n = false := by
    cases h : expandingBranchDescentCovered n with
    | false => rfl
    | true =>
      obtain ⟨m, positive, below, same⟩ :=
        expanding_branch_descent_covered_sound convergenceLabel convergenceLabel_half convergenceLabel_odd h
      exact False.elim (no_smaller m positive below same)
  rcases expanding_binary_residue_or_covered odd expands with hard | covered
  · exact ⟨hard, clear⟩
  · rw [clear] at covered
    contradiction

/-- Every native search depth with the optional final odd inverse leaves
the least counterexample's binary residue uncovered. -/
theorem least_failure_avoids_native_inverse_descents {n : Nat}
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) (steps : Nat) :
    nativeInverseDescentCovered steps n = false := by
  cases h : nativeInverseDescentCovered steps n with
  | false => rfl
  | true =>
    obtain ⟨m, pos, below, same⟩ :=
      native_inverse_descent_covered_sound convergenceLabel convergenceLabel_half convergenceLabel_odd h
    have good := (convergenceLabel_true m).mpr (least m pos below)
    rw [same] at good
    exact False.elim (bad ((convergenceLabel_true n).mp good))

/-- Every bounded search joining a later site to smaller starts through
several inverse steps leaves the least counterexample's class uncovered. -/
theorem least_failure_avoids_bounded_reverse_descents {n : Nat}
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m)
    (forwardSteps inverseSteps : Nat) :
    nativeWithInverseBudgetCovered forwardSteps inverseSteps n = false := by
  cases h : nativeWithInverseBudgetCovered forwardSteps inverseSteps n with
  | false => rfl
  | true =>
    obtain ⟨m, pos, below, same⟩ :=
      native_with_inverse_budget_covered_sound convergenceLabel convergenceLabel_half convergenceLabel_odd h
    have good := (convergenceLabel_true m).mpr (least m pos below)
    rw [same] at good
    exact False.elim (bad ((convergenceLabel_true n).mp good))

/-- Every later site congruent to two modulo three lies above the
size threshold at which its odd predecessor would be smaller than the least counterexample. -/
theorem least_failure_residue_two_site_height {n : Nat}
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m)
    (clock : Nat) (residue : ((shortcut^[clock]) n) % 3 = 2) :
    3 * n + 1 ≤ 2 * (shortcut^[clock]) n := by
  let y := (shortcut^[clock]) n
  have fit : y = 3 * (y / 3) + 2 := by change y % 3 = 2 at residue; omega
  have stable (k : Nat) : convergenceLabel ((shortcut^[k]) n) = convergenceLabel n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', convergenceLabel_shortcut, ih]
  have same : convergenceLabel (2 * (y / 3) + 1) = convergenceLabel n := by
    rw [convergenceLabel_odd, ← fit]
    exact stable clock
  by_contra! small
  change 2 * y < 3 * n + 1 at small
  have hit := least (2 * (y / 3) + 1) (by omega) (by omega)
  have good := (convergenceLabel_true _).mpr hit
  rw [same] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- The zero-ternary refinements of this binary branch cannot contain
the least counterexample once six zero ternary digits have been fixed. -/
theorem least_failure_avoids_18559_with_six_zero_digits {n : Nat}
    (binary : n % 32768 = 18559) (bad : ¬ ReachesOne n)
    (least : ∀ m, 0 < m → m < n → ReachesOne m) : ¬ 729 ∣ n := by
  intro ternary
  obtain ⟨m, positive, below, _, same⟩ := negative_one_shadow_smaller_start
    convergenceLabel convergenceLabel_half convergenceLabel_odd binary 0 (by simpa using ternary)
  have good := (convergenceLabel_true m).mpr (least m positive below)
  rw [same] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- On these three branches a least counterexample with six zero ternary
digits cannot have a dropping odd run at the specified later site. -/
theorem least_failure_avoids_dropping_middle_shadows {n t : Nat}
    (ternary : 729 ∣ n) (parameter_odd : t % 2 = 1)
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    ¬ ((n = 2048 * t + 127 ∧ oddCrestDigit (6561 * t + 410) = 3) ∨
      (n = 16384 * t + 2495 ∧ oddCrestDigit (59049 * t + 8996) = 3) ∨
      (n = 16384 * t + 767 ∧ oddCrestDigit (59049 * t + 2768) = 3)) := by
  intro cases
  obtain ⟨first, second, third⟩ :=
    dropping_middle_scaled_shadows convergenceLabel convergenceLabel_half convergenceLabel_odd parameter_odd
  have pos : 0 < n := by
    rcases cases with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ <;> omega
  have at_shadow : convergenceLabel n = convergenceLabel (27 * n - 1) := by
    rcases cases with ⟨eq, drop⟩ | ⟨eq, drop⟩ | ⟨eq, drop⟩
    · exact eq.symm ▸ first drop
    · exact eq.symm ▸ second drop
    · exact eq.symm ▸ third drop
  obtain ⟨m, positive, below, _, same⟩ := smaller_start_from_scaled_shadow
    convergenceLabel convergenceLabel_half convergenceLabel_odd pos at_shadow 0 (by simpa using ternary)
  have good := (convergenceLabel_true m).mpr (least m positive below)
  rw [same] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- The direct late inverse excludes a complete binary class. -/
theorem least_failure_avoids_251_mod_16384 {n : Nat}
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    n % 16384 ≠ 251 := by
  intro residue
  let t := n / 16384
  have form : n = 16384 * t + 251 := by dsimp [t]; omega
  have same := later_inverse_251_label convergenceLabel convergenceLabel_half convergenceLabel_odd t
  have good := (convergenceLabel_true _).mpr
    (least (15552 * t + 239) (by omega) (by omega))
  rw [← form, good] at same
  exact bad ((convergenceLabel_true n).mp same)

/-- A rising middle-run progression also excludes sufficiently deep
zero ternary refinements of a least counterexample. -/
theorem least_failure_avoids_157823_with_465_zero_digits {n : Nat}
    (binary : n % 4194304 = 157823)
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    ¬ 3 ^ 465 ∣ n := by
  intro ternary
  obtain ⟨m, positive, below, _, same⟩ := negative_seventeen_shadow_smaller_start
    convergenceLabel convergenceLabel_half convergenceLabel_odd binary 0 (by simpa using ternary)
  have good := (convergenceLabel_true m).mpr (least m positive below)
  rw [same] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- A second continuation excludes a different ternary progression on
the same rising branch with just fourteen ternary digits. -/
theorem least_failure_avoids_157823_with_2877255_mod_4782969 {n : Nat}
    (binary : n % 4194304 = 157823)
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    n % 4782969 ≠ 2877255 := by
  intro digits
  let q := n / 4782969
  have form : n = 4782969 * q + 2877255 := by dsimp [q]; omega
  have ternary : 3 ^ (14 + 0) ∣ 256 * n - 54 := by
    refine ⟨256 * q + 154, ?_⟩
    change 256 * n - 54 = 4782969 * (256 * q + 154)
    rw [form]
    calc
      _ = 256 * (4782969 * q) + (256 * 2877255 - 54) := by
        rw [Nat.mul_add, Nat.add_sub_assoc (by decide : 54 ≤ 256 * 2877255)]
      _ = 4782969 * (256 * q) + 4782969 * 154 := by
        rw [Nat.mul_left_comm 256, show 256 * 2877255 - 54 = 4782969 * 154 by decide]
      _ = _ := (Nat.mul_add ..).symm
  obtain ⟨m, positive, below, _, same⟩ := rising_branch_short_ternary_smaller_start
    convergenceLabel convergenceLabel_half convergenceLabel_odd binary 0 ternary
  have good := (convergenceLabel_true m).mpr (least m positive below)
  rw [same] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- A single odd inverse from the twenty-second site excludes the
whole rising binary progression for a least counterexample. -/
theorem least_failure_avoids_157823_mod_4194304 {n : Nat}
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    n % 4194304 ≠ 157823 := by
  intro digits
  let t := n / 4194304
  have form : n = 4194304 * t + 157823 := by dsimp [t]; omega
  have same := rising_157823_single_inverse_label convergenceLabel convergenceLabel_half convergenceLabel_odd t
  have good := (convergenceLabel_true _).mpr
    (least (3188646 * t + 119983) (by omega) (by omega))
  rw [← form, good] at same
  exact bad ((convergenceLabel_true n).mp same)

/-- Six extra odd inverses yield a smaller start in this mixed class
of the second rising middle family. -/
theorem least_failure_avoids_477631_with_637_mod_729 {n : Nat}
    (binary : n % 2097152 = 477631) (ternary : n % 729 = 637)
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) : False := by
  obtain ⟨m, positive, below, same⟩ :=
    six_odd_from_mixed_bridge convergenceLabel convergenceLabel_half convergenceLabel_odd binary ternary
  have good := (convergenceLabel_true m).mpr (least m positive below)
  rw [same] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- The bridge to four times the start plus three rules out a full
binary progression without imposing any ternary digits. -/
theorem least_failure_avoids_1910527_mod_8388608 {n : Nat}
    (bad : ¬ ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    n % 8388608 ≠ 1910527 := by
  intro digits
  let q := n / 8388608
  let a := 2097152 * q + 477631
  have form : n = 4 * a + 3 := by dsimp [a, q]; omega
  have bridge := (later_crest_bridge_477631 convergenceLabel convergenceLabel_half convergenceLabel_odd q).1
  change convergenceLabel a = convergenceLabel (8 * a + 6) at bridge
  have doubled : 8 * a + 6 = 2 * n := by omega
  rw [doubled, convergenceLabel_half] at bridge
  have good := (convergenceLabel_true a).mpr (least a (by dsimp [a]; omega) (by omega))
  rw [bridge] at good
  exact bad ((convergenceLabel_true n).mp good)

/-- Any source detected by the quarter-size test reaches one throughout
the fourth-multiple band above a first possible counterexample. -/
theorem quarter_bridge_reaches_one_below_fourfold {n₀ n : Nat}
    (small : ∀ m, 0 < m → m < n₀ → ReachesOne m)
    (near : n < 4 * n₀ + 3) (covered : quarterBridgeSource n = true) :
    ReachesOne n := by
  obtain ⟨a, positive, form, same⟩ := quarter_bridge_source_sound convergenceLabel
    convergenceLabel_half convergenceLabel_odd covered
  have good := (convergenceLabel_true a).mpr (small a positive (by omega))
  rw [same] at good
  exact (convergenceLabel_true n).mp good

def quarterRepresentativeCovered (steps n : Nat) : Bool :=
  quarterBridgeSource n || (decide (n % 4 = 3) && nativeAlignedJoinCovered 2 steps n)

theorem quarter_representative_covered_sound {steps n : Nat}
    (covered : quarterRepresentativeCovered steps n = true) :
    0 < n / 4 ∧ n % 4 = 3 ∧ convergenceLabel (n / 4) = convergenceLabel n := by
  have found : quarterBridgeSource n = true ∨ (n % 4 = 3 ∧ nativeAlignedJoinCovered 2 steps n = true) := by
    simpa only [quarterRepresentativeCovered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using covered
  rcases found with crest | ⟨remainder, joined⟩
  · obtain ⟨a, positive, form, same⟩ := quarter_bridge_source_sound convergenceLabel
      convergenceLabel_half convergenceLabel_odd crest
    have quotient : n / 4 = a := by omega
    exact ⟨by rwa [quotient], by omega, quotient.symm ▸ same⟩
  · obtain ⟨positive, same⟩ := native_aligned_join_covered_sound convergenceLabel
      convergenceLabel_half convergenceLabel_odd joined
    exact ⟨positive, remainder, same⟩

/-- At a controlled cutoff, genuine failures with an uncovered
primitive source still exceed forty-three percent of the false count. -/
theorem least_counterexample_forces_quarter_filtered_tripling_failures {n₀ : Nat}
    (steps : Nat) (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      43 * (falseStartPrefix convergenceLabel x).card <
        100 * (uncoveredPrimitiveFailures convergenceLabel (quarterRepresentativeCovered steps) x).card := by
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  exact least_false_forces_quarter_filtered_tripling_failures convergenceLabel convergenceLabel_half
    convergenceLabel_odd one (quarterRepresentativeCovered steps)
    (fun _ => quarter_representative_covered_sound) large ((convergenceLabel_false n₀).mpr counterexample)
    (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

noncomputable def quarterLabelAgreement (n : Nat) : Bool :=
  decide (0 < n / 4 ∧ n % 4 = 3 ∧ convergenceLabel (n / 4) = convergenceLabel n)

private theorem quarter_label_agreement_sound {n : Nat} (agree : quarterLabelAgreement n = true) :
    0 < n / 4 ∧ n % 4 = 3 ∧ convergenceLabel (n / 4) = convergenceLabel n :=
  of_decide_eq_true agree

/-- If the aligned half is odd, its label agrees with the quarter or
with the false source. Since the half is true, the quarter is true. -/
theorem primitive_source_quarter_reaches_one {X n : Nat}
    (source : n ∈ primitiveFalsePrefix convergenceLabel X) : ReachesOne (n / 4) := by
  obtain ⟨entry, odd, half⟩ := Finset.mem_filter.mp source
  have bad := (mem_falseStartPrefix.mp entry).2.2
  by_cases last : n % 4 = 3
  · have half_odd : (n / 2) % 2 = 1 := by omega
    rcases odd_run_label_split convergenceLabel convergenceLabel_half convergenceLabel_odd half_odd with low | high
    · rw [show (n / 2 - 1) / 2 = n / 4 by omega, half] at low
      exact (convergenceLabel_true _).mp low.symm
    · rw [show 2 * (n / 2) + 1 = n by omega, half, bad] at high
      contradiction
  · have lift : 2 * (n / 4) = n / 2 := by omega
    have same := convergenceLabel_half (n / 4)
    rw [lift, half] at same
    exact (convergenceLabel_true _).mp same.symm

theorem uncovered_primitive_iff_quarter_reaches_one {X n : Nat}
    (source : n ∈ primitiveFalsePrefix convergenceLabel X) :
    (¬quarterLabelAgreement n = true) ↔ ReachesOne (n / 4) := by
  have bad := (mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1).2.2
  constructor
  · intro _
    exact primitive_source_quarter_reaches_one source
  · intro reached agree
    have good := (convergenceLabel_true _).mpr reached
    have same := (quarter_label_agreement_sound agree).2.2
    rw [good, bad] at same
    contradiction

/-- A primitive charging source evades every checked common orbit
with its aligned half. -/
theorem primitive_false_evades_aligned_half_join {X n steps : Nat}
    (source : n ∈ primitiveFalsePrefix convergenceLabel X) : nativeAlignedJoinCovered 1 steps n = false := by
  obtain ⟨entry, _, half⟩ := Finset.mem_filter.mp source
  have bad := (mem_falseStartPrefix.mp entry).2.2
  cases covered : nativeAlignedJoinCovered 1 steps n with
  | false => rfl
  | true =>
    have same := (native_aligned_join_covered_sound convergenceLabel convergenceLabel_half
      convergenceLabel_odd covered).2
    change convergenceLabel (n / 2) = convergenceLabel n at same
    rw [half, bad] at same
    contradiction

theorem uncovered_primitive_failures_avoid_seven_mod_eight {covered : Nat → Bool} {X q : Nat}
    (entry : q ∈ uncoveredPrimitiveFailures convergenceLabel covered X) : q % 8 ≠ 7 := by
  intro seven
  rcases (Finset.mem_filter.mp entry).2 with ⟨source, _⟩ | ⟨parity, _, _⟩
  · have digits : (3 * q) % 8 = 5 := by omega
    have checked : nativeAlignedJoinCovered 1 2 (3 * q) = true := by
      simpa only [nativeAlignedJoinCovered, show (2 ^ 2 * 2 ^ 1 : Nat) = 8 by decide, digits] using
        (show nativeAlignedJoinCovered 1 2 5 = true by decide)
    rw [primitive_false_evades_aligned_half_join source] at checked
    contradiction
  · omega

/-- The global relative lower bound holds even when both aligned
ancestors of the charging source are required to converge. -/
theorem least_counterexample_forces_tripling_failures_with_true_dyadic_anchors {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧
      9 * (falseStartPrefix convergenceLabel x).card <
        20 * (uncoveredPrimitiveFailures convergenceLabel quarterLabelAgreement x).card := by
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  exact least_false_forces_filtered_primitive_tripling_failures convergenceLabel convergenceLabel_half
    convergenceLabel_odd one quarterLabelAgreement
    (fun _ _ source => (uncovered_primitive_iff_quarter_reaches_one source).mpr
      (primitive_source_quarter_reaches_one source)) large ((convergenceLabel_false n₀).mpr counterexample)
    (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

/-- Each counted cofactor has a positive false charging source whose
every positive proper dyadic quotient reaches one. -/
theorem tripling_failure_source_with_all_dyadic_ancestors {X q : Nat}
    (entry : q ∈ uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) X) :
    ∃ n, 0 < n ∧ n ≤ X ∧ ¬ ReachesOne n ∧ (n = 3 * q ∨ 2 * n + 1 = 3 * q) ∧
      ∀ j, 0 < j → 0 < n / 2 ^ j → ReachesOne (n / 2 ^ j) := by
  have finish {n : Nat} (source : n ∈ primitiveFalsePrefix convergenceLabel X)
      (miss : ¬falseDyadicAncestorCovered convergenceLabel n = true)
      (form : n = 3 * q ∨ 2 * n + 1 = 3 * q) :
      0 < n ∧ n ≤ X ∧ ¬ ReachesOne n ∧ (n = 3 * q ∨ 2 * n + 1 = 3 * q) ∧
        ∀ j, 0 < j → 0 < n / 2 ^ j → ReachesOne (n / 2 ^ j) := by
    obtain ⟨upper, positive, bad⟩ := mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1
    exact ⟨positive, upper, (convergenceLabel_false _).mp bad, form,
      fun j depth pos => (convergenceLabel_true _).mp ((no_false_dyadic_ancestor_iff _ _).mp miss j depth pos)⟩
  rcases (Finset.mem_filter.mp entry).2 with ⟨source, miss⟩ | ⟨mod, source, miss⟩
  · exact ⟨3 * q, finish source miss (Or.inl rfl)⟩
  · exact ⟨(3 * q - 1) / 2, finish source miss (Or.inr (by omega))⟩

theorem least_counterexample_forces_tripling_failures_with_all_ancestors_true {n₀ : Nat}
    (large : 500 ≤ n₀) (counterexample : ¬ ReachesOne n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    ∃ x, n₀ ≤ x ∧ x ^ 2 ≤ n₀ ^ 3 ∧ 447 * (falseStartPrefix convergenceLabel x).card <
      1000 * (uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) x).card := by
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  exact least_false_forces_tripling_failures_with_all_ancestors_true convergenceLabel convergenceLabel_half
    convergenceLabel_odd one large ((convergenceLabel_false n₀).mpr counterexample)
    (fun n positive below => (convergenceLabel_true n).mpr (smaller n positive below))

theorem all_dyadic_ancestor_tripling_failure_harmonic_bound (X : Nat) :
    (∑ q ∈ uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) X,
      (1 : ℚ) / q) ≤ 3 :=
  all_ancestor_tripling_failure_harmonic_mass_le_three convergenceLabel X

theorem tripling_failures_with_true_deep_ancestors_harmonic_bound (Q : Nat) :
    letI := Classical.propDecidable
    (∑ q ∈ (oddTriplingFailurePrefix convergenceLabel Q).filter
      (fun q => ∀ j, 2 ≤ j → 0 < (3 * q) / 2 ^ j → ReachesOne ((3 * q) / 2 ^ j)), (1 : ℚ) / q) ≤ 3 := by
  classical
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  have same : (oddTriplingFailurePrefix convergenceLabel Q).filter
      (fun q => ∀ j, 2 ≤ j → 0 < (3 * q) / 2 ^ j → convergenceLabel ((3 * q) / 2 ^ j) = true) =
    (oddTriplingFailurePrefix convergenceLabel Q).filter
      (fun q => ∀ j, 2 ≤ j → 0 < (3 * q) / 2 ^ j → ReachesOne ((3 * q) / 2 ^ j)) := by
    ext q
    simp only [Finset.mem_filter, convergenceLabel_true]
  have bounded := deep_triple_ancestor_failure_harmonic_bound convergenceLabel convergenceLabel_half one Q
  rw [same] at bounded
  exact bounded

theorem all_ancestor_tripling_failure_evades_native_joins {X q steps depth : Nat}
    (entry : q ∈ uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) X)
    (deep : 2 ≤ depth) : nativeTriplingJoinCovered steps q = false ∧
      nativeAlignedJoinCovered depth steps (3 * q) = false := by
  have failure := (mem_oddTriplingFailurePrefix.mp (Finset.mem_filter.mp entry).1).2.2.2
  constructor
  · cases tested : nativeTriplingJoinCovered steps q with
    | false => rfl
    | true =>
      have same := native_tripling_join_covered_sound convergenceLabel convergenceLabel_half
        convergenceLabel_odd tested
      rw [failure.1, failure.2] at same
      contradiction
  · cases tested : nativeAlignedJoinCovered depth steps (3 * q) with
    | false => rfl
    | true =>
      obtain ⟨positive, same⟩ := native_aligned_join_covered_sound convergenceLabel convergenceLabel_half
        convergenceLabel_odd tested
      have good := ancestor_tripling_failure_has_true_deep_ancestors entry depth deep positive
      rw [good, failure.2] at same
      contradiction

theorem all_ancestor_tripling_failure_three_mod_four_evades_half_join {X q steps : Nat}
    (entry : q ∈ uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) X)
    (three : q % 4 = 3) : nativeAlignedJoinCovered 1 steps (3 * q) = false := by
  rcases (Finset.mem_filter.mp entry).2 with ⟨source, _⟩ | ⟨one, _, _⟩
  · exact primitive_false_evades_aligned_half_join source
  · omega

/-- A uniform relative bound for this globally reciprocal-summable
class of directed failures would settle the pinned conjecture. -/
theorem exact_target_iff_all_ancestors_tripling_failure_count :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
      ∀ x, 1000 * (uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) x).card ≤
        447 * (falseStartPrefix convergenceLabel x).card := by
  constructor
  · intro all x
    have empty : uncoveredPrimitiveFailures convergenceLabel (falseDyadicAncestorCovered convergenceLabel) x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q entry
      obtain ⟨n, positive, _, bad, _, _⟩ := tripling_failure_source_with_all_dyadic_ancestors entry
      exact bad (all n positive)
    simp [empty]
  · intro bound n positive
    by_contra failed
    obtain ⟨_, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    obtain ⟨x, _, _, excess⟩ := least_counterexample_forces_tripling_failures_with_all_ancestors_true
      large least_failed smaller
    exact (not_lt_of_ge (bound x)) excess

/-- Every positive binary prefix occurs in a start that reaches one. -/
theorem convergent_start_in_every_dyadic_cone {n : Nat} (positive : 0 < n) :
    ∃ v L, 0 < v ∧ ReachesOne v ∧ v / 2 ^ L = n := by
  obtain ⟨v, L, k, A, pos, leading, end_value⟩ := odd_shortcut_witness_in_dyadic_cone positive
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  have pow_true (a : Nat) : convergenceLabel (2 ^ a) = true := by
    induction a with
    | zero => exact base
    | succ a ih => rw [Nat.pow_succ, Nat.mul_comm, convergenceLabel_half, ih]
  have unchanged (j s : Nat) : convergenceLabel ((shortcut^[j]) s) = convergenceLabel s := by
    induction j generalizing s with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, ih, convergenceLabel_shortcut]
  have result := unchanged k v
  rw [end_value, pow_true] at result
  exact ⟨v, L, pos, (convergenceLabel_true v).mp result.symm, leading⟩

/-- It suffices to exclude a convergent triple of a nonconvergent
start whose positive proper binary prefixes all converge. -/
theorem exact_target_iff_no_reverse_dyadic_frontier_tripling :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    ∀ p, 0 < p → ¬ReachesOne p →
      (∀ j, 0 < j → 0 < p / 2 ^ j → ReachesOne (p / 2 ^ j)) → ¬ReachesOne (3 * p) := by
  constructor
  · intro all p pos bad _
    exact False.elim (bad (all p pos))
  · intro excludes n positive
    by_contra failed
    obtain ⟨v, L, v_pos, reaches, leading⟩ := convergent_start_in_every_dyadic_cone positive
    obtain ⟨k, hits⟩ := shortcut_hits_one_of_reaches_one reaches
    have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
    have one : AllDyadicPrefixesTrue convergenceLabel 1 := by
      intro j pos
      have equal : 1 / 2 ^ j = 1 := le_antisymm (Nat.div_le_self _ _) (by omega)
      rwa [equal]
    have bad : ¬AllDyadicPrefixesTrue convergenceLabel v := by
      intro all
      have good := all L (by rwa [leading])
      rw [leading] at good
      exact failed ((convergenceLabel_true n).mp good)
    have end_good : AllDyadicPrefixesTrue convergenceLabel ((shortcut^[k]) v) := by rwa [hits]
    obtain ⟨_, p, frontier, triple⟩ := shortcut_iterate_enters_all_true_prefixes convergenceLabel
      convergenceLabel_half convergenceLabel_odd base bad end_good
    obtain ⟨member, miss⟩ := Finset.mem_filter.mp frontier
    obtain ⟨_, pos, bad_p⟩ := mem_falseStartPrefix.mp member
    exact excludes p pos ((convergenceLabel_false p).mp bad_p)
      (fun j depth part => (convergenceLabel_true _).mp ((no_false_dyadic_ancestor_iff _ _).mp miss j depth part))
      ((convergenceLabel_true _).mp triple)

theorem reverse_dyadic_frontier_failure_harmonic_bound (X : Nat) :
    (∑ p ∈ (falseDyadicFrontierPrefix convergenceLabel X).filter (fun p => convergenceLabel (3 * p) = true),
      (1 : ℚ) / p) ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
    (false_dyadic_frontier_harmonic_mass_le_one convergenceLabel X)
  intro p _ _
  positivity

theorem reverse_dyadic_frontier_failure_evades_native_joins {X p steps depth : Nat}
    (frontier : p ∈ falseDyadicFrontierPrefix convergenceLabel X)
    (triple : ReachesOne (3 * p)) (proper : 0 < depth) :
    nativeTriplingJoinCovered steps p = false ∧ nativeAlignedJoinCovered depth steps p = false := by
  obtain ⟨entry, miss⟩ := Finset.mem_filter.mp frontier
  have bad := (mem_falseStartPrefix.mp entry).2.2
  constructor
  · cases covered : nativeTriplingJoinCovered steps p with
    | false => rfl
    | true =>
      have same := native_tripling_join_covered_sound convergenceLabel convergenceLabel_half
        convergenceLabel_odd covered
      rw [bad, (convergenceLabel_true _).mpr triple] at same
      contradiction
  · cases covered : nativeAlignedJoinCovered depth steps p with
    | false => rfl
    | true =>
      obtain ⟨positive, same⟩ := native_aligned_join_covered_sound convergenceLabel convergenceLabel_half
        convergenceLabel_odd covered
      have good := (no_false_dyadic_ancestor_iff _ _).mp miss depth proper positive
      rw [good, bad] at same
      contradiction

theorem least_counterexample_nearby_reverse_or_eight_classes {n : Nat}
    (large : 500 ≤ n) (bad : ¬ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    (∃ p, n ≤ p ∧ 2 * p ≤ 3 * n ∧ p % 8 = 7 ∧
      p ∈ falseDyadicFrontierPrefix convergenceLabel p ∧ ReachesOne (3 * p)) ∨
      n % 65536 ∈ nearbyReverseSurvivingResidues := by
  have residues := (least_failure_avoids_expanding_branch_descents large bad least).1
  have hard : n % 8 = 7 ∨ n % 64 = 27 ∨ n % 64 = 59 := by
    simp only [sixStepHardResidues, List.mem_cons, List.not_mem_nil, or_false] at residues
    rcases residues with r | r | r | r | r | r | r <;> omega
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  have moved := least_false_nearby_reverse_or_two_classes convergenceLabel convergenceLabel_half
    convergenceLabel_odd base large ((convergenceLabel_false n).mpr bad)
    (fun m pos below => (convergenceLabel_true m).mpr (least m pos below)) hard
  rcases moved with ⟨p, close, seven, source, triple⟩ | remaining
  · obtain ⟨_, pos, false_p⟩ := mem_falseStartPrefix.mp (Finset.mem_filter.mp source).1
    have above : n ≤ p := by
      by_contra! below
      exact ((convergenceLabel_false p).mp false_p) (least p pos below)
    exact Or.inl ⟨p, above, close, seven, source, (convergenceLabel_true _).mp triple⟩
  · exact Or.inr (nearby_reverse_remaining_of_native_search remaining
      (least_failure_avoids_native_inverse_descents bad least 16))

/-- The remaining initial classes or the first false prefixes ending
in three ones suffice for the exact target. -/
theorem exact_target_iff_seven_mod_eight_frontier_and_eight_classes :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    (∀ p, 0 < p → p % 8 = 7 →
      (∀ j, 0 < j → 0 < p / 2 ^ j → ReachesOne (p / 2 ^ j)) → ReachesOne p) ∧
    (∀ n, 0 < n → n % 65536 ∈ nearbyReverseSurvivingResidues → ReachesOne n) := by
  constructor
  · intro all
    exact ⟨fun p pos _ _ => all p pos, fun n pos _ => all n pos⟩
  · rintro ⟨seven, remaining⟩ n positive
    by_contra failed
    obtain ⟨first, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    rcases least_counterexample_nearby_reverse_or_eight_classes large least_failed smaller with reverse | residual
    · obtain ⟨p, _, _, last, source, _⟩ := reverse
      obtain ⟨entry, miss⟩ := Finset.mem_filter.mp source
      obtain ⟨_, pos, bad⟩ := mem_falseStartPrefix.mp entry
      exact ((convergenceLabel_false p).mp bad) (seven p pos last (fun j depth part =>
        (convergenceLabel_true _).mp ((no_false_dyadic_ancestor_iff _ _).mp miss j depth part)))
    · exact least_failed (remaining first (by omega) residual)

/-- Verified affine paths extend the nearby reverse alternative through
57 of the 64 lifts of the earlier eight classes. -/
theorem least_counterexample_nearby_reverse_or_seven_classes {n : Nat}
    (large : 500 ≤ n) (bad : ¬ReachesOne n) (least : ∀ m, 0 < m → m < n → ReachesOne m) :
    (∃ p, n ≤ p ∧ 6 * p ≤ 11 * n ∧ p % 8 = 7 ∧
      p ∈ falseDyadicFrontierPrefix convergenceLabel p ∧ ReachesOne (3 * p)) ∨
      n % 524288 ∈ nearbyReverseFinalResidues := by
  rcases least_counterexample_nearby_reverse_or_eight_classes large bad least with reverse | remaining
  · obtain ⟨p, lower, close, suffix, source, triple⟩ := reverse
    exact Or.inl ⟨p, lower, by omega, suffix, source, triple⟩
  cases tested : nativeNearbyReverseCovered 19 n with
  | false => exact Or.inr (nearby_reverse_final_of_native_search remaining tested)
  | true =>
    have n_bad := (convergenceLabel_false n).mpr bad
    rcases native_nearby_reverse_covered_sound convergenceLabel convergenceLabel_half
        convergenceLabel_odd tested with smaller | reverse
    · obtain ⟨m, positive, below, same⟩ := smaller
      exact False.elim (((convergenceLabel_false m).mp (same.trans n_bad)) (least m positive below))
    · obtain ⟨p, suffix, close, same⟩ := reverse
      have positive : 0 < p := by omega
      have p_bad := same.trans n_bad
      have lower : n ≤ p := by
        by_contra! below
        exact ((convergenceLabel_false p).mp p_bad) (least p positive below)
      have source : p ∈ falseDyadicFrontierPrefix convergenceLabel p := by
        refine Finset.mem_filter.mpr ⟨mem_falseStartPrefix.mpr ⟨le_rfl, positive, p_bad⟩, ?_⟩
        apply (no_false_dyadic_ancestor_iff convergenceLabel p).mpr
        intro j depth initial
        have divisor : 2 ≤ 2 ^ j := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) depth
        have upper : p / 2 ^ j ≤ p / 2 := Nat.div_le_div_left divisor (by decide)
        exact (convergenceLabel_true _).mpr (least _ initial (by omega))
      have triple := false_frontier_seven_mod_eight_has_true_triple convergenceLabel
        convergenceLabel_half convergenceLabel_odd source suffix
      exact Or.inl ⟨p, lower, close, suffix, source, (convergenceLabel_true _).mp triple⟩

theorem exact_target_iff_seven_mod_eight_frontier_and_seven_classes :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    (∀ p, 0 < p → p % 8 = 7 →
      (∀ j, 0 < j → 0 < p / 2 ^ j → ReachesOne (p / 2 ^ j)) → ReachesOne p) ∧
    (∀ n, 0 < n → n % 524288 ∈ nearbyReverseFinalResidues → ReachesOne n) := by
  constructor
  · intro all
    exact ⟨fun p pos _ _ => all p pos, fun n pos _ => all n pos⟩
  · rintro ⟨seven, remaining⟩ n positive
    by_contra failed
    obtain ⟨first, large, least_failed, smaller⟩ := exists_least_counterexample ⟨n, positive, failed⟩
    rcases least_counterexample_nearby_reverse_or_seven_classes large least_failed smaller with reverse | residual
    · obtain ⟨p, _, _, last, source, _⟩ := reverse
      obtain ⟨entry, miss⟩ := Finset.mem_filter.mp source
      obtain ⟨_, pos, bad⟩ := mem_falseStartPrefix.mp entry
      exact ((convergenceLabel_false p).mp bad) (seven p pos last (fun j depth part =>
        (convergenceLabel_true _).mp ((no_false_dyadic_ancestor_iff _ _).mp miss j depth part)))
    · exact least_failed (remaining first (by omega) residual)

#print axioms least_counterexample_nearby_reverse_or_seven_classes
#print axioms exact_target_iff_seven_mod_eight_frontier_and_seven_classes

/-- A reverse failure is sufficient to detect a counterexample even
when every positive binary prefix of its triple must converge. -/
theorem exact_target_iff_no_reverse_with_true_triple_prefixes :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔
    ∀ p, 0 < p →
      (∀ j, 0 < j → 0 < p / 2 ^ j → ReachesOne (p / 2 ^ j)) →
      (∀ j, 0 < (3 * p) / 2 ^ j → ReachesOne ((3 * p) / 2 ^ j)) →
      ReachesOne p := by
  constructor
  · exact fun all p positive _ _ => all p positive
  · intro excludes n positive
    by_contra failure
    have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
    obtain ⟨a, c, witness⟩ := ternary_cone_minimum_reverse convergenceLabel
      convergenceLabel_half convergenceLabel_odd base ⟨n, positive, (convergenceLabel_false _).mpr failure⟩
    let p := dyadicTernaryFloor a (c + 1)
    obtain ⟨p_pos, _, p_bad, _, proper, triple, _⟩ := witness
    exact ((convergenceLabel_false p).mp p_bad) (excludes p p_pos
      (fun j depth pos => (convergenceLabel_true _).mp (proper j depth pos))
      (fun j pos => (convergenceLabel_true _).mp (triple j pos)))

#print axioms exact_target_iff_no_reverse_with_true_triple_prefixes

def AllIntegralRisePartnersReachOne (n : Nat) : Prop :=
  ∀ c length, 0 < c → 6 * c ≤ length → ElevenRiseRun n length →
    2 ^ c ∣ ((elevenRise^[length]) n) + 5 →
    ReachesOne (elevenRiseScaledPartner c ((elevenRise^[length]) n))

def AllEarlierRisePartnersReachOne (n : Nat) : Prop :=
  ∀ c j length, 0 < c → j + 6 * c ≤ length → ElevenRiseRun n length →
    2 ^ c ∣ 8 ^ j * (((elevenRise^[length]) n) + 5) →
    ReachesOne (elevenRiseMixedPartner c j ((elevenRise^[length]) n))

theorem integral_rise_partners_of_earlier_rise_partners {n : Nat}
    (all : AllEarlierRisePartnersReachOne n) : AllIntegralRisePartnersReachOne n := by
  intro c length positive long run integral
  have good := all c 0 length positive (by simpa only [Nat.zero_add] using long) run
    (by simpa only [pow_zero, Nat.one_mul] using integral)
  simpa only [elevenRiseMixedPartner, elevenRiseScaledPartner, pow_zero, Nat.one_mul] using good

def OneHalvingAfterInitialOddRun (n : Nat) : Prop :=
  ∀ k u, n = 2 ^ (k + 3) * u - 1 → u % 2 = 1 → ((3 : Nat) ^ (k + 3) * u - 1) % 4 = 2

def AvoidsEarlierPureOddPartnerExits (n : Nat) : Prop :=
  ∀ k u, n = 2 ^ (k + 3) * u - 1 → 0 < u →
    ¬EarlierPureOddPartnerJoiningExit ((3 : Nat) ^ (k + 3) * u - 1)

def AlternatingRiseExitRestrictions (length z : Nat) : Prop :=
  ¬ReachesOne z ∧ ReachesOne (oddThenRisePartner length z) ∧ ¬AlternatingRiseComparisonJoiningExit length z

def AlternatingRiseComparisonsFrom (n : Nat) : Prop :=
  (∃ clock, ∀ schedule z, AlternatingRisePath n schedule z →
    (schedule ≠ [] → 11 * schedule.sum + 3 * schedule.length + 5 < clock) ∧
    (∀ periods v rounds, 0 < periods → 0 < v → z + 17 = 2048 ^ periods * v →
      ElevenRiseRun (2187 ^ periods * v - 17) rounds →
      11 * schedule.sum + 3 * schedule.length + (2 * rounds + 11 * periods) < clock)) ∧
  (∃ schedule z, AlternatingRisePath n schedule z ∧ AlternatingRiseExitRestrictions 3 z ∧
    ¬∃ periods u, 0 < periods ∧ z + 17 = 2 ^ (11 * periods + 2) * u ∧
      2187 ^ periods * u % 32 = 11) ∧
  (∀ schedule z, AlternatingRisePath n schedule z →
    AlternatingRiseExitRestrictions 3 z ∧
    (∀ periods v rounds, 0 < periods → 0 < v → z + 17 = 2048 ^ periods * v →
      ElevenRiseRun (2187 ^ periods * v - 17) rounds →
      AlternatingRiseExitRestrictions (3 + rounds) ((elevenRise^[rounds]) (2187 ^ periods * v - 17))))

private theorem alternating_rise_exit_restrictions_from_labels {length z : Nat}
    (bad : convergenceLabel z = false) (good : convergenceLabel (oddThenRisePartner length z) = true) :
    AlternatingRiseExitRestrictions length z := by
  refine ⟨(convergenceLabel_false _).mp bad, (convergenceLabel_true _).mp good, ?_⟩
  intro exit
  rw [alternating_rise_comparison_joins_at_exit convergenceLabel convergenceLabel_half convergenceLabel_odd exit,
    bad] at good
  contradiction

private theorem alternating_rise_comparisons_from_labels {n : Nat}
    (bad : convergenceLabel n = false) (good : convergenceLabel (oddThenRisePartner 3 n) = true) :
    AlternatingRiseComparisonsFrom n := by
  obtain ⟨clock, hit⟩ := shortcut_hits_one_of_reaches_one ((convergenceLabel_true _).mp good)
  refine ⟨⟨clock, ?_⟩, ?_, ?_⟩
  · intro schedule z path
    exact ⟨fun nonempty => alternating_rise_path_companion_clock_lt_hit path nonempty hit,
      fun _ _ _ positive v_pos entry run => alternating_rise_path_and_tail_clock_lt_hit path positive v_pos entry run hit⟩
  · obtain ⟨schedule, z, path, terminal⟩ := alternating_rise_terminal_of_companion_hit hit
    obtain ⟨native, comparison⟩ := alternating_rise_path_preserves_comparison convergenceLabel
      convergenceLabel_half convergenceLabel_odd path
    refine ⟨schedule, z, path, alternating_rise_exit_restrictions_from_labels (native.trans bad)
      (comparison.trans good), ?_⟩
    intro continues
    obtain ⟨periods, y, step⟩ := alternating_rise_can_continue_iff.mpr continues
    exact terminal periods y step
  intro schedule z path
  obtain ⟨native, comparison⟩ := alternating_rise_path_preserves_comparison convergenceLabel
    convergenceLabel_half convergenceLabel_odd path
  have z_bad := native.trans bad
  have z_good := comparison.trans good
  refine ⟨alternating_rise_exit_restrictions_from_labels z_bad z_good, ?_⟩
  intro periods v rounds positive v_pos entry run
  obtain ⟨next, companion⟩ := alternating_rise_terminal_preserves_comparison convergenceLabel
    convergenceLabel_half convergenceLabel_odd positive v_pos entry run
  exact alternating_rise_exit_restrictions_from_labels (next.trans z_bad) (companion.trans z_good)

def OddThenRiseRestrictions (n : Nat) : Prop :=
  ∀ k u length, n = 2 ^ (k + 3) * u - 1 → u % 2 = 1 → 0 < length →
    ElevenRiseRun (pureOddThenHalf k u) length →
    let z := (elevenRise^[length]) (pureOddThenHalf k u)
    ReachesOne (oddThenRisePartner length z) ∧ ¬OddThenRiseJoiningExit length z ∧
    (3 ^ (2 * length + 2) ∣ z + 5 ∧ ¬3 ^ (2 * length + 3) ∣ z + 5) ∧
    (∀ depth, 0 < depth → depth ≤ k + 3 → 0 < n / 2 ^ depth →
      ReachesOne (oddThenRisePrefixComparison depth length z)) ∧
    (length = 1 → z % 32768 ≠ 12629) ∧
    (∀ center other a b periods v, RiseCyclePhasePair length center other a b →
      0 < periods → 0 < v → z + center = b * (2048 ^ periods * v) →
      let w := b * (2187 ^ periods * v) - center
      let e := elevenCycleEntryTernaryExponent center
      ReachesOne (oddThenRisePartner length w) ∧ ¬RiseCyclePartnerJoiningExit length w ∧
      (3 ^ (7 * periods + e) ∣ w + center ∧ ¬3 ^ (7 * periods + e + 1) ∣ w + center)) ∧
    (length = 4 → ∀ periods v, 0 < periods → 0 < v → z + 17 = 2048 ^ periods * v →
      let w := 2187 ^ periods * v - 17
      ReachesOne (oddThenRisePartner 3 w) ∧ ¬RiseCyclePartnerJoiningExit 3 w) ∧
    (length = 3 → AlternatingRiseComparisonsFrom z ∧
      ∀ q, z + 17 = 24576 * q → ReachesOne (q + 6) ∧
        (∀ r a, q = 2 ^ (2 * r + 6) * a → ReachesOne (3 ^ (r + 2) * a + 1)) ∧
        (∀ r, 19683 * q = 16384 * r + 1 → ReachesOne (r + 15) ∧
          (∀ s, 19683 * r = 16384 * s + 1 → ReachesOne (s + 29) ∧
            (∀ t, 19683 * s = 16384 * t + 1 → ReachesOne ((t + 70) / 81)))) ∧
        (∀ periods u r, 2 ≤ periods → q = 2 ^ (11 * (periods - 1)) * u →
          3 ^ (7 * periods + 2) * u = 16384 * r + 1 →
          ∃ d c, 3 * periods ≤ 2 * d + 12 ∧ r < 3 ^ d * c ∧
            3 ^ d * c ≤ r + 875 * 3 ^ d ∧ ReachesOne c) ∧
        (∀ periods y, AlternatingRiseStep z periods y →
          ∃ r d c, y + 17 = 48 * r ∧ 3 * periods + 6 ≤ 2 * d ∧ r < 3 ^ d * c ∧
            3 ^ d * c ≤ r + 22 * 3 ^ d ∧ ReachesOne c)) ∧
    (length = 4 → 16 ∣ z + 17 → AlternatingRiseComparisonsFrom z)

private theorem odd_then_rise_restrictions_of_false_with_true_prefixes {n : Nat}
    (bad : convergenceLabel n = false) (half : convergenceLabel (n / 2) = true)
    (prefixes : ∀ j, 0 < j → 0 < n / 2 ^ j → convergenceLabel (n / 2 ^ j) = true) :
    OddThenRiseRestrictions n := by
  intro k u length form odd positive run
  have initial_comparison := pure_odd_then_rise_comparison_true convergenceLabel convergenceLabel_half
    convergenceLabel_odd form odd half positive run
  have initial_failure := pure_odd_then_rise_exit_false convergenceLabel convergenceLabel_half
    convergenceLabel_odd form odd bad run
  have eighth_pos : 0 < n / 8 := by
    by_contra! small
    have scale : (2 : Nat) ^ (k + 3) * u = 8 * (2 ^ k * u) := by
      rw [pow_add, show (2 : Nat) ^ 3 = 8 by decide]
      ac_rfl
    have factor_pos : 0 < (2 : Nat) ^ k * u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have seven : n = 7 := by omega
    rw [seven] at bad
    exact (convergenceLabel_false 7).mp bad ⟨16, by decide⟩
  have eighth : convergenceLabel (n / 8) = true := by
    simpa only [show (2 : Nat) ^ 3 = 8 by decide] using
      prefixes 3 (by decide) (by simpa only [show (2 : Nat) ^ 3 = 8 by decide] using eighth_pos)
  refine ⟨(convergenceLabel_true _).mp initial_comparison,
    false_with_true_half_avoids_odd_then_rise_joins convergenceLabel convergenceLabel_half
      convergenceLabel_odd form odd bad half positive run,
    pure_odd_then_rise_terminal_ternary_divisibility odd run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro depth depth_pos within prefix_pos
    exact (convergenceLabel_true _).mp (pure_odd_then_rise_prefix_comparison_true convergenceLabel
      convergenceLabel_half convergenceLabel_odd form odd within (prefixes depth depth_pos prefix_pos) run)
  · rintro rfl
    exact false_with_true_eighth_avoids_one_rise_exit convergenceLabel convergenceLabel_half
      convergenceLabel_odd form odd bad eighth run
  · intro center other a b periods v pair periods_pos v_pos entry
    obtain ⟨still_bad, good⟩ := rise_then_eleven_cycle_comparison convergenceLabel convergenceLabel_half
      convergenceLabel_odd form odd bad half pair run periods_pos v_pos entry
    refine ⟨(convergenceLabel_true _).mp good, ?_,
      rise_then_eleven_cycle_terminal_ternary_divisibility odd pair run periods_pos v_pos entry⟩
    intro joins
    have same := rise_cycle_partner_joins_at_exit convergenceLabel convergenceLabel_half convergenceLabel_odd joins
    rw [same, still_bad] at good
    contradiction
  · rintro rfl periods v periods_pos v_pos entry
    obtain ⟨still_bad, good⟩ := four_rises_then_eleven_cycle_comparison convergenceLabel
      convergenceLabel_half convergenceLabel_odd form odd bad half run periods_pos v_pos entry
    refine ⟨(convergenceLabel_true _).mp good, ?_⟩
    intro joins
    have same := rise_cycle_partner_joins_at_exit convergenceLabel convergenceLabel_half convergenceLabel_odd joins
    rw [same, still_bad] at good
    contradiction
  · rintro rfl
    refine ⟨alternating_rise_comparisons_from_labels initial_failure initial_comparison, ?_⟩
    intro q aligned
    have good := eighth_prefix_supplies_aligned_cofactor convergenceLabel convergenceLabel_half
      convergenceLabel_odd form odd eighth run aligned
    refine ⟨(convergenceLabel_true _).mp good, ?_, ?_, ?_, ?_⟩
    · intro r a form
      rw [form] at good
      apply (convergenceLabel_true _).mp
      have walk := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
        (2 * r + 6) (2 ^ (2 * r + 6) * a + 6)
      rw [aligned_eighth_prefix_follows_positive_cycle] at walk
      exact walk.trans good
    · simpa only [convergenceLabel_true] using
        aligned_eighth_prefix_one_period_labels convergenceLabel convergenceLabel_half convergenceLabel_odd good
    · intro periods u r multiple source relation
      obtain ⟨d, _, budget, lower, upper, _⟩ := aligned_eighth_prefix_multiple_period_forward multiple relation
      let c := (shortcut^[11 * periods + 3]) (q + 6)
      rw [← source] at lower upper
      have c_good : convergenceLabel c = true :=
        (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
          (11 * periods + 3) (q + 6)).trans good
      exact ⟨d, c, budget, lower, upper, (convergenceLabel_true _).mp c_good⟩
    · intro periods y step
      have positive := (alternating_rise_step_iff_exponents.mp step).1
      obtain ⟨r, u, endpoint, source, relation⟩ := reset_eighth_cofactor_relation step aligned
      obtain ⟨d, budget, lower, upper⟩ := reset_eighth_prefix_forward positive relation
      let c := (shortcut^[11 * (periods - 1) + 5]) (q + 6)
      rw [← source] at lower upper
      have c_good : convergenceLabel c = true :=
        (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
          (11 * (periods - 1) + 5) (q + 6)).trans good
      exact ⟨r, d, c, endpoint, budget, lower, upper, (convergenceLabel_true _).mp c_good⟩
  · rintro rfl ⟨v, entry⟩
    have rebase := four_rise_partner_joins_three_at_cycle_entry convergenceLabel convergenceLabel_half
      convergenceLabel_odd entry
    exact alternating_rise_comparisons_from_labels initial_failure (rebase.symm.trans initial_comparison)

def RankedAlternatingExitRestrictions (p : Nat) : Prop :=
  ∀ k u periods y, p = 2 ^ (k + 3) * u - 1 → u % 2 = 1 → 2 ≤ periods →
    ElevenRiseRun (pureOddThenHalf k u) 3 →
    AlternatingRiseStep ((elevenRise^[3]) (pureOddThenHalf k u)) periods y →
    (3 : Nat) ^ (k + 9) ≤ 2 ^ (k + 9 + 4 * periods) →
    ReachesOne (y + 18) ∧ ¬AlternatingResetEighteenJoiningExit y

private theorem ranked_alternating_exit_restrictions {a d p shift : Nat}
    (shift_le : shift ≤ 1) (shape : p = dyadicTernaryFloor a d + shift)
    (bad : convergenceLabel p = false)
    (earlier : ∀ e < d, ∀ b, 0 < dyadicTernaryFloor b e → convergenceLabel (dyadicTernaryFloor b e) = true) :
    RankedAlternatingExitRestrictions p := by
  intro k u periods y form odd multiple run step growth
  have good := ternary_rank_supplies_alternating_exit_plus_eighteen convergenceLabel convergenceLabel_half
    convergenceLabel_odd multiple shift_le shape form odd run step growth earlier
  refine ⟨(convergenceLabel_true _).mp good, ?_⟩
  intro joins
  have bad_entry := pure_odd_then_rise_exit_false convergenceLabel convergenceLabel_half convergenceLabel_odd form odd bad run
  have bad_exit := (alternating_rise_step_preserves_comparison convergenceLabel convergenceLabel_half
    convergenceLabel_odd step).1.trans bad_entry
  rw [alternating_reset_eighteen_joins convergenceLabel convergenceLabel_half convergenceLabel_odd joins, bad_exit] at good
  contradiction

private theorem rounded_moderate_short_tail_outcome {a B : Nat} (short : a < 91)
    (positive : 0 < B) (small : B < 389) (unit : ((2 : Nat) ^ a + B) % 3 ≠ 0) :
    shortcutHitsOne a B = true ∨ ReachesOne (2 ^ a + B) := by
  induction a generalizing B with
  | zero =>
    change shortcutHitsOne 0 B = true ∨ ReachesOne (1 + B)
    exact Or.inr (small_reaches_one (by omega) (by omega))
  | succ a ih =>
    by_cases large : 500 ≤ (2 : Nat) ^ (a + 1) + B
    · by_cases odd : B % 2 = 1
      · have checked := checked_rounded_moderate_short_tail short odd small
        rcases roundedModerateTailCheck_sound large unit checked with hits | ⟨j, _, pos, low⟩
        · exact Or.inl hits
        · have good := (convergenceLabel_true _).mpr (small_reaches_one pos low)
          exact Or.inr ((convergenceLabel_true _).mp
            ((shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd j _).symm.trans good))
      · have even : B % 2 = 0 := by omega
        have core_step : shortcut B = B / 2 := by simp only [shortcut, if_pos even]
        have lifted_step : shortcut ((2 : Nat) ^ (a + 1) + B) = 2 ^ a + B / 2 := by
          rw [pow_succ']
          simp only [shortcut, if_pos (by omega : (2 * (2 : Nat) ^ a + B) % 2 = 0)]
          omega
        have next_unit := shortcut_prime_to_three (Or.inr unit)
        rw [lifted_step] at next_unit
        rcases ih (B := B / 2) (by omega) (by omega) (by omega) next_unit with hits | good
        · exact Or.inl (by simp only [shortcutHitsOne, core_step, hits, Bool.or_true])
        · have color := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd 1
            ((2 : Nat) ^ (a + 1) + B)).symm
          change convergenceLabel (2 ^ (a + 1) + B) = convergenceLabel (shortcut (2 ^ (a + 1) + B)) at color
          rw [lifted_step] at color
          exact Or.inr ((convergenceLabel_true _).mp (color.trans ((convergenceLabel_true _).mpr good)))
    · exact Or.inr (small_reaches_one (positive.trans_le (Nat.le_add_left _ _)) (by omega))

def RoundedExhaustionReduction (d t : Nat) : Prop :=
  2 * d ≤ t + 13

def RoundedLateClockRestrictions (a d p : Nat) : Prop :=
  (∀ t ≤ a, a - t ≤ 8 → oddSteps t p < d → t + 14 ≤ 2 * oddSteps t p) ∧
  (2 * d ≤ a + 15 → ∃ t ≤ a, oddSteps t p = d) ∧
  (1 < d → ∀ t ≤ a, oddSteps t p = d →
    RoundedExhaustionReduction d t →
    ∃ m, (shortcut^[a]) p = 3 ^ m + 2 ∧ m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2)) ∧
  (∀ t ≤ a, 0 < t → oddSteps t p < d → 2 * oddSteps t p = t + 1 →
    let n := (shortcut^[t]) p
    ReachesOne (n - 1) ∧ (t < a → n % 8 = 1 ∨ n % 8 = 7 ∨ n % 16 = 11))

/-- The exact target admits a least-denominator witness when both adjacent
roundings are used. That witness is a ceiling and starts with two odds. -/
theorem counterexample_has_rounded_ternary_ceiling
    (failure : ∃ n, 0 < n ∧ ¬ReachesOne n) :
    ∃ a d p, 11 ≤ a ∧ (d = 1 ∨ 4 ≤ d) ∧ p = dyadicTernaryFloor a d + 1 ∧ p % 4 = 3 ∧ ¬ReachesOne p ∧
      2 ^ a + (3 : Nat) ^ (d - 1) ≤ 3 ^ d * p ∧ ReachesOne (p - 1) ∧
      DyadicTernaryRounded (a - 1) (d - 1) (shortcut p - 1) ∧ ReachesOne (shortcut p - 1) ∧
      (∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → ReachesOne n) ∧
      (∀ h ≤ a, roundedReturnBy h p = false) ∧
      (∀ t, 0 < t → t ≤ a → (2 : Nat) ^ t * 3 ^ d ≤
        3 ^ oddSteps t p * (3 ^ d * p - 2 ^ a) + 3 ^ d * shortcutAffineIntercept p t) ∧
      (∀ t, 0 < t → t ≤ a → t < 2 * oddSteps t p) ∧
      (2 * d - 1 ≤ a → ∃ t B, t ≤ 2 * d - 1 ∧ oddSteps t p = d ∧ 0 < B ∧
        (shortcut^[t]) p = 2 ^ (a - t) + B ∧ (2 : Nat) ^ d * (B + 1) < 2 * 3 ^ d) ∧
      (1 < d → d ≤ 13 → 2 * d + 90 ≤ a ∧
        ∃ m, (shortcut^[a]) p = 3 ^ m + 2 ∧ m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2) ∧
          ∀ k w,
            ((3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * w → (3 ^ 101 * 9 ^ k * w : Nat) % 4096 ≠ 3993) ∧
            ((3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 1) * w → (3 * (3 ^ 101 * 9 ^ k * w) : Nat) % 8192 ≠ 1783) ∧
            ((3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 2) * w → (3 * (3 ^ 101 * 9 ^ k * w) : Nat) % 16384 ≠ 3713)) ∧
      (d = 1 → ∃ m, a = 2 * m + 1 ∧ ¬ReachesOne ((3 : Nat) ^ m + 1) ∧ m % 32 ≠ 29 ∧
        ∀ r < m, ReachesOne ((3 : Nat) ^ r + 1)) ∧
      (d = 4 → ∃ m, m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2)) ∧
      (d = 5 → 3 ^ d * p - 2 ^ a ≠ 85) ∧
      OddThenRiseRestrictions p ∧ RankedAlternatingExitRestrictions p ∧ RoundedLateClockRestrictions a d p := by
  have one : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  obtain ⟨n, positive, bad⟩ := failure
  obtain ⟨a, d, p, _, d_pos, rounded, odd, fails, gap, shape, prior, next_rounds, next, proper, smaller, earlier_clock⟩ :=
    rounded_ternary_minimum_ceiling convergenceLabel convergenceLabel_half convergenceLabel_odd one
      ⟨n, positive, (convergenceLabel_false _).mpr bad⟩
  have p_pos : 0 < p := by omega
  have above : (2 : Nat) ^ a < 3 ^ d * p :=
    (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide) : 0 < (3 : Nat) ^ (d - 1))).trans_le gap
  have p_large : 500 ≤ p := by
    by_contra! small
    exact (convergenceLabel_false _).mp fails (small_reaches_one p_pos small)
  have distance : (3 : Nat) ^ d * (p - 1) < 2 ^ a := by
    have cap : (3 : Nat) ^ d * p < 2 ^ a + 3 ^ d := rounded.1
    have expanded : (3 : Nat) ^ d * p = 3 ^ d * (p - 1) + 3 ^ d := by
      calc
        _ = (3 : Nat) ^ d * (p - 1 + 1) := by rw [Nat.sub_add_cancel p_pos]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [expanded] at cap
    omega
  have a_large : 11 ≤ a := by
    by_contra! shallow
    have numerator : (2 : Nat) ^ a ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have denominator : (3 : Nat) ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have bound : 3 * (p - 1) ≤ (3 : Nat) ^ d * (p - 1) := Nat.mul_le_mul_right _ denominator
    omega
  have avoid : ∀ h ≤ a, roundedReturnBy h p = false := fun h clock =>
    rounded_minimum_avoids_return_by convergenceLabel convergenceLabel_half convergenceLabel_odd
      rounded above (by omega) clock fails smaller
  have all_gaps (t : Nat) (tick : 0 < t) (clock : t ≤ a) :
      (2 : Nat) ^ t * 3 ^ d ≤ 3 ^ oddSteps t p * (3 ^ d * p - 2 ^ a) +
        3 ^ d * shortcutAffineIntercept p t :=
    rounded_minimum_gap_bound convergenceLabel convergenceLabel_half convergenceLabel_odd
      above (by omega) tick clock fails smaller
  have one_power_good (before : 1 < d) (m : Nat) :
      convergenceLabel ((3 : Nat) ^ m + 1) = true := by
    obtain ⟨q, pos, band, walk⟩ := rounded_denominator_one_represents_power m
    have q_good := smaller _ 1 q before pos band
    have good := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
      (2 * m + 1) q).trans q_good
    rwa [walk] at good
  have denominator_range : d = 1 ∨ 4 ≤ d := by
    by_contra! outside
    have possibilities : d = 2 ∨ d = 3 := by omega
    rcases rounded_ceiling_at_two_or_three a_large possibilities rounded odd gap with returns | ⟨m, walk⟩
    · rw [avoid 4 (by omega)] at returns
      contradiction
    · have still_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
        a p).trans fails
      rw [walk, one_power_good (by omega) m] at still_bad
      contradiction
  have majority := rounded_survival_has_odd_majority rounded (by omega) all_gaps
  have core := fun available => rounded_exhaustion_core_by_twice_denominator d_pos rounded above available majority
  have majority_weak (t : Nat) (clock : t ≤ a) : t ≤ 2 * oddSteps t p := by
    by_cases zero : t = 0
    · omega
    · exact (majority t (by omega) clock).le
  have orbit_large (t : Nat) : 500 ≤ (shortcut^[t]) p := by
    have positive : 0 < (shortcut^[t]) p := by
      by_contra! zero
      have lower := (affine_envelope t p).1
      rw [show (shortcut^[t]) p = 0 by omega, Nat.mul_zero] at lower
      have product := Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 3) (n := oddSteps t p)) p_pos
      omega
    by_contra! small
    have still_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd t p).trans fails
    exact (convergenceLabel_false _).mp still_bad (small_reaches_one positive small)
  have classify_tail {t B u : Nat} (above_one : 1 < d) (enough : t + u ≤ a)
      (image : (shortcut^[t]) p = 2 ^ (a - t) + B) (hit : (shortcut^[u]) B = 1) :
      ∃ m, (shortcut^[a]) p = 3 ^ m + 2 ∧ m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2) := by
    have bad_at := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd a p).trans fails
    rcases rounded_exhaustion_tail_reaches_power enough image hit with ⟨m, endpoint⟩ | ⟨m, endpoint⟩
    · rw [endpoint, one_power_good above_one m] at bad_at
      contradiction
    · rw [endpoint] at bad_at
      exact ⟨m, endpoint, false_power_three_plus_two_requires_exponent_two convergenceLabel convergenceLabel_half
        convergenceLabel_odd (one_power_good above_one m) bad_at, (convergenceLabel_false _).mp bad_at⟩
  have late : RoundedLateClockRestrictions a d p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t clock last unspent
      exact rounded_unexhausted_late_window_surplus rounded above all_gaps clock last
        (majority_weak t clock) unspent (orbit_large t)
    · intro available
      exact shortcut_attains_odd_count (rounded_denominator_exhausted_by_terminal_clock rounded above all_gaps
        (majority_weak a (le_refl a)) (orbit_large a) available)
    · intro above_one t clock exhausted balance
      have moderate : 2 * d ≤ t + 13 := balance
      obtain ⟨B, B_pos, image, _⟩ := rounded_exhaustion_core rounded above clock exhausted
      have majority_d : t ≤ 2 * d := by simpa only [exhausted] using majority_weak t clock
      have B_bound : B + 1 < 390 := rounded_exhaustion_core_below_of_surplus rounded above all_gaps clock
        exhausted majority_d moderate image (by decide)
      by_cases short : a - t < 91
      · have tick : 0 < t := by
          by_contra! not_pos
          rw [show t = 0 by omega, oddSteps] at exhausted
          omega
        have unit : ((shortcut^[t]) p) % 3 ≠ 0 := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero tick.ne'
          rw [Function.iterate_succ_apply]
          exact iterate_prime_to_three j (shortcut_prime_to_three (Or.inl (by omega : p % 2 ≠ 0)))
        rw [image] at unit
        rcases rounded_moderate_short_tail_outcome short B_pos (by omega : B < 389) unit with hit_by_clock | good
        · obtain ⟨u, within, hit⟩ := shortcutHitsOne_timed hit_by_clock
          exact classify_tail above_one (by omega) image hit
        · have still_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd t p).trans fails
          rw [image] at still_bad
          exact ((convergenceLabel_false _).mp still_bad good).elim
      · obtain ⟨u, within, hit⟩ := shortcutHitsOne_timed (small_shortcut_hit B_pos (by omega))
        exact classify_tail above_one (by omega) image hit
    · intro t clock tick unspent balance
      let n := (shortcut^[t]) p
      have large : 500 ≤ n := orbit_large t
      have band := rounded_unit_surplus_preceding_neighbor rounded above all_gaps clock tick unspent balance
        (by omega : 0 < n)
      have good := smaller (a - t) (d - oddSteps t p) (n - 1) (by omega) (by omega) band
      refine ⟨(convergenceLabel_true _).mp good, ?_⟩
      intro live
      have n_odd : n % 2 = 1 := by
        by_contra! wrong
        have even : n % 2 = 0 := by omega
        have unchanged : oddSteps (t + 1) p = oddSteps t p := by
          change oddSteps t p + n % 2 = oddSteps t p
          rw [even, Nat.add_zero]
        have next := majority (t + 1) (by omega) (by omega)
        omega
      have half_form : n - 1 = 2 * (n / 2) := by omega
      rw [half_form, convergenceLabel_half] at good
      have still_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd t p).trans fails
      exact odd_false_with_true_half_suffix convergenceLabel convergenceLabel_half convergenceLabel_odd n_odd still_bad good
  have low_rank (above_one : 1 < d) (small : d ≤ 13) : 2 * d + 90 ≤ a ∧
      ∃ m, (shortcut^[a]) p = 3 ^ m + 2 ∧ m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2) ∧
        ∀ k w,
          ((3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k) * w → (3 ^ 101 * 9 ^ k * w : Nat) % 4096 ≠ 3993) ∧
          ((3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 1) * w → (3 * (3 ^ 101 * 9 ^ k * w) : Nat) % 8192 ≠ 1783) ∧
          ((3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + 2) * w → (3 * (3 ^ 101 * 9 ^ k * w) : Nat) % 16384 ≠ 3713) := by
    have available : 2 * d + 90 ≤ a := by
      by_contra! short
      have lower_rank := denominator_range.resolve_left (by omega)
      exact (convergenceLabel_false _).mp fails (shortcutHitsOne_sound
        (rounded_short_ceiling_hits_one lower_rank small short shape p_large odd gap))
    refine ⟨available, ?_⟩
    obtain ⟨t, B, cutoff, _, B_pos, image, bound⟩ := core (by omega)
    have B_small := rounded_exhaustion_core_below_three_eighty_nine small bound
    obtain ⟨u, within, hit⟩ := shortcutHitsOne_timed (small_shortcut_hit B_pos (by omega : B < 500))
    obtain ⟨m, endpoint, residue, failed⟩ := classify_tail above_one (by omega) image hit
    have bad_at := (convergenceLabel_false _).mpr failed
    refine ⟨m, endpoint, residue, failed, ?_⟩
    have impossible {j : Nat} (meeting :
        (shortcut^[j]) ((3 : Nat) ^ m + 2) = (shortcut^[j]) ((3 : Nat) ^ (m + 33) + 1)) : False := by
      have first := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd j ((3 : Nat) ^ m + 2)
      have second := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd j ((3 : Nat) ^ (m + 33) + 1)
      rw [meeting] at first
      have labels := first.symm.trans second
      rw [bad_at, one_power_good above_one (m + 33)] at labels
      contradiction
    intro k w
    exact ⟨fun factor residue => impossible (power_plus_two_meets_power_plus_one_thirty_three_above factor residue),
      fun factor residue => impossible (power_plus_two_meets_higher_power_at_ten_phase factor residue),
      fun factor residue => impossible (power_plus_two_meets_higher_power_at_five_phase factor residue)⟩
  have at_one : d = 1 → ∃ m, a = 2 * m + 1 ∧ ¬ReachesOne ((3 : Nat) ^ m + 1) ∧ m % 32 ≠ 29 ∧
      ∀ r < m, ReachesOne ((3 : Nat) ^ r + 1) := by
    intro one
    obtain ⟨m, time, walk⟩ := rounded_denominator_one_orbit (by omega : 0 < a)
      (by rwa [← one]) (by simpa only [one, pow_one] using above) (by omega)
    have power_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd a p).trans fails
    rw [walk] at power_bad
    have earlier_power (r : Nat) (before : r < m) : ReachesOne ((3 : Nat) ^ r + 1) := by
      obtain ⟨q, pos, earlier_rounded, earlier_walk⟩ := rounded_denominator_one_represents_power r
      have q_good := earlier_clock (2 * r + 1) q (by omega) pos (by simpa only [one] using earlier_rounded)
      have good := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
        (2 * r + 1) q).trans q_good
      rw [earlier_walk] at good
      exact (convergenceLabel_true _).mp good
    refine ⟨m, time, (convergenceLabel_false _).mp power_bad, ?_, earlier_power⟩
    intro residue
    have power_good := (convergenceLabel_true _).mpr (earlier_power (m - 1) (by omega))
    rw [← power_three_plus_one_joins_previous_at_twenty_nine convergenceLabel
      convergenceLabel_half convergenceLabel_odd residue] at power_good
    exact Bool.noConfusion (power_bad.symm.trans power_good)
  have at_four : d = 4 → ∃ m, m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2) := by
    intro four
    have large_clock : 16 ≤ a := by
      by_contra! short
      have numerator : (2 : Nat) ^ a ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      have gap_budget := distance
      rw [four] at gap_budget
      change 81 * (p - 1) < 2 ^ a at gap_budget
      omega
    have band : DyadicTernaryRounded a 4 p := by simpa only [four] using rounded
    have high := gap
    rw [four] at high
    change (2 : Nat) ^ a + 27 ≤ 81 * p at high
    rcases rounded_ceiling_at_four large_clock band odd high with (first | second) | ⟨m, walk⟩ | ⟨m, walk⟩
    · rw [avoid 4 (by omega)] at first
      contradiction
    · rw [avoid 6 (by omega)] at second
      contradiction
    · have still_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
        a p).trans fails
      rw [walk, one_power_good (by omega) m] at still_bad
      contradiction
    · have still_bad := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
        a p).trans fails
      rw [walk] at still_bad
      exact ⟨m, false_power_three_plus_two_requires_exponent_two convergenceLabel convergenceLabel_half
        convergenceLabel_odd (one_power_good (by omega) m) still_bad, (convergenceLabel_false _).mp still_bad⟩
  have at_five : d = 5 → 3 ^ d * p - 2 ^ a ≠ 85 := by
    intro five
    rw [five]
    apply rounded_denominator_five_gap_not_eighty_five (by omega)
    simpa only [five] using all_gaps 5 (by decide) (by omega)
  have half : convergenceLabel (p / 2) = true := by
    simpa only [pow_one] using proper 1 (by decide) (by simpa only [pow_one] using (show 0 < p / 2 by omega))
  have earlier (e : Nat) (before : e < d) (b : Nat) (pos : 0 < dyadicTernaryFloor b e) :
      convergenceLabel (dyadicTernaryFloor b e) = true :=
    smaller b e _ before pos (ternary_floor_is_rounded b e)
  exact ⟨a, d, p, a_large, denominator_range, shape, odd, (convergenceLabel_false _).mp fails, gap,
    (convergenceLabel_true _).mp prior, next_rounds, (convergenceLabel_true _).mp next,
    fun b e n before pos rounded => (convergenceLabel_true _).mp (smaller b e n before pos rounded),
    avoid, all_gaps, majority, core, low_rank, at_one, at_four, at_five,
    odd_then_rise_restrictions_of_false_with_true_prefixes fails half proper,
    ranked_alternating_exit_restrictions (by decide) shape fails earlier, late⟩

theorem binary_plus_one_reaches_one_iff_terminal (b : Nat) :
    ReachesOne ((2 : Nat) ^ b + 1) ↔ ReachesOne ((3 : Nat) ^ (b / 2 + b % 2) + (1 + b % 2)) := by
  have labels := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
    b ((2 : Nat) ^ b + 1)
  rw [shortcut_binary_plus_one_endpoint] at labels
  simp only [← convergenceLabel_true, labels]

theorem failed_power_plus_two_has_failed_binary_plus_one {m : Nat}
    (residue : m % 4 = 2) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    ∃ b, b % 8 = 3 ∧ ¬ReachesOne ((2 : Nat) ^ b + 1) := by
  let b := 2 * m - 1
  have binary_residue : b % 8 = 3 := by dsimp only [b]; omega
  have parity : b % 2 = 1 := by omega
  have exponent : b / 2 + b % 2 = m := by dsimp only [b]; omega
  refine ⟨b, binary_residue, fun good => bad ?_⟩
  have terminal := (binary_plus_one_reaches_one_iff_terminal b).mp good
  rw [exponent, parity] at terminal
  exact terminal

/-- A failing offset-two power with a convergent comparison and a long
signed prefix forces failure across a single factor of nine in the cofactor. -/
theorem failed_power_plus_two_has_shifted_ninth_failure {m k e w : Nat}
    (phase : e < 3) (factor : (3 : Nat) ^ m + 7 = 2 ^ (160 + 3 * k + e) * w)
    (good : ReachesOne ((3 : Nat) ^ (m + 33) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    let c := if e = 0 then 7 else if e = 1 then 10 else 5
    let u := if e = 0 then 3 * w else 9 * w
    ∃ j < 3, ReachesOne (8 ^ (50 + k + j) * u - c) ∧
      ¬ReachesOne (9 * (8 ^ (50 + k + j) * u) - c) := by
  have stable (n : Nat) : convergenceLabel (shortcut n) = convergenceLabel n :=
    shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd 1 n
  obtain ⟨j, before, lower, higher⟩ := power_offset_failure_has_ninth_edge convergenceLabel stable phase factor
    ((convergenceLabel_true _).mpr good) ((convergenceLabel_false _).mpr bad)
  exact ⟨j, before, (convergenceLabel_true _).mp lower, (convergenceLabel_false _).mp higher⟩

theorem failed_power_plus_two_deep_prefix_has_shifted_ninth_failure {m : Nat}
    (deep : (2 : Nat) ^ 160 ∣ 3 ^ m + 7)
    (good : ReachesOne ((3 : Nat) ^ (m + 33) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    let z := ((3 : Nat) ^ m + 7) / 512
    ∃ j < 3, ReachesOne (8 ^ j * z - 5) ∧ ¬ReachesOne (9 * (8 ^ j * z) - 5) := by
  let z := ((3 : Nat) ^ m + 7) / 512
  obtain ⟨room, product, meet⟩ := higher_power_plus_one_meets_shifted_binary_prefix deep
  have stable (n : Nat) : convergenceLabel (shortcut n) = convergenceLabel n :=
    shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd 1 n
  have right_good := (label_iterate_of_stable convergenceLabel stable 160 ((3 : Nat) ^ (m + 33) + 1)).trans
    ((convergenceLabel_true _).mpr good)
  rw [meet] at right_good
  have lower := (label_iterate_of_stable convergenceLabel stable 151 (z - 5)).symm.trans right_good
  have start : (3 : Nat) ^ m + 2 = 8 ^ 3 * z - 5 := by
    change (3 : Nat) ^ m + 2 = 512 * z - 5
    rw [product]
    exact (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
  have high := (label_iterate_of_stable convergenceLabel stable 9 ((3 : Nat) ^ m + 2)).trans
    ((convergenceLabel_false _).mpr bad)
  rw [start, shortcut_three_cycles_at_phase (Or.inl rfl) room 3] at high
  have low : convergenceLabel (9 ^ (0 : Nat) * z - 5) = true := by simpa only [pow_zero, Nat.one_mul] using lower
  obtain ⟨j, before, at_low, at_high⟩ := shifted_failure_has_ninth_edge convergenceLabel stable
    (Or.inl rfl : (5 : Nat) = 5 ∨ 5 = 7 ∨ 5 = 10) room (h := 0) (length := 3) low high
  simp only [Nat.zero_add] at at_low at_high
  exact ⟨j, before, (convergenceLabel_true _).mp at_low, (convergenceLabel_false _).mp at_high⟩

private theorem reaches_one_of_shortcut_meeting {x y i j : Nat}
    (meet : (shortcut^[i]) x = (shortcut^[j]) y) (good : ReachesOne y) : ReachesOne x := by
  have left := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd i x
  have right := shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd j y
  rw [meet] at left
  exact (convergenceLabel_true _).mp (left.symm.trans (right.trans ((convergenceLabel_true _).mpr good)))

private theorem reaches_one_third_of_odd_multiple {q : Nat}
    (odd : q % 2 ≠ 0) (even : (3 * q + 1) % 2 = 0) (good : ReachesOne (3 * q + 1)) : ReachesOne q := by
  apply reaches_one_of_shortcut_meeting (i := 1) (j := 1) _ good
  simp only [Function.iterate_one, shortcut, if_neg odd, if_pos even]

/-- The smaller failing triple retains the convergent binary core. -/
theorem failed_minus_one_lift_even_clock_descent {h j t u : Nat}
    (h_pos : 0 < h) (j_pos : 0 < j) (u_pos : 0 < u)
    (checked : powerOneShiftedJoinCheck (2 * j) 1 0 1 t (3 ^ h * u) = true)
    (divisor : 3 ∣ (2 : Nat) ^ (h + 2 * j) * u - 1)
    (good : ReachesOne u) (bad : ¬ReachesOne ((2 : Nat) ^ (h + 2 * j) * u - 1)) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ 3 * q = (2 : Nat) ^ h * u - 1 ∧
      3 * q < (2 : Nat) ^ (h + 2 * j) * u - 1 ∧ ReachesOne q ∧ ¬ReachesOne (3 * q) := by
  let y := (2 : Nat) ^ h * u - 1
  obtain ⟨y_pos, less, y_divides, shift, _⟩ := minus_one_lift_even_drop_data h_pos j_pos u_pos divisor
  change 3 ∣ y at y_divides
  change y + 1 = (2 : Nat) ^ h * u at shift
  let q := y / 3
  have three : 3 * q = y := Nat.mul_div_cancel' y_divides
  have even : (3 * q + 1) % 2 = 0 := by
    rw [three, shift]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 h_pos).trans (dvd_mul_right _ _))
  have odd : q % 2 = 1 := by omega
  have neighbor : ReachesOne (3 * q + 1) := by
    rw [three, shift]
    exact reaches_one_of_shortcut_meeting (j := 0) (shortcut_iterate_cancel_binary_factor _ _) good
  refine ⟨q, by omega, odd, three, three.symm ▸ less, reaches_one_third_of_odd_multiple (by omega) even neighbor, ?_⟩
  rw [three]
  exact fun h => bad (reaches_one_of_shortcut_meeting (minus_one_lift_odd_exit_meeting u_pos checked) h)

/-- The two residue certificates apply to consecutive cores on the same orbit. -/
theorem failed_minus_one_lift_has_two_clock_descents {h u : Nat}
    (h_pos : 0 < h) (u_pos : 0 < u) (bits : ((3 : Nat) ^ h * u) % 16384 = 9945)
    (divisor : 3 ∣ (2 : Nat) ^ (h + 4) * u - 1)
    (good : ReachesOne u) (bad : ¬ReachesOne ((2 : Nat) ^ (h + 4) * u - 1)) :
    ∃ p q, 0 < q ∧ q < p ∧ 3 * p < (2 : Nat) ^ (h + 4) * u - 1 ∧
      3 * p = (2 : Nat) ^ (h + 2) * u - 1 ∧ 3 * q = (2 : Nat) ^ h * u - 1 ∧
      ReachesOne p ∧ ¬ReachesOne (3 * p) ∧ ReachesOne q ∧ ¬ReachesOne (3 * q) := by
  obtain ⟨small_check, large_check⟩ := minus_one_lift_odd_exit_two_drops bits
  have phase : (3 : Nat) ^ (h + 2) * u = 9 * (3 ^ h * u) := by
    rw [pow_add]
    change 3 ^ h * 9 * u = _
    ac_rfl
  rw [← phase] at large_check
  obtain ⟨p, _, _, mid, upper, p_good, p_bad⟩ :=
    failed_minus_one_lift_even_clock_descent (j := 1) (by omega : 0 < h + 2) (by decide) u_pos large_check divisor good bad
  have mid_bad : ¬ReachesOne ((2 : Nat) ^ (h + 2) * u - 1) := by rwa [← mid]
  obtain ⟨q, q_pos, _, bottom, lower, q_good, q_bad⟩ :=
    failed_minus_one_lift_even_clock_descent (j := 1) h_pos (by decide) u_pos small_check ⟨p, mid.symm⟩ good mid_bad
  change 3 * q < (2 : Nat) ^ (h + 2) * u - 1 at lower
  rw [← mid] at lower
  exact ⟨p, q, q_pos, Nat.lt_of_mul_lt_mul_left lower, upper, mid, bottom, p_good, p_bad, q_good, q_bad⟩

theorem least_failed_power_plus_one_has_shifted_comparison {m k w : Nat}
    (m_pos : 0 < m) (w_pos : 0 < w) (factor : (3 : Nat) ^ m + 5 = 2 ^ (k + 3) * w)
    (fails : ¬ReachesOne ((3 : Nat) ^ m + 1))
    (earlier : ∀ r < m, ReachesOne ((3 : Nat) ^ r + 1)) :
    ReachesOne w ∧ ¬ReachesOne ((3 : Nat) ^ (k + 1) * w - 1) := by
  obtain ⟨native, previous⟩ := power_three_plus_one_valuation_paths m_pos w_pos factor
  exact ⟨reaches_one_of_shortcut_meeting (i := 0) previous.symm (earlier (m - 1) (by omega)),
    fun good => fails (reaches_one_of_shortcut_meeting (j := 0) native good)⟩

theorem earlier_power_plus_one_supplies_cofactor_comparisons {m r w : Nat} (m_large : 3 ≤ m)
    (earlier : ∀ j < m, ReachesOne ((3 : Nat) ^ j + 1)) :
    (((3 : Nat) ^ m + 5 = 2 ^ (2 * r + 7) * w) →
      ReachesOne (3 ^ (r + 1) * w + 1) ∧ ReachesOne (3 ^ r * w + 1)) ∧
    (((3 : Nat) ^ m + 5 = 2 ^ (2 * r + 8) * w) →
      ReachesOne (3 ^ (r + 2) * w + 2) ∧ ReachesOne (3 ^ (r + 1) * w + 2)) := by
  have second := earlier (m - 2) (by omega)
  have third := earlier (m - 3) (by omega)
  constructor
  · intro factor
    obtain ⟨left, right⟩ := power_three_plus_one_earlier_odd_clock m_large factor
    exact ⟨reaches_one_of_shortcut_meeting (i := 0) left.symm second,
      reaches_one_of_shortcut_meeting (i := 0) right.symm third⟩
  · intro factor
    obtain ⟨left, right⟩ := power_three_plus_one_earlier_even_clock m_large factor
    exact ⟨reaches_one_of_shortcut_meeting (i := 0) left.symm second,
      reaches_one_of_shortcut_meeting (i := 0) right.symm third⟩

def PowerOneCenteredEscape (m : Nat) : Prop :=
  ∀ (row : PowerOneCenteredRow) (r w : Nat), row.Checked → row.exponentGap ≤ m → 0 < w →
    (3 : Nat) ^ m + row.center = 2 ^ (r + row.clock) * w →
    (3 ^ (r + row.extraOdds + 1) * w) % 4 ≠ 3

theorem least_failed_power_plus_one_avoids_centered_comparisons {m : Nat}
    (fails : ¬ReachesOne ((3 : Nat) ^ m + 1)) (earlier : ∀ j < m, ReachesOne ((3 : Nat) ^ j + 1)) :
    PowerOneCenteredEscape m := by
  intro row r w checked within positive factor crest
  have before : m - row.exponentGap < m := by have := checked.1; omega
  exact fails (reaches_one_of_shortcut_meeting
    (power_three_plus_one_centered_join checked within positive factor crest) (earlier _ before))

private theorem failed_shifted_power_one_has_no_join {a c b d w : Nat}
    (bad : ¬ReachesOne ((3 : Nat) ^ a * w - c))
    (good : ReachesOne ((3 : Nat) ^ b * w - d)) :
    ∀ t, powerOneShiftedJoinCheck a c b d t w = false := by
  intro t
  cases checked : powerOneShiftedJoinCheck a c b d t w with
  | false => rfl
  | true => exact (bad (reaches_one_of_shortcut_meeting (power_one_shifted_join_sound checked) good)).elim

def PowerOneEvenFailure (m : Nat) : Prop :=
  (m % 4 = 0 ∧ ∃ k e w, e < 3 ∧ 4 ≤ 3 * k + 3 + e ∧ w % 2 = 1 ∧
    (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * k + 3 + e) * w ∧
    ¬ReachesOne (3 ^ (2 * k + 2 + e) * w - powerOneFifteenOffset e) ∧
    ReachesOne (3 ^ (3 * k + 1 + e) * w - 1) ∧ ReachesOne w ∧
    (∀ t, powerOneShiftedJoinCheck (2 * k + 2 + e) (powerOneFifteenOffset e) (3 * k + 1 + e) 1 t w = false ∧
      powerOneShiftedJoinCheck (2 * k + 2 + e) (powerOneFifteenOffset e) 0 0 t w = false) ∧
    (∀ t, 0 < k → PowerOneZeroReference e (k - 1) t → ¬ (2 : Nat) ^ t ∣ (3 : Nat) ^ (3 * k + 1 + e) * w - 1) ∧
    (∀ r u, 0 < u → (3 : Nat) ^ (2 * k + 2 + e) * w = 2 ^ (r + 4) * u + powerOneSecondCenter e →
      ¬ReachesOne (3 ^ (r + powerOneSecondOddCount e) * u - 1) ∧
      (let a := 2 * k + 2 + e
       a * (2 * a + 1) ≤ r + 4 → ∃ t ≤ a * (2 * a + 1), ∃ b, 0 < b ∧ b ≤ (3 : Nat) ^ a ∧
         ReachesOne (2 ^ (r + 4 - t) * u + b)))) ∨
  (m % 4 = 2 ∧ ∃ r w, w % 2 = 1 ∧ (3 : Nat) ^ m + 7 = 2 ^ (r + 4) * w ∧
    ¬ReachesOne (3 ^ (r + 1) * w - 1) ∧ ReachesOne w ∧
    ∀ t, powerOneShiftedJoinCheck (r + 1) 1 0 0 t w = false)

/-- Each even least failing exponent must avoid affine meetings with
its earlier comparison arms at every further shortcut clock. -/
theorem least_failed_power_plus_one_even_comparisons {m : Nat} (even : m % 2 = 0)
    (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) (earlier : ∀ j < m, ReachesOne ((3 : Nat) ^ j + 1)) :
    PowerOneEvenFailure m := by
  have m_pos : 0 < m := by
    by_contra! zero
    have zero : m = 0 := by omega
    subst m
    exact bad (small_reaches_one (by decide) (by decide))
  have first := earlier (m - 1) (by omega)
  have second := earlier (m - 2) (by omega)
  rcases power_three_plus_one_even_factor m_pos even with ⟨modulus, r, w, odd, factor⟩ | ⟨modulus, r, w, odd, factor⟩
  · let k := (r + 1) / 3
    let e := (r + 1) % 3
    have phase : e < 3 := Nat.mod_lt _ (by decide)
    have clock : 3 * k + 3 + e = r + 4 := by dsimp [k, e]; omega
    have factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * k + 3 + e) * w := by rwa [clock]
    obtain ⟨native, comparison, core⟩ := power_three_plus_one_fifteen_paths (by omega : 2 ≤ m) phase (by omega) factor
    have bad_exit : ¬ReachesOne (3 ^ (2 * k + 2 + e) * w - powerOneFifteenOffset e) :=
      fun good => bad (reaches_one_of_shortcut_meeting (j := 0) native good)
    have good_exit : ReachesOne (3 ^ (3 * k + 1 + e) * w - 1) :=
      reaches_one_of_shortcut_meeting (i := 0) comparison.symm first
    have good_core : ReachesOne w := reaches_one_of_shortcut_meeting (i := 0) core.symm second
    have core_checks := failed_shifted_power_one_has_no_join (b := 0) (d := 0) bad_exit (by simpa using good_core)
    have zero_checks : ∀ t, 0 < k → PowerOneZeroReference e (k - 1) t →
        ¬ (2 : Nat) ^ t ∣ (3 : Nat) ^ (3 * k + 1 + e) * w - 1 := by
      intro t k_pos checked divides
      have meet := power_three_plus_one_fifteen_meets_at_zero (by omega : 2 ≤ m) k_pos phase (by omega)
        factor checked divides
      exact bad (reaches_one_of_shortcut_meeting meet first)
    refine Or.inl ⟨modulus, k, e, w, phase, by omega, odd, factor, bad_exit, good_exit, good_core,
      (fun t => ⟨failed_shifted_power_one_has_no_join bad_exit good_exit t, core_checks t⟩), zero_checks, ?_⟩
    intro next u u_pos next_factor
    refine ⟨fun good => bad_exit (reaches_one_of_shortcut_meeting (j := 0)
      (shifted_fifteen_candidate_at_second_clock phase u_pos next_factor) good), ?_⟩
    let a := 2 * k + 2 + e
    change a * (2 * a + 1) ≤ next + 4 → ∃ t ≤ a * (2 * a + 1), ∃ b, 0 < b ∧ b ≤ (3 : Nat) ^ a ∧
      ReachesOne (2 ^ (next + 4 - t) * u + b)
    intro enough
    obtain ⟨t, within, b, b_pos, b_small, walk⟩ := shifted_fifteen_cofactor_integer_lift (by dsimp [a]; omega)
      enough next_factor
    exact ⟨t, within, b, b_pos, b_small, reaches_one_of_shortcut_meeting (i := 0) walk.symm good_core⟩
  · obtain ⟨native, core⟩ := power_three_plus_one_seven_paths m_pos (by omega) factor
    have bad_exit : ¬ReachesOne (3 ^ (r + 1) * w - 1) :=
      fun good => bad (reaches_one_of_shortcut_meeting (j := 0) native good)
    have good_core : ReachesOne w := reaches_one_of_shortcut_meeting (i := 0) core.symm first
    exact Or.inr ⟨modulus, r, w, odd, factor, bad_exit, good_core,
      failed_shifted_power_one_has_no_join (b := 0) (d := 0) bad_exit (by simpa using good_core)⟩

/-- Centering on a long binary factor of the earlier arm gives a
convergent core and a failing signed lift of that very core. -/
theorem failed_power_plus_one_at_earlier_binary_factor {m k e w L u : Nat}
    (m_large : 2 ≤ m) (k_pos : 0 < k) (phase : e < 3) (w_pos : 0 < w)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * k + 3 + e) * w)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1))
    (binary : (3 : Nat) ^ (3 * k + 1 + e) * w = 2 ^ L * u + 1)
    (enough : (k - 1) * (2 * (k - 1) + 5) ≤ L) :
    ReachesOne u ∧ ∃ t ≤ (k - 1) * (2 * (k - 1) + 5), ∃ b : Int,
      -((powerOneFifteenOffset e : Int) * 3 ^ (k - 1)) ≤ b ∧ b ≤ (powerOneFifteenOffset e : Int) * 3 ^ (k - 1) ∧
      ¬ReachesOne (((2 : Int) ^ (L - t) * (u : Int) + b).toNat) := by
  let z := (3 : Nat) ^ (2 * k + 2 + e) * w
  obtain ⟨room, scale⟩ := power_one_fifteen_comparison_arithmetic k_pos phase w_pos
  have offset : 0 < powerOneFifteenOffset e ∧ powerOneFifteenOffset e ≤ 10 := by
    have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have recentered : (3 : Nat) ^ (k - 1) * z = 2 ^ L * u + 1 := scale.trans binary
  obtain ⟨native, earlier, _⟩ := power_three_plus_one_fifteen_paths m_large phase w_pos factor
  have bad_exit : ¬ReachesOne (z - powerOneFifteenOffset e) :=
    fun good => bad (reaches_one_of_shortcut_meeting (j := 0) native good)
  have good_exit : ReachesOne (3 ^ (k - 1) * z - 1) := by
    rw [scale]
    exact reaches_one_of_shortcut_meeting (i := 0) earlier.symm previous
  obtain ⟨core, t, clock, b, lower, upper, walk⟩ := power_one_earlier_binary_factor_signed_lift
    offset.1 offset.2 room recentered enough
  refine ⟨reaches_one_of_shortcut_meeting (i := 0) core.symm good_exit, t, clock, b, lower, upper, ?_⟩
  rw [← walk, Int.toNat_natCast]
  exact fun good => bad_exit (reaches_one_of_shortcut_meeting (i := t) (j := 0) rfl good)

/-- Each checked return to minus one yields a smaller failing triple with a convergent cofactor. -/
theorem failed_power_plus_one_signed_clock_smaller_tripling {m s e t d r w L u : Nat}
    (row : PowerOneTriplingRow s e t d r) (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : t ≤ L)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) :
    ReachesOne u ∧ ∃ q, 0 < q ∧ q % 2 = 1 ∧ q % 81 = r % 81 ∧
      3 * q = (2 : Nat) ^ (L - (t - d)) * u - 1 ∧
      5 * (3 * q + 1) < (3 : Nat) ^ m + 1 ∧ ReachesOne q ∧ ¬ReachesOne (3 * q) := by
  let n := (2 : Nat) ^ (L - (t - d)) * u - 1
  obtain ⟨n_pos, smaller, shift, residue, walk, core⟩ :=
    power_one_tripling_row_candidate row m_large w_pos clock factor binary
  change n % 243 = (3 * r) % 243 at residue
  change 0 < n at n_pos
  change n + 1 = (2 : Nat) ^ (L - (t - d)) * u at shift
  have divisor : 3 ∣ n := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [← Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243), residue,
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243), Nat.mul_mod_right]
  let q := n / 3
  have three : 3 * q = n := Nat.mul_div_cancel' divisor
  have q_pos : 0 < q := by omega
  have q_residue : q % 81 = r % 81 := by omega
  have extra_pos := row.2.1
  have extra := row.2.2.1
  have even : (n + 1) % 2 = 0 := by
    rw [shift]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (by omega : 1 ≤ L - (t - d))).trans (dvd_mul_right _ _))
  have q_odd : q % 2 ≠ 0 := by omega
  have good_u : ReachesOne u := reaches_one_of_shortcut_meeting (i := 0) core.symm previous
  have neighbor : ReachesOne (n + 1) := by
    rw [shift]
    exact reaches_one_of_shortcut_meeting (j := 0) (shortcut_iterate_cancel_binary_factor _ _) good_u
  have good_q : ReachesOne q := reaches_one_third_of_odd_multiple q_odd (three.symm ▸ even) (three.symm ▸ neighbor)
  have bad_n : ¬ReachesOne n := fun reaches => bad (reaches_one_of_shortcut_meeting walk reaches)
  refine ⟨good_u, q, q_pos, by omega, q_residue, three, ?_, good_q, ?_⟩
  · rw [three]
    exact smaller
  · rwa [three]

/-- The valuation-50 instance of the signed-clock tripling comparison. -/
theorem failed_power_plus_one_fifty_clock_smaller_tripling {m w L u : Nat}
    (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : 30 ≤ L)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ 50 * w)
    (binary : (3 : Nat) ^ 48 * w = 2 ^ L * u + 1)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) :
    ∃ q, 0 < q ∧ q % 81 = 27 ∧ 3 * q < (3 : Nat) ^ m + 1 ∧ ReachesOne q ∧ ¬ReachesOne (3 * q) := by
  obtain ⟨_, q, positive, _, residue, _, smaller, good, fails⟩ :=
    failed_power_plus_one_signed_clock_smaller_tripling power_one_tripling_row_fifty m_large w_pos clock factor binary previous bad
  exact ⟨q, positive, residue, by omega, good, fails⟩

private theorem cofactor_residue_after_two_drops {p q r : Nat}
    (relation : 3 * p + 1 = 16 * (3 * q + 1)) (p_residue : p % 81 = r % 81) :
    q % 81 = (76 * r + 25) % 81 := by omega

/-- On the two-drop subfamily, the final failing triple has the same
convergent core and the original size bound improves by a factor of sixteen. -/
theorem failed_power_plus_one_signed_clock_eightyfold_descent {m s e t d r w L h u : Nat}
    (row : PowerOneTriplingRow s e t d r) (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : t ≤ L)
    (h_pos : 0 < h) (remaining : L - (t - d) = h + 4) (u_pos : 0 < u)
    (bits : ((3 : Nat) ^ h * u) % 16384 = 9945)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) :
    ReachesOne u ∧ ∃ q, 0 < q ∧ q % 81 = (76 * r + 25) % 81 ∧ 3 * q = (2 : Nat) ^ h * u - 1 ∧
      80 * (3 * q + 1) < (3 : Nat) ^ m + 1 ∧ ReachesOne q ∧ ¬ReachesOne (3 * q) := by
  obtain ⟨good_u, p, _, _, p_residue, initial, bound, _, p_bad⟩ :=
    failed_power_plus_one_signed_clock_smaller_tripling row m_large w_pos clock factor binary previous bad
  rw [remaining] at initial
  have fails : ¬ReachesOne ((2 : Nat) ^ (h + 4) * u - 1) := by rwa [← initial]
  obtain ⟨_, q, q_pos, _, _, _, last, _, _, q_good, q_bad⟩ :=
    failed_minus_one_lift_has_two_clock_descents h_pos u_pos bits ⟨p, initial.symm⟩ good_u fails
  have relation : 3 * p + 1 = 16 * (3 * q + 1) := by
    rw [initial, last, Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) u_pos),
      Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) u_pos), pow_add]
    change 2 ^ h * 16 * u = 16 * (2 ^ h * u)
    ac_rfl
  have residue := cofactor_residue_after_two_drops relation p_residue
  rw [relation, ← Nat.mul_assoc] at bound
  exact ⟨good_u, q, q_pos, residue, last, bound, q_good, q_bad⟩

private theorem minus_one_short_lift_label_eq_triple {u : Nat} (bits : u % 16 = 1) :
    convergenceLabel (4 * u - 1) = convergenceLabel (3 * u) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 16 * k + 1 := ⟨u / 16, by omega⟩
  rw [show 4 * (16 * k + 1) - 1 = 64 * k + 3 by omega,
    show 3 * (16 * k + 1) = 48 * k + 3 by omega]
  have long := checkedPath_sound convergenceLabel convergenceLabel_half convergenceLabel_odd
    (start := (64, 3)) (finish := (27, 2)) (word := [.odd, .odd, .half, .half, .half, .odd]) (by decide) k
  have short := checkedPath_sound convergenceLabel convergenceLabel_half convergenceLabel_odd
    (start := (48, 3)) (finish := (27, 2)) (word := [.odd, .odd, .half, .half]) (by decide) k
  exact long.trans short.symm

private theorem full_short_core_residue {u : Nat} (bits : (9 * u) % 16384 = 9945) : u % 16384 = 1105 := by
  have congruent : 9 * u ≡ 9 * 1105 [MOD 16384] := bits
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 9) congruent

private theorem short_core_residue {u : Nat} (bits : (9 * u) % 16384 = 9945) : u % 2048 = 1105 := by
  rw [← Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 16384), full_short_core_residue bits]

private theorem short_core_ternary_residue {u q : Nat} (u_pos : 0 < u) (last : 3 * q = 4 * u - 1) :
    u % 3 = 1 ∧ 3 * q + 1 = 4 * u := by omega

/-- When two binary factors remain, the failing triple can be moved
onto the triple of the very core already known to converge. -/
theorem failed_power_plus_one_signed_clock_core_tripling {m s e t d r w L u : Nat}
    (row : PowerOneTriplingRow s e t d r) (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : t ≤ L)
    (remaining : L - (t - d) = 6) (u_pos : 0 < u) (bits : (9 * u) % 16384 = 9945)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) :
    u % 3 = 1 ∧ 320 * u < (3 : Nat) ^ m + 1 ∧ ReachesOne u ∧ ¬ReachesOne (3 * u) := by
  obtain ⟨good, q, _, _, last, bound, _, fails⟩ :=
    failed_power_plus_one_signed_clock_eightyfold_descent row m_large w_pos clock (h := 2)
      (by decide) remaining u_pos bits factor binary previous bad
  change 3 * q = 4 * u - 1 at last
  obtain ⟨ternary, room⟩ := short_core_ternary_residue u_pos last
  rw [room, ← Nat.mul_assoc] at bound
  have mod16 : u % 16 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2048), short_core_residue bits]
  have same := minus_one_short_lift_label_eq_triple mod16
  rw [← last] at same
  refine ⟨ternary, bound, good, ?_⟩
  exact (convergenceLabel_false _).mp (same.symm.trans ((convergenceLabel_false _).mpr fails))

private theorem short_core_compression_arithmetic (k : Nat) :
    let q := 432 * k + 233
    0 < q ∧ q % 2 = 1 ∧ q % 3 = 2 ∧ 128 * q + 11 = 27 * (2048 * k + 1105) ∧
      500 * (3 * q) ≤ 320 * (2048 * k + 1105) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by ring, ?_⟩
  calc
    _ = 648000 * k + 349500 := by ring
    _ ≤ 655360 * k + 353600 := Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
    _ = _ := by ring

/-- A paired ordinary comparison makes a further descent in the short-clock case. -/
theorem failed_power_plus_one_signed_clock_five_hundredfold_descent {m s e t d r w L u : Nat}
    (row : PowerOneTriplingRow s e t d r) (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : t ≤ L)
    (remaining : L - (t - d) = 6) (u_pos : 0 < u) (bits : (9 * u) % 16384 = 9945)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) :
    ∃ q, 0 < q ∧ q % 2 = 1 ∧ q % 3 = 2 ∧ 128 * q + 11 = 27 * u ∧
      500 * (3 * q) < (3 : Nat) ^ m + 1 ∧ ReachesOne q ∧ ¬ReachesOne (3 * q) := by
  obtain ⟨_, bound, good, bad_triple⟩ :=
    failed_power_plus_one_signed_clock_core_tripling row m_large w_pos clock remaining u_pos bits factor binary previous bad
  let k := u / 2048
  let q := 432 * k + 233
  have form : u = 2048 * k + 1105 := by
    rw [Nat.add_comm, ← short_core_residue bits]
    exact (Nat.mod_add_div u 2048).symm
  obtain ⟨left, right⟩ := minus_one_short_core_compresses convergenceLabel convergenceLabel_half convergenceLabel_odd k
  rw [← form] at left right
  have q_good : ReachesOne q := (convergenceLabel_true _).mp (left.symm.trans ((convergenceLabel_true _).mpr good))
  have q_bad : ¬ReachesOne (3 * q) :=
    (convergenceLabel_false _).mp (right.symm.trans ((convergenceLabel_false _).mpr bad_triple))
  obtain ⟨positive, odd, ternary, position, size⟩ := short_core_compression_arithmetic k
  rw [← form] at position size
  exact ⟨q, positive, odd, ternary, position, size.trans_lt bound, q_good, q_bad⟩

private theorem short_core_scaled_progression {u q : Nat} (bits : u % 16384 = 1105)
    (position : 128 * q + 11 = 27 * u) : q = 3456 * (u / 16384) + 233 := by
  have form : 1105 + 16384 * (u / 16384) = u := by
    rw [← bits]
    exact Nat.mod_add_div u 16384
  omega

private theorem short_core_descendant_bound {k p : Nat}
    (branch : p = 1944 * k + 131 ∨ p = 1536 * k + 103 ∨ p = 432 * k + 29) :
    0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ 888 * (3 * p) ≤ 500 * (3 * (3456 * k + 233)) := by
  have scale : 16 * p ≤ 9 * (3456 * k + 233) := by
    rcases branch with rfl | rfl | rfl <;> omega
  have bound : 16 * (888 * (3 * p)) ≤ 16 * (500 * (3 * (3456 * k + 233))) := calc
    _ = 2664 * (16 * p) := by ring
    _ ≤ 2664 * (9 * (3456 * k + 233)) := Nat.mul_le_mul_left _ scale
    _ = 23976 * (3456 * k + 233) := by ring
    _ ≤ 24000 * (3456 * k + 233) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  refine ⟨?_, ?_, ?_, Nat.le_of_mul_le_mul_left bound (by decide)⟩ <;>
    rcases branch with rfl | rfl | rfl <;> omega

/-- The full short-clock residue forces a still smaller failed tripling
in one of three explicit progressions. -/
theorem failed_power_plus_one_signed_clock_short_core_continuation {m s e t d r w L u : Nat}
    (row : PowerOneTriplingRow s e t d r) (m_large : 2 ≤ m) (w_pos : 0 < w) (clock : t ≤ L)
    (remaining : L - (t - d) = 6) (u_pos : 0 < u) (bits : (9 * u) % 16384 = 9945)
    (factor : (3 : Nat) ^ (m - 1) + 5 = 2 ^ (3 * s + 6 + e) * w)
    (binary : (3 : Nat) ^ (3 * s + 4 + e) * w = 2 ^ L * u + 1)
    (previous : ReachesOne ((3 : Nat) ^ (m - 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 1)) :
    let k := u / 16384
    k % 16 ≠ 13 ∧ k % 32 ≠ 9 ∧ ReachesOne (1536 * k + 103) ∧ ¬ReachesOne (3 * (1944 * k + 131)) ∧
    ∃ p, 0 < p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧
      (p = 1944 * k + 131 ∨ p = 1536 * k + 103 ∨ p = 432 * k + 29) ∧
      888 * (3 * p) < (3 : Nat) ^ m + 1 ∧ ReachesOne p ∧ ¬ReachesOne (3 * p) := by
  let k := u / 16384
  obtain ⟨q, _, _, _, position, bound, good, q_bad⟩ :=
    failed_power_plus_one_signed_clock_five_hundredfold_descent row m_large w_pos clock remaining u_pos bits
      factor binary previous bad
  have form := short_core_scaled_progression (full_short_core_residue bits) position
  rw [form] at good q_bad bound
  have fails : FailedTripling convergenceLabel (3456 * k + 233) :=
    ⟨(convergenceLabel_true _).mpr good, (convergenceLabel_false _).mpr q_bad⟩
  obtain ⟨exclude_thirteen, exclude_nine⟩ :=
    short_core_tripling_failure_residues convergenceLabel convergenceLabel_half convergenceLabel_odd fails
  obtain ⟨first, _, _, finish⟩ := short_core_tripling_chain convergenceLabel convergenceLabel_half convergenceLabel_odd k
  obtain ⟨p, branch, failure⟩ : ∃ p, (p = 1944 * k + 131 ∨ p = 1536 * k + 103 ∨ p = 432 * k + 29) ∧
      FailedTripling convergenceLabel p := by
    rcases short_core_tripling_failure_descends convergenceLabel convergenceLabel_half convergenceLabel_odd k fails
      with first | middle | last
    · exact ⟨_, Or.inl rfl, first⟩
    · exact ⟨_, Or.inr (Or.inl rfl), middle⟩
    · exact ⟨_, Or.inr (Or.inr rfl), last⟩
  obtain ⟨positive, odd, unit, smaller⟩ := short_core_descendant_bound branch
  refine ⟨exclude_thirteen, exclude_nine, (convergenceLabel_true _).mp (first.symm.trans fails.1),
    (convergenceLabel_false _).mp (finish.trans fails.2), ?_⟩
  exact ⟨p, positive, odd, unit, branch, smaller.trans_lt bound,
    (convergenceLabel_true _).mp failure.1, (convergenceLabel_false _).mp failure.2⟩

/-- The two signed offsets give a failing and a convergent integer two apart. -/
theorem failed_short_core_tripling_has_two_apart (k : Nat)
    (good : ReachesOne (3456 * k + 233)) (bad : ¬ReachesOne (3 * (3456 * k + 233))) :
    let a := 2187 * k + 148
    ¬ReachesOne (3 * a - 1) ∧ ReachesOne (3 * a + 1) := by
  let a := 2187 * k + 148
  have value : 81 * (3456 * k + 233) + 71 = 128 * a := by dsimp only [a]; ring
  obtain ⟨left, right⟩ := short_core_shadow_exit (by dsimp only [a]; omega : 0 < a) value
  have good_lift : ReachesOne (4 * a + 1) := reaches_one_of_shortcut_meeting (i := 0) left.symm good
  refine ⟨fun hit => bad (reaches_one_of_shortcut_meeting (j := 0) right hit), ?_⟩
  exact reaches_one_of_shortcut_meeting (i := 0) (shortcut_odd_half_at_plus_one a).symm good_lift

private theorem rounded_least_rank_orbit_avoids_preimages {d p : Nat} (fails : ¬ReachesOne p)
    (smaller : ∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → ReachesOne n) :
    ∀ t, RoundedRankPreimageEscape d ((shortcut^[t]) p) := by
  intro t b B l r lift residue earlier positive upper lower integral
  rw [lift] at positive integral
  obtain ⟨q, q_pos, rounded, walk⟩ := rounded_lift_has_preimage residue positive integral upper lower
  exact fails (reaches_one_of_shortcut_meeting (lift.trans walk.symm) (smaller _ _ q earlier q_pos rounded))

/-- A prefix of eleven binary factors gives three consecutive convergent
comparisons and an oriented failure across a single odd shortcut. -/
theorem failed_power_plus_two_half_comparisons {m : Nat} (deep : (2 : Nat) ^ 11 ∣ 3 ^ m + 7)
    (good : ReachesOne ((3 : Nat) ^ m + 1)) (above : ReachesOne ((3 : Nat) ^ (m + 3) + 1))
    (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    let z := ((3 : Nat) ^ m + 7) / 2
    ReachesOne (z - 5) ∧ ReachesOne (z - 4) ∧ ReachesOne (z - 3) ∧ ¬ReachesOne (3 * z - 7) := by
  let n := (3 : Nat) ^ m + 7
  let z := n / 2
  have product : 2 * z = n := Nat.mul_div_cancel' ((Nat.pow_dvd_pow 2 (by decide : 1 ≤ 11)).trans deep)
  have z_size : 3 ≤ z := by
    have n_size : 7 ≤ n := Nat.le_add_left _ _
    have scaled : 2 * 3 ≤ 2 * z := by rw [product]; exact (by decide : 2 * 3 ≤ 7).trans n_size
    exact Nat.le_of_mul_le_mul_left scaled (by decide)
  have lower : (3 : Nat) ^ m + 1 = 2 * (z - 3) := by
    rw [Nat.mul_sub, product]
    exact (Nat.add_sub_cancel (3 ^ m + 1) 6).symm
  have upper : (3 : Nat) ^ m + 2 = 2 * z - 5 := by
    rw [product]
    exact (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
  have right : shortcut ((3 : Nat) ^ m + 2) = 3 * z - 7 := by
    rw [upper, shortcut, if_neg (by omega)]
    omega
  have third := (convergenceLabel_true _).mpr good
  rw [lower, convergenceLabel_half] at third
  refine ⟨reaches_one_of_shortcut_meeting (higher_power_three_meets_half_minus_five deep) above,
    reaches_one_of_shortcut_meeting (same_power_meets_half_minus_four ((Nat.pow_dvd_pow 2 (by decide : 4 ≤ 11)).trans deep)) good,
    (convergenceLabel_true _).mp third, ?_⟩
  have native := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd
    1 ((3 : Nat) ^ m + 2)).trans ((convergenceLabel_false _).mpr bad)
  change convergenceLabel (shortcut ((3 : Nat) ^ m + 2)) = false at native
  rw [right] at native
  exact (convergenceLabel_false _).mp native

def PowerOffsetHalfExitFailure (e a : Nat) : Prop :=
  if e = 0 then
    let b := (a - 5) / 2
    ReachesOne b ∧ ¬ReachesOne (3 * b + 4) ∧ b % 8 ≠ 4
  else if e = 1 then
    let b := (3 * a - 7) / 2
    ReachesOne b ∧ ¬ReachesOne (9 * b + 17) ∧ b % 64 ≠ 17
  else
    let b := (9 * a - 5) / 2
    ¬ReachesOne b ∧ ReachesOne (3 * b - 7) ∧ b % 64 ≠ 13

def PowerOffsetHighValuationFailure (m : Nat) : Prop :=
  ∃ k e w : Nat, 0 < k ∧ e < 3 ∧ w % 2 = 1 ∧
    (3 : Nat) ^ m + 7 = 2 * (2 ^ (3 * k + e) * w) ∧ PowerOffsetHalfExitFailure e (9 ^ k * w)

/-- The signed-cycle exit of the half-cofactor disagreement has one of
three explicit additive offsets, according to the dyadic valuation. -/
theorem failed_power_plus_two_half_exit_comparison {m : Nat} (deep : (2 : Nat) ^ 11 ∣ 3 ^ m + 7)
    (above : ReachesOne ((3 : Nat) ^ (m + 3) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    PowerOffsetHighValuationFailure m := by
  obtain ⟨q, hq⟩ := deep
  have q_pos : q ≠ 0 := by
    intro zero
    rw [zero, Nat.mul_zero] at hq
    exact (Nat.succ_ne_zero (3 ^ m + 6)) hq
  obtain ⟨v, w, odd, w_form⟩ := Nat.exists_eq_two_pow_mul_odd q_pos
  let k := (10 + v) / 3
  let e := (10 + v) % 3
  have k_pos : 0 < k := by dsimp [k]; omega
  have e_small : e < 3 := Nat.mod_lt _ (by decide)
  have clock : 3 * k + e = 10 + v := by dsimp [k, e]; omega
  have factor : (3 : Nat) ^ m + 7 = 2 * (2 ^ (3 * k + e) * w) := by
    rw [hq, w_form, ← Nat.mul_assoc, ← pow_add, clock,
      show 11 + v = 1 + (10 + v) by omega, pow_add, pow_one, Nat.mul_assoc]
  have half_form : ((3 : Nat) ^ m + 7) / 2 = 2 ^ (3 * k + e) * w := by
    rw [factor, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have double_form : (3 : Nat) ^ m + 2 = 2 * (2 ^ (3 * k + e) * w) - 5 := calc
    _ = (3 ^ m + 7) - 5 := (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
    _ = _ := congrArg (fun n : Nat => n - 5) factor
  have good := reaches_one_of_shortcut_meeting (higher_power_three_meets_half_minus_five ⟨q, hq⟩) above
  rw [half_form] at good
  rw [double_form] at bad
  have stable (n : Nat) : convergenceLabel (shortcut n) = convergenceLabel n :=
    shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd 1 n
  have exit := one_bit_shift_failure_at_cycle_exit convergenceLabel stable k_pos e_small (Nat.odd_iff.mp odd)
    ((convergenceLabel_true _).mpr good) ((convergenceLabel_false _).mpr bad)
  refine ⟨k, e, w, k_pos, e_small, Nat.odd_iff.mp odd, factor, ?_⟩
  simpa only [PowerOffsetHalfExitFailure, convergenceLabel_true, convergenceLabel_false] using exit

theorem failed_power_plus_two_at_complete_cycles_has_true_lower_neighbor {m k w : Nat}
    (factor : (3 : Nat) ^ m + 7 = 8 ^ (k + 1) * w) (odd : w % 2 = 1)
    (above : ReachesOne ((3 : Nat) ^ (m + 1) + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    let b := ((9 : Nat) ^ (k + 1) * w - 5) / 2
    ¬ReachesOne b ∧ ReachesOne (b - 1) := by
  obtain ⟨left, right⟩ := power_offsets_become_adjacent_after_complete_cycles factor odd
  exact ⟨fun reaches => bad (reaches_one_of_shortcut_meeting (j := 0) left reaches),
    reaches_one_of_shortcut_meeting (i := 0) right.symm above⟩

def PowerOffsetLowValuationFailure (v u : Nat) : Prop :=
  let row := lowPowerOffsetComparison v
  ¬ReachesOne (row.nativeMultiplier * u + row.nativeConstant) ∧
    ReachesOne (row.comparisonMultiplier * u + row.comparisonConstant) ∧
    u % 2 ^ row.mergeClock ≠ row.mergeResidue

theorem failed_power_plus_two_low_valuation_comparison {m v u : Nat} (lower : 4 ≤ v) (upper : v ≤ 10)
    (factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1))
    (good : ReachesOne ((3 : Nat) ^ (m + (lowPowerOffsetComparison v).higherExponent) + 1))
    (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) : PowerOffsetLowValuationFailure v u := by
  let row := lowPowerOffsetComparison v
  obtain ⟨left, right⟩ := power_offsets_after_low_valuation lower upper factor
  have low_bad : ¬ReachesOne (row.nativeMultiplier * u + row.nativeConstant) :=
    fun reaches => bad (reaches_one_of_shortcut_meeting (j := 0) left reaches)
  have low_good : ReachesOne (row.comparisonMultiplier * u + row.comparisonConstant) :=
    reaches_one_of_shortcut_meeting (i := 0) right.symm good
  exact ⟨low_bad, low_good, fun bits => low_bad
    (reaches_one_of_shortcut_meeting (low_power_offset_meets_on_residue lower upper bits) low_good)⟩

theorem failed_power_plus_two_direct_meeting_checks_fail {m v u : Nat} (lower : 4 ≤ v)
    (factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1))
    (good : ∀ r : Nat, ReachesOne ((3 : Nat) ^ r + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    ∀ t limit, powerOffsetDirectMeetingWithHigherPower v t limit u = false := by
  intro t limit
  cases checked : powerOffsetDirectMeetingWithHigherPower v t limit u with
  | false => rfl
  | true =>
    obtain ⟨r, _, meet⟩ := powerOffsetDirectMeetingWithHigherPower_sound lower factor checked
    exact (bad (reaches_one_of_shortcut_meeting meet (good (m + r)))).elim

def PowerOffsetValuationFailure (m : Nat) : Prop :=
  (∃ v u, 4 ≤ v ∧ v ≤ 10 ∧ (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1) ∧
    PowerOffsetLowValuationFailure v u ∧
    ∀ t limit, powerOffsetDirectMeetingWithHigherPower v t limit u = false) ∨
  ((2 : Nat) ^ 11 ∣ 3 ^ m + 7) ∧ PowerOffsetHighValuationFailure m

/-- Under convergence of the offset-one powers, every failing offset-two
power yields one of the checked low-valuation or half-exit comparisons. -/
theorem failed_power_plus_two_has_valuation_comparison {m : Nat}
    (good : ∀ r : Nat, ReachesOne ((3 : Nat) ^ r + 1)) (bad : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
    PowerOffsetValuationFailure m := by
  by_cases deep : (2 : Nat) ^ 11 ∣ 3 ^ m + 7
  · exact Or.inr ⟨deep, failed_power_plus_two_half_exit_comparison deep (good (m + 3)) bad⟩
  · have residue := false_power_three_plus_two_requires_exponent_two convergenceLabel convergenceLabel_half
      convergenceLabel_odd ((convergenceLabel_true _).mpr (good m)) ((convergenceLabel_false _).mpr bad)
    obtain ⟨q, q_form⟩ := power_plus_seven_divisible_by_sixteen residue
    have q_pos : q ≠ 0 := by
      intro zero
      rw [zero, Nat.mul_zero] at q_form
      exact (Nat.succ_ne_zero (3 ^ m + 6)) q_form
    obtain ⟨e, w, ⟨u, odd⟩, cofactor⟩ := Nat.exists_eq_two_pow_mul_odd q_pos
    let v := 4 + e
    have factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1) := by
      rw [q_form, cofactor, odd]
      dsimp only [v]
      rw [pow_add, Nat.mul_assoc]
      rfl
    have lower : 4 ≤ v := Nat.le_add_right _ _
    have upper : v ≤ 10 := by
      by_contra! not_low
      exact deep ((Nat.pow_dvd_pow 2 (by omega : 11 ≤ v)).trans ⟨_, factor⟩)
    exact Or.inl ⟨v, u, lower, upper, factor,
      failed_power_plus_two_low_valuation_comparison lower upper factor (good _) bad,
      failed_power_plus_two_direct_meeting_checks_fail lower factor good bad⟩

/-- The least-denominator reduction leads to offset one, the checked
valuation conditions for offset two, or a minimum denominator above thirteen. -/
theorem counterexample_has_power_valuation_or_large_denominator
    (failure : ∃ n, 0 < n ∧ ¬ReachesOne n) :
    (∃ m, m % 32 ≠ 29 ∧ m % 64 ≠ 21 ∧ m % 512 ≠ 444 ∧ ¬ReachesOne ((3 : Nat) ^ m + 1) ∧
      (∀ j < m, ReachesOne ((3 : Nat) ^ j + 1)) ∧ PowerOneCenteredEscape m ∧
      (m % 2 = 0 → PowerOneEvenFailure m)) ∨
    (∃ m, m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2) ∧ PowerOffsetValuationFailure m) ∨
    (∃ a d p, 14 ≤ d ∧ p = dyadicTernaryFloor a d + 1 ∧ p % 4 = 3 ∧ ¬ReachesOne p ∧
      (∀ b e n, e < d → 0 < n → DyadicTernaryRounded b e n → ReachesOne n) ∧
      RoundedLateClockRestrictions a d p ∧
      (¬∃ t ≤ a, oddSteps t p = d ∧ RoundedExhaustionReduction d t) ∧
      (∀ t, RoundedRankPreimageEscape d ((shortcut^[t]) p))) := by
  obtain ⟨a, d, p, _, rank, shape, odd, bad, _, _, _, _, smaller, _, _, _, _, low, at_one, _, _, _, _, late⟩ :=
    counterexample_has_rounded_ternary_ceiling failure
  have offset_two (before : 1 < d) {m : Nat} (residue : m % 4 = 2) (failed : ¬ReachesOne ((3 : Nat) ^ m + 2)) :
      ∃ m, m % 4 = 2 ∧ ¬ReachesOne ((3 : Nat) ^ m + 2) ∧ PowerOffsetValuationFailure m := by
    refine ⟨m, residue, failed, failed_power_plus_two_has_valuation_comparison ?_ failed⟩
    intro r
    obtain ⟨start, positive, rounded, endpoint⟩ := rounded_denominator_one_represents_power r
    exact reaches_one_of_shortcut_meeting (i := 0) endpoint.symm (smaller _ 1 start before positive rounded)
  rcases rank with one | larger
  · obtain ⟨m, _, failed, residue, earlier⟩ := at_one one
    have excluded : m % 64 ≠ 21 := by
      intro eq
      exact failed (reaches_one_of_shortcut_meeting (power_three_plus_one_joins_previous_at_twenty_one eq)
        (earlier (m - 1) (by omega)))
    have excluded_even : m % 512 ≠ 444 := by
      intro eq
      exact failed (reaches_one_of_shortcut_meeting (power_three_plus_one_joins_previous_at_four_forty_four eq)
        (earlier (m - 1) (by omega)))
    exact Or.inl ⟨m, residue, excluded, excluded_even, failed, earlier,
      least_failed_power_plus_one_avoids_centered_comparisons failed earlier,
      fun even => least_failed_power_plus_one_even_comparisons even failed earlier⟩
  · by_cases small : d ≤ 13
    · obtain ⟨_, m, _, residue, failed, _⟩ := low (by omega) small
      exact Or.inr (Or.inl (offset_two (by omega) residue failed))
    · by_cases reducible : ∃ t ≤ a, oddSteps t p = d ∧ RoundedExhaustionReduction d t
      · obtain ⟨t, clock, exhausted, balance⟩ := reducible
        obtain ⟨m, _, residue, failed⟩ := late.2.2.1 (by omega) t clock exhausted balance
        exact Or.inr (Or.inl (offset_two (by omega) residue failed))
      · exact Or.inr (Or.inr ⟨a, d, p, by omega, shape, odd, bad, smaller, late, reducible,
          rounded_least_rank_orbit_avoids_preimages bad smaller⟩)

#print axioms counterexample_has_rounded_ternary_ceiling
#print axioms least_failed_power_plus_one_has_shifted_comparison
#print axioms earlier_power_plus_one_supplies_cofactor_comparisons
#print axioms least_failed_power_plus_one_avoids_centered_comparisons
#print axioms least_failed_power_plus_one_even_comparisons
#print axioms failed_power_plus_one_at_earlier_binary_factor
#print axioms failed_minus_one_lift_even_clock_descent
#print axioms failed_minus_one_lift_has_two_clock_descents
#print axioms failed_power_plus_one_signed_clock_smaller_tripling
#print axioms failed_power_plus_one_fifty_clock_smaller_tripling
#print axioms failed_power_plus_one_signed_clock_eightyfold_descent
#print axioms failed_power_plus_one_signed_clock_core_tripling
#print axioms failed_power_plus_one_signed_clock_five_hundredfold_descent
#print axioms failed_power_plus_one_signed_clock_short_core_continuation
#print axioms failed_short_core_tripling_has_two_apart
#print axioms binary_plus_one_reaches_one_iff_terminal
#print axioms failed_power_plus_two_has_failed_binary_plus_one
#print axioms failed_power_plus_two_has_shifted_ninth_failure
#print axioms failed_power_plus_two_deep_prefix_has_shifted_ninth_failure
#print axioms failed_power_plus_two_half_comparisons
#print axioms failed_power_plus_two_half_exit_comparison
#print axioms failed_power_plus_two_at_complete_cycles_has_true_lower_neighbor
#print axioms failed_power_plus_two_low_valuation_comparison
#print axioms failed_power_plus_two_direct_meeting_checks_fail
#print axioms failed_power_plus_two_has_valuation_comparison
#print axioms counterexample_has_power_valuation_or_large_denominator

def AdjacentRisingWitness (q b e : Nat) : Prop :=
  (q % 8 = 7 ∨ q % 16 = 11) ∧ q = dyadicTernaryFloor b e + 1 ∧
  0 < dyadicTernaryFloor b e ∧ ReachesOne (dyadicTernaryFloor b e) ∧
  ReachesOne (q / 2) ∧ (∀ j, 0 < j → 0 < q / 2 ^ j → ReachesOne (q / 2 ^ j)) ∧
  ¬ReachesOne q ∧ OneHalvingAfterInitialOddRun q ∧
  AvoidsEarlierPureOddPartnerExits q ∧ OddThenRiseRestrictions q ∧ AllEarlierRisePartnersReachOne q ∧
  RankedAlternatingExitRestrictions q ∧
  (∀ length, ElevenRiseRun q length → ¬EarlierRisePartnerJoiningExit length ((elevenRise^[length]) q))

/-- The least ternary denominator supplies a counterexample with
constraints on its initial residue and on the affine offset along its orbit. -/
theorem counterexample_has_ternary_floor_offset_barriers
    (failure : ∃ n, 0 < n ∧ ¬ReachesOne n) :
    ∃ a d,
      let p := dyadicTernaryFloor a d
      0 < d ∧ 0 < p ∧ p % 2 = 1 ∧ ¬ReachesOne p ∧
      (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1) ∧
      (∀ j, 0 < j → 0 < p / 2 ^ j → ReachesOne (p / 2 ^ j)) ∧
      (∀ j, 0 < (3 * p) / 2 ^ j → ReachesOne ((3 * p) / 2 ^ j)) ∧
      ¬(ternaryFloorForbidden p ∨ p % 256 = 43 ∨ p % 256 = 185) ∧
      (p % 64 = 15 → (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 2)) ∧
      (∀ t, 0 < t → t ≤ a → oddSteps t p ≤ d →
        (let m := (shortcut^[t]) p; m % 8 = 5 ∨ m % 16 = 3) →
        ¬TernaryFloorOffsetAtMostOne a d t) ∧
      (∀ length, 5 ≤ length → ElevenRiseRun p length →
        ¬ElevenRisePartnersJoinAtExit ((elevenRise^[length]) p)) ∧
      (∀ t length, 0 < t → t ≤ a → oddSteps t p ≤ d →
        TernaryFloorOffsetAtMostOne a d t → 4 ≤ length → ElevenRiseRun ((shortcut^[t]) p) length →
        ¬ElevenRisePartnersJoinAtExit ((elevenRise^[length]) ((shortcut^[t]) p))) ∧
      (∀ t j, 0 < t → t + j ≤ a → oddSteps t p ≤ d →
        0 < ((shortcut^[t]) p) / 2 ^ j → ¬ReachesOne (((shortcut^[t]) p) / 2 ^ j) →
        ¬TernaryFloorOffsetAtMost a d t (((shortcut^[t]) p) % 2 ^ j)) ∧
      (∀ length, ElevenRiseRun p length → ¬InitialScaledRiseJoiningExit length ((elevenRise^[length]) p)) ∧
      (∀ t length, 0 < t → t ≤ a → oddSteps t p ≤ d → TernaryFloorOffsetAtMostOne a d t →
        ElevenRiseRun ((shortcut^[t]) p) length →
        ¬AdjacentScaledRiseJoiningExit length ((elevenRise^[length]) ((shortcut^[t]) p))) ∧
      AllIntegralRisePartnersReachOne p ∧
      (∀ t, 0 < t → t ≤ a → oddSteps t p ≤ d → TernaryFloorOffsetAtMostOne a d t →
        AllIntegralRisePartnersReachOne ((shortcut^[t]) p)) ∧
      (∀ length, ElevenRiseRun p length → ¬EarlierRisePartnerJoiningExit length ((elevenRise^[length]) p)) ∧
      (∀ t length, 0 < t → t ≤ a → oddSteps t p ≤ d → TernaryFloorOffsetAtMostOne a d t →
        ElevenRiseRun ((shortcut^[t]) p) length →
        ¬EarlierRisePartnerJoiningExit length ((elevenRise^[length]) ((shortcut^[t]) p))) ∧
      AllEarlierRisePartnersReachOne p ∧
      (∀ t, 0 < t → t ≤ a → oddSteps t p ≤ d → TernaryFloorOffsetAtMostOne a d t →
        AllEarlierRisePartnersReachOne ((shortcut^[t]) p)) ∧
      OneHalvingAfterInitialOddRun p ∧
      AvoidsEarlierPureOddPartnerExits p ∧
      OddThenRiseRestrictions p ∧ RankedAlternatingExitRestrictions p ∧
      (p % 4 = 1 → ∃ b e q t, 0 < e ∧ e < d ∧ 0 < t ∧ t + b = a ∧
        ((shortcut^[t]) p) = q ∧ q < p ∧ AdjacentRisingWitness q b e) := by
  have base : convergenceLabel 1 = true := (convergenceLabel_true 1).mpr ⟨0, rfl⟩
  obtain ⟨n, positive, bad⟩ := failure
  obtain ⟨a, c, source⟩ := ternary_cone_minimum_reverse convergenceLabel
    convergenceLabel_half convergenceLabel_odd base ⟨n, positive, (convergenceLabel_false n).mpr bad⟩
  let d := c + 1
  let p := dyadicTernaryFloor a d
  obtain ⟨pos, odd, color, lower_third, proper, triple, lower_denominator⟩ := source
  have d_pos : 0 < d := Nat.succ_pos c
  have phase : (2 : Nat) ^ a % 3 ^ d < 3 ^ (d - 1) := by simpa only [d, Nat.add_sub_cancel] using lower_third
  have earlier (e : Nat) (before : e < d) (b : Nat) (positive : 0 < dyadicTernaryFloor b e) :
      convergenceLabel (dyadicTernaryFloor b e) = true :=
    lower_denominator e (Nat.le_of_lt_succ before) b positive
  obtain ⟨residue, lower_ninth⟩ := ternary_floor_early_restrictions convergenceLabel
    convergenceLabel_half convergenceLabel_odd base d_pos pos phase color earlier
  have avoids : ¬(ternaryFloorForbidden p ∨ p % 256 = 43 ∨ p % 256 = 185) := by
    intro covered
    rcases covered with old | prefix_join
    · rcases old with short | aligned
      · exact residue short
      · have input : p % 64 = 15 := by
          change p % 256 = 15 ∨ p % 512 = 79 at aligned
          rcases aligned with h | h <;> omega
        exact (ternary_floor_ninth_avoids_aligned_half_classes convergenceLabel
          convergenceLabel_half convergenceLabel_odd d_pos (lower_ninth input) color earlier) aligned
    · have joins := ternary_floor_avoids_early_three_bit_prefix_join convergenceLabel
        convergenceLabel_half convergenceLabel_odd d_pos phase earlier prefix_join
      exact Bool.noConfusion (color.symm.trans joins)
  have mixed_partners {b e q shift : Nat} (e_le : e ≤ d) (shift_le : shift ≤ 1)
      (shape : q = dyadicTernaryFloor b e + shift) : AllEarlierRisePartnersReachOne q := by
    intro band j length positive long run integral
    exact (convergenceLabel_true _).mp (integrally_mixed_partner_true_after_long_rise convergenceLabel
      convergenceLabel_half convergenceLabel_odd positive long shift_le shape run integral
      (fun f before b positive => earlier f (before.trans_le e_le) b positive))
  have starting_partners : AllEarlierRisePartnersReachOne p :=
    mixed_partners (e := d) (shift := 0) le_rfl (by decide) (by change p = p + 0; simp)
  have later_partners (t : Nat) (tick : 0 < t) (clock : t ≤ a) (odd_count : oddSteps t p ≤ d)
      (offset : TernaryFloorOffsetAtMostOne a d t) : AllEarlierRisePartnersReachOne ((shortcut^[t]) p) := by
    have adjacent := shortcut_iterate_is_one_above_ternary_floor tick clock odd phase odd_count offset
    exact mixed_partners (Nat.sub_le _ _) (by decide : 1 ≤ 1) adjacent.symm
  have p_half : convergenceLabel (p / 2) = true := by
    have large : 3 < p := false_positive_is_above_three convergenceLabel convergenceLabel_half
      convergenceLabel_odd base pos color
    have positive_half : 0 < p / 2 ^ 1 := by rw [pow_one]; omega
    simpa only [pow_one] using proper 1 (by decide) positive_half
  refine ⟨a, d, d_pos, pos, odd, (convergenceLabel_false p).mp color, phase,
    fun j depth positive => (convergenceLabel_true _).mp (proper j depth positive),
    fun j positive => (convergenceLabel_true _).mp (triple j positive),
    avoids, lower_ninth, ?_, ?_, ?_, ?_, ?_, ?_, integral_rise_partners_of_earlier_rise_partners starting_partners,
    ?_, ?_, ?_, starting_partners, later_partners, ?_, ?_,
    odd_then_rise_restrictions_of_false_with_true_prefixes color p_half proper,
    ranked_alternating_exit_restrictions (shift := 0) (by decide) (by change p = p + 0; simp) color earlier, ?_⟩
  · intro t tick clock odd_count forbidden offset
    let m := (shortcut^[t]) p
    change m % 8 = 5 ∨ m % 16 = 3 at forbidden
    have m_odd : m % 2 = 1 := by rcases forbidden with h | h <;> omega
    have suffix := ternary_floor_offset_forces_suffix convergenceLabel convergenceLabel_half
      convergenceLabel_odd base d_pos tick clock odd phase odd_count offset color earlier m_odd
    change m % 8 = 1 ∨ m % 8 = 7 ∨ m % 16 = 11 at suffix
    rcases forbidden with h | h <;> rcases suffix with j | j | j <;> omega
  · intro length long run
    exact ternary_floor_avoids_long_rise_with_joining_exit convergenceLabel
      convergenceLabel_half convergenceLabel_odd long phase color earlier run
  · intro t length tick clock odd_count offset long run
    exact ternary_floor_offset_avoids_long_rise_with_joining_exit convergenceLabel
      convergenceLabel_half convergenceLabel_odd tick clock odd phase odd_count offset long color earlier run
  · intro t j tick clock odd_count positive bad_prefix
    exact ternary_floor_false_binary_prefix_forces_large_offset convergenceLabel
      d_pos tick clock odd phase odd_count earlier positive ((convergenceLabel_false _).mpr bad_prefix)
  · intro length run
    exact ternary_floor_avoids_scaled_rise_exits convergenceLabel
      convergenceLabel_half convergenceLabel_odd phase run color earlier
  · intro t length tick clock odd_count offset run
    exact ternary_floor_adjacent_avoids_scaled_rise_exits convergenceLabel
      convergenceLabel_half convergenceLabel_odd tick clock odd phase odd_count offset run color earlier
  · intro t tick clock odd_count offset
    exact integral_rise_partners_of_earlier_rise_partners (later_partners t tick clock odd_count offset)
  · intro length run
    exact ternary_floor_shift_avoids_earlier_rise_partner_exits convergenceLabel
      convergenceLabel_half convergenceLabel_odd (by decide : 0 ≤ 1)
      (show p = dyadicTernaryFloor a d + 0 by rfl) run color earlier
  · intro t length tick clock odd_count offset run
    have adjacent := shortcut_iterate_is_one_above_ternary_floor tick clock odd phase odd_count offset
    have state := (shortcut_iterate_label convergenceLabel convergenceLabel_half convergenceLabel_odd t p).trans color
    exact ternary_floor_shift_avoids_earlier_rise_partner_exits convergenceLabel
      convergenceLabel_half convergenceLabel_odd (by decide : 1 ≤ 1) adjacent.symm run state
      (fun e before b positive => earlier e (before.trans_le (Nat.sub_le _ _)) b positive)
  · intro k u form odd_tail
    have triple_true : convergenceLabel (3 * p) = true := by
      have positive_triple : 0 < (3 * p) / 2 ^ 0 := by
        simpa only [pow_zero, Nat.div_one] using Nat.mul_pos (by decide : 0 < (3 : Nat)) pos
      simpa only [pow_zero, Nat.div_one] using triple 0 positive_triple
    exact reverse_tripling_odd_run_terminal_mod_four convergenceLabel convergenceLabel_half
      convergenceLabel_odd form odd_tail color triple_true
  · intro k u form u_pos
    exact false_with_true_half_avoids_earlier_pure_odd_exits convergenceLabel convergenceLabel_half
      convergenceLabel_odd form u_pos color p_half
  · intro one_mod_four
    obtain ⟨b, e, q, t, e_pos, before, tick, clocks, orbit, descends, region,
      shape, positive_floor, half_true, q_bad⟩ := lowest_third_one_mod_four_reaches_adjacent_rising_site
        convergenceLabel convergenceLabel_half convergenceLabel_odd base
        d_pos pos one_mod_four phase color earlier
    have all := mixed_partners before.le (by decide : 1 ≤ 1) shape
    have q_odd : q % 2 = 1 := by rcases region with seven | eleven <;> omega
    have q_prefix (j : Nat) (depth : 0 < j) (prefix_pos : 0 < q / 2 ^ j) :
        convergenceLabel (q / 2 ^ j) = true := by
      have eq := (odd_adjacent_floor_binary_prefix shape q_odd depth prefix_pos).2
      rw [eq] at prefix_pos ⊢
      exact earlier e before (b - j) prefix_pos
    refine ⟨b, e, q, t, e_pos, before, tick, clocks, orbit, descends, region, shape,
      positive_floor, (convergenceLabel_true _).mp (earlier e before b positive_floor),
      (convergenceLabel_true _).mp half_true,
      fun j depth prefix_pos => (convergenceLabel_true _).mp (q_prefix j depth prefix_pos),
      (convergenceLabel_false _).mp q_bad, ?_, ?_,
      odd_then_rise_restrictions_of_false_with_true_prefixes q_bad half_true q_prefix, all,
      ranked_alternating_exit_restrictions (by decide) shape q_bad
        (fun d' before_e b positive => earlier d' (before_e.trans before) b positive), ?_⟩
    · intro k u form odd_tail
      exact false_with_true_half_odd_run_terminal_mod_four convergenceLabel convergenceLabel_half
        convergenceLabel_odd form odd_tail q_bad half_true
    · intro k u form u_pos
      exact false_with_true_half_avoids_earlier_pure_odd_exits convergenceLabel convergenceLabel_half
        convergenceLabel_odd form u_pos q_bad half_true
    · intro length run
      exact ternary_floor_shift_avoids_earlier_rise_partner_exits convergenceLabel
        convergenceLabel_half convergenceLabel_odd (by decide : 1 ≤ 1) shape run q_bad
        (fun d' bounded b positive => earlier d' (bounded.trans before) b positive)

#print axioms counterexample_has_ternary_floor_offset_barriers

def extendedBandSourceEligible (excluded : Nat → Bool) (n₀ X q : Nat) : Bool :=
  !quarterBridgeSource (3 * q) &&
    ((decide (n₀ ≤ 3 * q ∧ 3 * q ≤ X ∧ oddCrestDigit (3 * q) = 1) && !excluded (3 * q)) ||
      (decide (2 * n₀ + 1 ≤ 3 * q ∧ 3 * q ≤ 2 * X + 1 ∧ q % 4 = 1 ∧
        oddCrestDigit ((3 * q - 1) / 2) = 1) && !excluded ((3 * q - 1) / 2)))

abbrev extendedBandQuarterEligible := extendedBandSourceEligible quarterBridgeSource

private theorem extended_band_source_eligible_of_failure {n₀ X n q : Nat} (excluded : Nat → Bool)
    (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n)
    (lower : n₀ ≤ n) (upper : n ≤ X) (bad : convergenceLabel n = false)
    (form : n = 3 * q ∨ (2 * n + 1 = 3 * q ∧ q % 4 = 1))
    (failure : FailedTripling convergenceLabel q) (clear : excluded n = false) :
    extendedBandSourceEligible excluded n₀ X q = true := by
  have n_odd : n % 2 = 1 := by
    by_contra! even
    have good := (convergenceLabel_true (n / 2)).mpr (smaller (n / 2) (by omega) (by omega))
    have same := convergenceLabel_half (n / 2)
    rw [show 2 * (n / 2) = n by omega, bad, good] at same
    contradiction
  have crest := false_crest_digit_below_double convergenceLabel convergenceLabel_half
    convergenceLabel_odd least_pos (by omega)
    (fun m pos below => (convergenceLabel_true m).mpr (smaller m pos below)) lower n_odd bad
  have triple_clear : quarterBridgeSource (3 * q) = false := by
    have below : 3 * q < 4 * n₀ + 3 := by
      rcases form with direct | ⟨lift, _⟩ <;> omega
    cases cover : quarterBridgeSource (3 * q) with
    | false => rfl
    | true =>
      exact False.elim ((convergenceLabel_false _).mp failure.2
        (quarter_bridge_reaches_one_below_fourfold smaller below cover))
  simp only [extendedBandSourceEligible, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨triple_clear, ?_⟩
  rcases form with direct | ⟨lift, odd⟩
  · exact Or.inl ⟨⟨by omega, by omega, direct ▸ crest⟩, direct ▸ clear⟩
  · have source : (3 * q - 1) / 2 = n := by omega
    exact Or.inr ⟨⟨by omega, by omega, odd, source.symm ▸ crest⟩, source.symm ▸ clear⟩

private theorem false_start_passes_convergence_filter {excluded : Nat → Bool} {n : Nat}
    (bad : convergenceLabel n = false) (safe : excluded n = true → ReachesOne n) :
    excluded n = false := by
  cases cover : excluded n with
  | false => rfl
  | true => exact False.elim ((convergenceLabel_false n).mp bad (safe cover))

/-- The two source forms at each cutoff can be filtered by any test
which certifies convergence throughout the band. -/
private theorem extended_counterexample_band_le_source_filtered_failures {n₀ X : Nat}
    (excluded : Nat → Bool)
    (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n)
    (safe : ∀ n ≤ X, excluded n = true → ReachesOne n) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix convergenceLabel X).card ≤
      ((oddTriplingFailurePrefix convergenceLabel P).filter
        (fun q => extendedBandSourceEligible excluded n₀ X q = true)).card +
      ((oddTriplingFailurePrefix convergenceLabel ((2 * P + 1) / 3)).filter
        (fun q => extendedBandSourceEligible excluded n₀ P q = true)).card := by
  apply extended_false_band_le_two_filtered_cutoffs convergenceLabel convergenceLabel_half
    convergenceLabel_odd least_pos band
    (fun n pos below => (convergenceLabel_true n).mpr (smaller n pos below))
  intro Y capped n q lower upper bad form failure
  exact extended_band_source_eligible_of_failure excluded least_pos (by omega) smaller
    lower upper bad form failure (false_start_passes_convergence_filter bad (safe n (upper.trans capped)))

/-- Up to twice the least counterexample, the first failure count can
discard both source forms caught by the adaptive quarter-size test. -/
theorem extended_counterexample_band_le_quarter_filtered_failures {n₀ X : Nat}
    (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix convergenceLabel X).card ≤
      ((oddTriplingFailurePrefix convergenceLabel P).filter
        (fun q => extendedBandQuarterEligible n₀ X q = true)).card +
      (oddTriplingFailurePrefix convergenceLabel ((2 * P + 1) / 3)).card := by
  dsimp only
  have filtered := extended_counterexample_band_le_source_filtered_failures quarterBridgeSource least_pos band smaller
    (fun _ upper => quarter_bridge_reaches_one_below_fourfold smaller (by omega))
  exact filtered.trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)

def extendedBandChildEligible (excluded : Nat → Bool) (n₀ X p : Nat) : Bool :=
  let child := if p % 4 = 1 then (3 * p - 1) / 2 else (3 * p + 1) / 2
  (decide (n₀ ≤ child ∧ child ≤ X ∧ oddCrestDigit child = 1) && !excluded child) &&
    !(decide (p % 4 = 1) && quarterBridgeSource (3 * p))

/-- A second-level charge also needs a larger source that survives
the tests. The odd parent determines that source uniquely. -/
theorem extended_counterexample_band_le_child_filtered_failures {n₀ X : Nat}
    (excluded : Nat → Bool) (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n)
    (safe : ∀ n ≤ X, excluded n = true → ReachesOne n) :
    let P := (2 * X + 1) / 3
    (falseStartPrefix convergenceLabel X).card ≤
      ((oddTriplingFailurePrefix convergenceLabel P).filter
        (fun q => extendedBandSourceEligible excluded n₀ X q = true)).card +
      ((oddTriplingFailurePrefix convergenceLabel ((2 * P + 1) / 3)).filter (fun q =>
        extendedBandSourceEligible (fun p => excluded p || !extendedBandChildEligible excluded n₀ X p)
          n₀ P q = true)).card := by
  apply extended_false_band_le_child_filtered_cutoffs convergenceLabel convergenceLabel_half
    convergenceLabel_odd least_pos band
    (fun m pos below => (convergenceLabel_true m).mpr (smaller m pos below))
    (fun p => extendedBandChildEligible excluded n₀ X p = true)
  · intro n p lower upper bad edge _
    have odd : n % 2 = 1 := by
      rcases edge with ⟨source, mod⟩ | ⟨source, mod⟩ <;> omega
    have crest := false_crest_digit_below_double convergenceLabel convergenceLabel_half
      convergenceLabel_odd least_pos (by omega)
      (fun m pos below => (convergenceLabel_true m).mpr (smaller m pos below)) lower odd bad
    have same : (if p % 4 = 1 then (3 * p - 1) / 2 else (3 * p + 1) / 2) = n := by
      rcases edge with ⟨source, mod⟩ | ⟨source, mod⟩
      · rw [if_pos mod]
        omega
      · rw [if_neg (by omega)]
        omega
    have triple_clear : (decide (p % 4 = 1) && quarterBridgeSource (3 * p)) = false := by
      rcases edge with ⟨source, mod⟩ | ⟨source, mod⟩
      · have rise : convergenceLabel n = convergenceLabel (2 * n + 1) := by
          rcases odd_run_label_split convergenceLabel convergenceLabel_half convergenceLabel_odd odd with drop | rise
          · have good := (convergenceLabel_true _).mpr (smaller ((n - 1) / 2) (by omega) (by omega))
            rw [bad, good] at drop
            contradiction
          · exact rise
        have false_triple : convergenceLabel (3 * p) = false := by rw [← source, ← rise, bad]
        have clear : quarterBridgeSource (3 * p) = false :=
          false_start_passes_convergence_filter false_triple
            (quarter_bridge_reaches_one_below_fourfold smaller (by omega))
        simp [clear]
      · have diff : p % 4 ≠ 1 := by omega
        simp [diff]
    unfold extendedBandChildEligible
    rw [same]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨⟨⟨lower, upper, crest⟩, false_start_passes_convergence_filter bad (safe n upper)⟩, triple_clear⟩
  · intro n q lower upper bad form failure
    exact extended_band_source_eligible_of_failure excluded least_pos band smaller
      lower upper bad form failure (false_start_passes_convergence_filter bad (safe n upper))
  · intro p q lower upper bad form failure child
    apply extended_band_source_eligible_of_failure _ least_pos (by omega) smaller lower upper bad form failure
    have clear := false_start_passes_convergence_filter bad (safe p (by omega))
    simp [clear, child]

/-- At both cutoffs, either comparison can remove a source from
the exact count, with arbitrary finite budgets for the half-size test. -/
theorem extended_counterexample_band_le_quarter_and_half_filtered_failures {n₀ X : Nat}
    (forward inverse ternary : Nat) (least_pos : 1 < n₀) (band : X < 2 * n₀)
    (smaller : ∀ n, 0 < n → n < n₀ → ReachesOne n) :
    let P := (2 * X + 1) / 3
    let excluded := fun n => quarterBridgeSource n || nativeHalfDescentCovered forward inverse ternary n
    (falseStartPrefix convergenceLabel X).card ≤
      ((oddTriplingFailurePrefix convergenceLabel P).filter (fun q =>
        extendedBandSourceEligible excluded n₀ X q = true)).card +
      ((oddTriplingFailurePrefix convergenceLabel ((2 * P + 1) / 3)).filter (fun q =>
        extendedBandSourceEligible (fun p => excluded p || !extendedBandChildEligible excluded n₀ X p)
          n₀ P q = true)).card := by
  apply extended_counterexample_band_le_child_filtered_failures _ least_pos band smaller
  intro n upper covered
  have detected : quarterBridgeSource n = true ∨ nativeHalfDescentCovered forward inverse ternary n = true := by
    simpa only [Bool.or_eq_true] using covered
  rcases detected with quarter | half
  · exact quarter_bridge_reaches_one_below_fourfold smaller (by omega) quarter
  · obtain ⟨m, positive, below, same⟩ := native_half_descent_covered_sound convergenceLabel
      convergenceLabel_half convergenceLabel_odd half
    have good := (convergenceLabel_true m).mpr (smaller m positive (by omega))
    rw [same] at good
    exact (convergenceLabel_true n).mp good

end CollatzResearch

#print axioms CollatzResearch.exact_target_iff_no_rising_boundary
#print axioms CollatzResearch.convergence_mixed_harmonic_le
#print axioms CollatzResearch.convergence_odd_failure_harmonic_le
#print axioms CollatzResearch.least_counterexample_relative_residue_discrepancy
#print axioms CollatzResearch.least_counterexample_relative_residue_discrepancy_after_first_band
#print axioms CollatzResearch.least_counterexample_relative_residue_discrepancy_after_double
#print axioms CollatzResearch.least_counterexample_two_step_discrepancy
#print axioms CollatzResearch.least_counterexample_multistep_discrepancy
#print axioms CollatzResearch.least_counterexample_six_step_concentration
#print axioms CollatzResearch.least_counterexample_six_step_odd_majority
#print axioms CollatzResearch.least_counterexample_six_step_expanding_mass
#print axioms CollatzResearch.least_counterexample_unit_residue_nine_excess
#print axioms CollatzResearch.exact_target_iff_residue_two_share
#print axioms CollatzResearch.exact_target_iff_unit_residue_nine_share
#print axioms CollatzResearch.exact_target_iff_six_step_odd_share
#print axioms CollatzResearch.least_counterexample_dyadic_anchor_mismatch
#print axioms CollatzResearch.exact_target_iff_adjacent_anchor_share
#print axioms CollatzResearch.least_counterexample_forces_many_tripling_failures
#print axioms CollatzResearch.least_counterexample_forces_tripling_failures_above_nine_twentieths
#print axioms CollatzResearch.exact_target_iff_nine_twentieths_tripling_failure_count
#print axioms CollatzResearch.first_counterexample_band_le_tripling_failures
#print axioms CollatzResearch.first_counterexample_band_le_remaining_tripling
#print axioms CollatzResearch.least_counterexample_mixed_orientation_gap
#print axioms CollatzResearch.exact_target_iff_directed_failure_count
#print axioms CollatzResearch.exact_target_iff_unit_tripling
#print axioms CollatzResearch.exact_target_iff_unbounded_dyadic_words
#print axioms CollatzResearch.exact_target_iff_remaining_unit_tripling
#print axioms CollatzResearch.exact_target_iff_unit_tripling_outside_near_one_families
#print axioms CollatzResearch.exact_target_iff_remaining_triples_reach_one
#print axioms CollatzResearch.least_failure_forces_rise
#print axioms CollatzResearch.least_failure_forces_rise_below_twice
#print axioms CollatzResearch.least_failure_avoids_sixtyfour_fifteen
#print axioms CollatzResearch.least_failure_avoids_273_mod_1458
#print axioms CollatzResearch.least_failure_avoids_expanding_branch_descents
#print axioms CollatzResearch.least_failure_avoids_native_inverse_descents
#print axioms CollatzResearch.least_failure_avoids_bounded_reverse_descents
#print axioms CollatzResearch.least_failure_residue_two_site_height
#print axioms CollatzResearch.least_failure_avoids_18559_with_six_zero_digits
#print axioms CollatzResearch.least_failure_avoids_dropping_middle_shadows
#print axioms CollatzResearch.least_failure_avoids_251_mod_16384
#print axioms CollatzResearch.least_failure_avoids_157823_with_465_zero_digits
#print axioms CollatzResearch.least_failure_avoids_157823_with_2877255_mod_4782969
#print axioms CollatzResearch.least_failure_avoids_157823_mod_4194304
#print axioms CollatzResearch.least_failure_avoids_477631_with_637_mod_729
#print axioms CollatzResearch.least_failure_avoids_1910527_mod_8388608
#print axioms CollatzResearch.quarter_bridge_reaches_one_below_fourfold
#print axioms CollatzResearch.quarter_representative_covered_sound
#print axioms CollatzResearch.least_counterexample_forces_quarter_filtered_tripling_failures
#print axioms CollatzResearch.uncovered_primitive_iff_quarter_reaches_one
#print axioms CollatzResearch.primitive_source_quarter_reaches_one
#print axioms CollatzResearch.uncovered_primitive_failures_avoid_seven_mod_eight
#print axioms CollatzResearch.least_counterexample_forces_tripling_failures_with_true_dyadic_anchors
#print axioms CollatzResearch.tripling_failure_source_with_all_dyadic_ancestors
#print axioms CollatzResearch.least_counterexample_forces_tripling_failures_with_all_ancestors_true
#print axioms CollatzResearch.all_dyadic_ancestor_tripling_failure_harmonic_bound
#print axioms CollatzResearch.tripling_failures_with_true_deep_ancestors_harmonic_bound
#print axioms CollatzResearch.all_ancestor_tripling_failure_evades_native_joins
#print axioms CollatzResearch.all_ancestor_tripling_failure_three_mod_four_evades_half_join
#print axioms CollatzResearch.exact_target_iff_all_ancestors_tripling_failure_count
#print axioms CollatzResearch.convergent_start_in_every_dyadic_cone
#print axioms CollatzResearch.exact_target_iff_no_reverse_dyadic_frontier_tripling
#print axioms CollatzResearch.reverse_dyadic_frontier_failure_harmonic_bound
#print axioms CollatzResearch.reverse_dyadic_frontier_failure_evades_native_joins
#print axioms CollatzResearch.least_counterexample_nearby_reverse_or_eight_classes
#print axioms CollatzResearch.exact_target_iff_seven_mod_eight_frontier_and_eight_classes
#print axioms CollatzResearch.extended_counterexample_band_le_quarter_filtered_failures
#print axioms CollatzResearch.extended_counterexample_band_le_child_filtered_failures
#print axioms CollatzResearch.extended_counterexample_band_le_quarter_and_half_filtered_failures
