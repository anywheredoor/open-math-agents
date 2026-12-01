import FormalConjectures.Millennium.NavierStokes
import ComparatorChallenges.NavierStokes

/-! # Comparing the Lean statement of the forced result to the pinned Clay statement -/

namespace ClayNavierStokesBridge

open NavierStokes

/-- The published forced whole-space comparator uses the desk's exact mathematical conditions. -/
theorem forced_R3_statement_equivalence :
    (type_of% @Comparator.navier_stokes_breakdown_R3) ↔
    (type_of% @NavierStokes.navier_stokes_breakdown_R3) := by
  constructor <;> intro h ν hν
  all_goals
    obtain ⟨u₀, f, h₀, hf, hnone⟩ := h ν hν
    refine ⟨u₀, f, ⟨⟨h₀.div_free, h₀.smooth⟩, h₀.decay⟩, ⟨⟨hf.smooth⟩, hf.decay⟩, ?_⟩
    rintro ⟨u, p, hu⟩
    exact hnone ⟨u, p, ⟨⟨hu.navier_stokes, hu.div_free, hu.initial_condition, hu.velocity_smooth,
      hu.pressure_smooth⟩, hu.integrable, hu.globally_bounded_energy⟩⟩

/-- The forced torus comparator and the pinned statement agree, including pressure periodicity. -/
theorem forced_periodic_statement_equivalence :
    (type_of% @Comparator.navier_stokes_breakdown_periodic) ↔
    (type_of% @NavierStokes.navier_stokes_breakdown_periodic) := by
  constructor <;> intro h ν hν
  all_goals
    obtain ⟨u₀, f, h₀, hf, hnone⟩ := h ν hν
    refine ⟨u₀, f, ⟨⟨h₀.div_free, h₀.smooth⟩, h₀.isOnePeriodic⟩,
      ⟨⟨hf.smooth⟩, hf.isOnePeriodic, hf.decay⟩, ?_⟩
    rintro ⟨u, p, hu⟩
    exact hnone ⟨u, p, ⟨⟨hu.navier_stokes, hu.div_free, hu.initial_condition, hu.velocity_smooth,
      hu.pressure_smooth⟩, hu.isOnePeriodic_velocity, hu.isOnePeriodic_pressure⟩⟩

#print axioms forced_R3_statement_equivalence
#print axioms forced_periodic_statement_equivalence

end ClayNavierStokesBridge
