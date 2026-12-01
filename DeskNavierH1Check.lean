import DeskNavierR1
import RegularityDeskH1

/-! Exact-type comparison with the pinned Left to Solve R1 reduction. -/

/-- The verified classical alternative has the exact pinned Left to Solve H1 type. -/
theorem desk_navier_R3_H1 : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H1 :=
  fun _ hu₀ => ClayNavierStokesRegularity.clay_R3_classical_alternative hu₀

#print axioms desk_navier_R3_H1
