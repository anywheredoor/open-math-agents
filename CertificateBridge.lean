import ClayBridge
import Breakdown.CellReduction.CellLayerBreakdownClosed

/-! # Whole-space consequences of an Appendix B certificate -/

namespace ClayNavierStokesBridge

open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem

/-- A verified cell system would refute (A) and establish (C) using zero force. -/
theorem clay_R3_results_of_cell_system {k : ℕ} {C : Type} {nE nM : ℕ}
    (data : CellLayerData k C nE nM) (instances : Instance.InstanceData k C nE nM)
    (calculus : CellCalculus.CellCalculusEntry data) (tree : TreeEntry data calculus)
    (entries : CellLayerEntries data calculus tree) (numbers : CoerciveNumbers)
    (reductions : ReductionEntries k)
    (certificate : CellSystemCondition data instances calculus tree entries numbers reductions) :
    (¬ (type_of% @NavierStokes.navier_stokes_existence_and_smoothness_R3)) ∧
    (type_of% @NavierStokes.navier_stokes_breakdown_R3) := by
  have space := spaceBreakdown_of_cell_system_condition data instances
    calculus tree entries numbers reductions certificate
  exact ⟨refutes_R3 space, proves_R3_breakdown space⟩

#print axioms Breakdown.CellLayerSystem.spaceBreakdown_of_cell_system_condition
#print axioms clay_R3_results_of_cell_system

end ClayNavierStokesBridge
