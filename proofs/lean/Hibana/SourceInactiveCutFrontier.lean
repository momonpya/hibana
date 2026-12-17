import Hibana.SourceInactiveFrontier

set_option autoImplicit false

/-!
The existing frontier geometry theorem instantiated at the residual immutable
source relation. The discharge argument is fixed throughout the moves. Native
must supply the existing checked-source cut predicate. No raw cut certificate,
callback readiness or full acceptance is established. All literal slots remain
quantified; selected erasure/ownership retain their armChecked obligations.
-/
namespace Hibana.SourceInactiveCutFrontier
open EndpointDelegation NullableInactiveArmProposal SourceInactiveFrontier

def Required (source : Source) (discharged : Nat → Nat → Bool)
    (first second : Nat) : Prop :=
  source.before first second = true ∧ discharged first second = false

theorem a_cut_aware_frontier_repairs_incident_edges_and_retains_satisfied_edges
    (source : Source) (discharged : Nat → Nat → Bool)
    (move : Move) (blocks : List (Schedule Nat))
    (frontier : Frontier (Required source discharged) move blocks) :
    (∀ first second, Required source discharged first second → Incident move first second →
      Order (relocate move.first move.stop move.anchor blocks) first second) ∧
    (∀ first second, Required source discharged first second → Order blocks first second →
      Order (relocate move.first move.stop move.anchor blocks) first second) := by
  exact a_legal_frontier_repairs_incident_required_edges_and_retains_satisfied_edges
    (Required source discharged) move blocks frontier

theorem a_checked_cut_aware_frontier_list_establishes_every_covered_required_edge
    (source : Source) (discharged : Nat → Nat → Bool)
    (moves : List Move) (blocks : List (Schedule Nat))
    (frontiers : Frontiers (Required source discharged) moves blocks)
    (covered : ∀ first second, Required source discharged first second →
      Order blocks first second ∨ ∃ move ∈ moves, Incident move first second) :
    ∀ first second, Required source discharged first second →
      Order (repeated moves blocks) first second := by
  exact a_finite_checked_frontier_list_establishes_every_covered_required_edge
    (Required source discharged) moves blocks frontiers covered

end Hibana.SourceInactiveCutFrontier
