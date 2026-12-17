import Hibana.ReceiptComposition
import Hibana.ReceiptSourceBoundary
import Hibana.SelectedIdentityUniqueness

set_option autoImplicit false

namespace Hibana.ReceiptCertificate
open EndpointDelegation NullableExpansion NullableExpansionAdapter ReceiptFrontier
open FixedReceiptProjection ReceiptComposition

def afterQuery (source : Source) (first stop event : Nat) : Bool :=
  source.before first event && source.before (stop - 1) event

/-- Direct rendering of the strengthened immutable propagation domain.
    Every suffix output is still checked by afterQuery, independently of
    whether its row can propagate information. -/
def propagationAllowed (source : Source) (queryFirst queryStop activeFirst activeStop event : Nat) : Bool :=
  afterQuery source queryFirst queryStop event &&
    (rollIntervals source 0).all fun range =>
      decide (range.1 < activeStop ∧ activeFirst < range.2 →
        ¬ (range.1 ≤ event ∧ event < range.2))

theorem the_literal_propagation_filter_supplies_both_boundaries_and_roll_separation
    (source : Source) (queryFirst queryStop activeFirst activeStop event : Nat)
    (allowed : propagationAllowed source queryFirst queryStop activeFirst activeStop event = true) :
    source.before queryFirst event = true ∧ source.before (queryStop - 1) event = true ∧
      NoOverlappingRollTarget source 0 activeFirst activeStop event := by
  have both := Bool.and_eq_true_iff.mp allowed
  have bounds := Bool.and_eq_true_iff.mp both.1
  refine ⟨bounds.1, bounds.2, ?_⟩
  intro range member lower upper
  exact (of_decide_eq_true (List.all_eq_true.mp both.2 range member)) ⟨lower, upper⟩

/-- The complete source-level causal conclusion. All supplied analysis
    predicates are finite original-source checks. Full selected occurrence
    uniqueness and positional ordering are derived, not model checks left to
    a nonexistent runtime expanded-normalization pass.

    The `embedded` argument describes this actual active-arm occurrence in
    the selected execution. The native proof separately uses the sealed
    source/local marker mapping and protected current receipt to show that
    an unobserved active arm cannot have accepted an old output. -/
theorem checked_source_frontiers_order_every_old_observer_entry_before_the_exact_input
    (actors : Actors) (choices : Choices) (controller observer target : Nat)
    (different : observer ≠ controller)
    (context : ReceiptSourceBoundary.Context) (resolver : Option Nat) (left right active : Source)
    {nullable : Address → Bool} {activeSite : Address} {activeContext : List Stamp}
    {activeStart : Nat} {whole arm : Padded}
    (wholeDerived : Derives nullable (context.plug (.route resolver left right)) [] [] 0 whole)
    (armDerived : Derives nullable active activeSite activeContext activeStart arm)
    (embedded : SelectedSubtree (arm.erase choices) (whole.erase choices))
    (activeInside : context.offset ≤ activeStart ∧
      activeStart + active.eventCount ≤ context.offset + (Source.route resolver left right).eventCount)
    (coherent : localCoherenceCheck actors (context.plug (.route resolver left right)) 0 = true)
    (checks : CheckedAnalyses actors
      (propagationAllowed (context.plug (.route resolver left right)) context.offset
        (context.offset + (Source.route resolver left right).eventCount) activeStart (activeStart + active.eventCount))
      (afterQuery (context.plug (.route resolver left right)) context.offset
        (context.offset + (Source.route resolver left right).eventCount))
      controller observer nullable (context.plug (.route resolver left right)) active activeSite activeStart)
    (targetCheck : (guardedScan actors
      (propagationAllowed (context.plug (.route resolver left right)) context.offset
        (context.offset + (Source.route resolver left right).eventCount) activeStart (activeStart + active.eventCount))
      (fun event => decide (event = target)) (actors target).1 nullable
      (context.plug (.route resolver left right)) [] 0 (fun actor => decide (actor = controller))).valid = true)
    (incoming : Occurrence) (incomingSelected : incoming ∈ (whole.erase choices).occurrences)
    (incomingOrigin : incoming.origin = target)
    (incomingAllowed : propagationAllowed (context.plug (.route resolver left right)) context.offset
      (context.offset + (Source.route resolver left right).eventCount) activeStart (activeStart + active.eventCount)
      target = true)
    (incomingActor : (actors target).2 = observer) (remote : (actors target).1 ≠ observer) :
    ∀ oldEvent ∈ (arm.erase choices).occurrences, ∀ side action,
      action? (rows actors choices whole) ⟨position choices whole oldEvent, side⟩ = some action →
      action.actor = observer →
      action? (rows actors choices whole) ⟨position choices whole incoming, .receive⟩ =
          some ⟨observer, incoming.message.receiver, .receive⟩ ∧
        Relation.TransGen (SourcePointEdge whole.layout (rows actors choices whole))
          (ActionId.entryPoint ⟨position choices whole oldEvent, side⟩)
          (.committed ⟨position choices whole incoming, .receive⟩) := by
  intro oldEvent oldSelected side action decoded localActor
  have unique := SelectedIdentityUniqueness.every_derivation_has_unique_selected_identities wholeDerived choices
  apply checked_analyses_give_the_old_action_to_exact_incoming_path actors _ _ choices controller observer target
    different wholeDerived armDerived embedded unique coherent checks
    (fun event allowed => (the_literal_propagation_filter_supplies_both_boundaries_and_roll_separation
      _ _ _ _ _ event allowed).2.2) ?_ targetCheck incoming incomingSelected incomingOrigin incomingAllowed
      incomingActor remote oldEvent oldSelected side action decoded localActor
  intro old next lower upper targetBound allowed
  have domain := the_literal_propagation_filter_supplies_both_boundaries_and_roll_separation
    _ _ _ _ _ next allowed
  exact ReceiptSourceBoundary.both_real_query_boundaries_cover_every_old_arm_row
    context resolver left right old next ⟨by omega, by omega⟩ targetBound domain.1 domain.2.1

#print axioms the_literal_propagation_filter_supplies_both_boundaries_and_roll_separation
#print axioms checked_source_frontiers_order_every_old_observer_entry_before_the_exact_input

end Hibana.ReceiptCertificate
