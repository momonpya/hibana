import Hibana.ReceiptCertificate

set_option autoImplicit false

namespace Hibana.ReceiptConstruction
open EndpointDelegation NullableExpansion NullableExpansionAdapter ReceiptFrontier
open FixedReceiptProjection ReceiptComposition ReceiptCertificate

/-- Construction needs an informing receipt on every selected finite path,
    rather than permission to consume an arbitrary named input. This theorem
    therefore derives its receipt from the mandatory end fact and has no
    singleton-target check, incomingAllowed, or supplied incoming occurrence.

    The exact active-arm embedding is a semantic occurrence of the actual
    child selected by the caller. If that arm is absent there are no old
    observer actions to discharge; the mandatory informing-chain theorem
    still applies to the complete selected path independently. -/
theorem checked_construction_has_a_real_receipt_covering_every_old_observer_entry
    (actors : Actors) (choices : Choices) (controller observer : Nat)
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
      controller observer nullable (context.plug (.route resolver left right)) active activeSite activeStart) :
    ∃ first incoming,
      ReceiptChain (whole.erase choices) actors
        (propagationAllowed (context.plug (.route resolver left right)) context.offset
          (context.offset + (Source.route resolver left right).eventCount) activeStart (activeStart + active.eventCount))
        controller observer first incoming ∧
      action? (rows actors choices whole) ⟨position choices whole incoming, .receive⟩ =
        some ⟨observer, incoming.message.receiver, .receive⟩ ∧
      ∀ oldEvent ∈ (arm.erase choices).occurrences, ∀ side action,
        action? (rows actors choices whole) ⟨position choices whole oldEvent, side⟩ = some action →
        action.actor = observer →
        Relation.TransGen (SourcePointEdge whole.layout (rows actors choices whole))
          (ActionId.entryPoint ⟨position choices whole oldEvent, side⟩)
          (.committed ⟨position choices whole incoming, .receive⟩) := by
  obtain ⟨newFirst, incoming, informed⟩ :=
    the_mandatory_end_fact_has_a_real_selected_informing_chain actors _ _ choices
      controller observer different wholeDerived checks
  have unique := SelectedIdentityUniqueness.every_derivation_has_unique_selected_identities wholeDerived choices
  have newFields := chain_endpoints_are_actual _ _ _ informed
  have originalCoherence := an_original_local_row_check_holds_for_every_selected_copy
    actors choices wholeDerived coherent
  have incomingActions := projected_cross_actor_atom_has_the_exact_send_and_receive
    actors choices whole (slots choices whole unique) originalCoherence incoming newFields.2.1
    (chain_last_is_a_real_cross_actor_receipt _ _ _ informed)
  refine ⟨newFirst, incoming, informed, ?_, ?_⟩
  · simpa only [slots, ← newFields.2.2.2] using incomingActions.2.1
  · intro oldEvent oldSelected side action decoded localActor
    have oldInWhole := selected_subtree_retains_full_occurrences embedded oldEvent oldSelected
    have involved := a_decoded_projected_action_uses_its_original_physical_actor
      actors choices whole oldEvent oldInWhole side action observer decoded localActor
    obtain ⟨oldFirst, oldLast, returned, oldPosition⟩ :=
      every_selected_observer_action_has_its_actual_controller_return actors choices controller observer
        different armDerived checks.backward oldEvent oldSelected involved
    have oldFields := chain_endpoints_are_actual _ _ _ returned
    have oldBounds := selected_occurrence_keeps_its_original_source_bounds choices armDerived oldLast oldFields.2.1
    have newBounds := selected_occurrence_keeps_its_original_source_bounds choices wholeDerived newFirst newFields.1
    have allowed := the_first_message_of_an_informing_chain_is_eligible informed
    have domain := the_literal_propagation_filter_supplies_both_boundaries_and_roll_separation
      _ _ _ _ _ newFirst.origin allowed
    have sourceBefore := ReceiptSourceBoundary.both_real_query_boundaries_cover_every_old_arm_row
      context resolver left right oldLast.origin newFirst.origin ⟨by omega, by omega⟩
      (by simpa only [Nat.zero_add] using newBounds.2) domain.1 domain.2.1
    have separated := the_overlap_guard_separates_every_active_occurrence domain.2.2 oldBounds
    have returnedWhole := a_queried_selected_arm_keeps_its_actual_return_chain
      embedded actors (fun _ => true) returned
    have boundary := original_order_without_a_shared_roll_orders_every_selected_occurrence
      choices wholeDerived oldLast newFirst
      (selected_subtree_retains_full_occurrences embedded oldLast oldFields.2.1) newFields.1
      (by simpa only [Nat.sub_zero] using sourceBefore) separated
    have positionWhole : (whole.erase choices).Before oldEvent.identity oldFirst.identity ∨ oldFirst = oldEvent :=
      oldPosition.imp (selected_subtree_retains_its_source_order embedded _ _) id
    exact (an_old_fixed_image_action_precedes_the_exact_informing_receipt actors choices wholeDerived
      coherent unique (fun _ => true) _ returnedWhole informed boundary oldInWhole positionWhole
      side action decoded localActor).2

#print axioms checked_construction_has_a_real_receipt_covering_every_old_observer_entry

end Hibana.ReceiptConstruction
