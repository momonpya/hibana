import Hibana.FixedReceiptProjection
import Hibana.NoCommonRollOrder

set_option autoImplicit false

namespace Hibana.ReceiptComposition
open EndpointDelegation NullableExpansion NullableExpansionAdapter ReceiptFrontier
open FixedReceiptProjection

/-- The analyses run by the proposed sufficient case. Keeping the active
    and full suffix checks here does not replace the separate protected-row
    native cursor proof. A per-target query is supplied at its actual call. -/
structure CheckedAnalyses (actors : Actors) (eligible required : Nat → Bool)
    (controller observer : Nat) (nullable : Address → Bool)
    (original active : Source) (activeSite : Address) (activeStart : Nat) : Prop where
  activeForward : (scan ⟨.forward, observer, fun _ => true⟩ actors nullable active activeSite activeStart
    (fun actor => decide (actor = controller))).valid = true
  backward : (scan ⟨.backward, observer, fun _ => true⟩ actors nullable active activeSite activeStart
    (fun actor => decide (actor = controller))).valid = true
  suffix : (guardedScan actors eligible required observer nullable original [] 0
    (fun actor => decide (actor = controller))).valid = true
  mandatory : (guardedScan actors eligible required observer nullable original [] 0
    (fun actor => decide (actor = controller))).facts observer = true

theorem the_first_message_of_an_informing_chain_is_eligible
    {tree : Expansion} {actors : Actors} {eligible : Nat → Bool}
    {controller observer : Nat} {first last : Occurrence}
    (chain : ReceiptChain tree actors eligible controller observer first last) :
    eligible first.origin = true := by
  induction chain with
  | single present allowed different => exact allowed
  | tail prior present allowed different sameActor ordered ih => exact ih

theorem a_decoded_projected_action_uses_its_original_physical_actor
    (actors : Actors) (choices : Choices) (tree : Padded) (event : Occurrence)
    (selected : event ∈ (tree.erase choices).occurrences) (side : Side)
    (action : Action) (observer : Nat)
    (decoded : action? (rows actors choices tree) ⟨position choices tree event, side⟩ = some action)
    (localActor : action.actor = observer) :
    (actors event.origin).1 = observer ∨ (actors event.origin).2 = observer := by
  have located := immutable_projection_lookup_retains_full_message_and_actors
    actors choices tree (position choices tree event) event
    (position_is_its_exact_full_selected_occurrence choices tree event selected)
  cases side with
  | send =>
      by_cases same : event.message.sender = event.message.receiver
      · simp [action?, located, bindingAt, same] at decoded
      · have exactAction :
            some (⟨(actors event.origin).1, event.message.sender, .send⟩ : Action) = some action := by
          simpa [action?, located, bindingAt, same] using decoded
        exact .inl ((congrArg Action.actor (Option.some.inj exactAction)).trans localActor)
  | receive =>
      by_cases same : event.message.sender = event.message.receiver
      · simp [action?, located, bindingAt, same] at decoded
      · have exactAction :
            some (⟨(actors event.origin).2, event.message.receiver, .receive⟩ : Action) = some action := by
          simpa [action?, located, bindingAt, same] using decoded
        exact .inr ((congrArg Action.actor (Option.some.inj exactAction)).trans localActor)
  | «local» =>
      by_cases same : event.message.sender = event.message.receiver
      · have exactAction :
            some (⟨(actors event.origin).1, event.message.sender, .local⟩ : Action) = some action := by
          simpa [action?, located, bindingAt, same] using decoded
        exact .inl ((congrArg Action.actor (Option.some.inj exactAction)).trans localActor)
      · simp [action?, located, bindingAt, same] at decoded

/-- Composition kernel. The two pure structural inputs (`unique` and
    `afterRegion`) are discharged by the separately checked Derives identity
    and located-source boundary lemmas in the final wrapper. Neither input is
    an ownership normalization or a runtime observation. -/
theorem checked_analyses_give_the_old_action_to_exact_incoming_path
    (actors : Actors) (eligible required : Nat → Bool) (choices : Choices)
    (controller observer target : Nat) (different : observer ≠ controller)
    {nullable : Address → Bool} {original active : Source}
    {activeSite : Address} {activeContext : List Stamp} {activeStart : Nat}
    {whole arm : Padded}
    (wholeDerived : Derives nullable original [] [] 0 whole)
    (armDerived : Derives nullable active activeSite activeContext activeStart arm)
    (embedded : SelectedSubtree (arm.erase choices) (whole.erase choices))
    (unique : (whole.erase choices).identities.Nodup)
    (coherent : localCoherenceCheck actors original 0 = true)
    (checks : CheckedAnalyses actors eligible required controller observer nullable original active
      activeSite activeStart)
    (domain : ∀ event, eligible event = true →
      NoOverlappingRollTarget original 0 activeStart (activeStart + active.eventCount) event)
    (afterRegion : ∀ old next, activeStart ≤ old → old < activeStart + active.eventCount →
      next < original.eventCount → eligible next = true → original.before old next = true)
    (targetCheck : (guardedScan actors eligible (fun event => decide (event = target))
      (actors target).1 nullable original [] 0 (fun actor => decide (actor = controller))).valid = true)
    (incoming : Occurrence) (incomingSelected : incoming ∈ (whole.erase choices).occurrences)
    (incomingOrigin : incoming.origin = target) (incomingAllowed : eligible target = true)
    (incomingActor : (actors target).2 = observer) (remote : (actors target).1 ≠ observer)
    (oldEvent : Occurrence) (oldSelected : oldEvent ∈ (arm.erase choices).occurrences)
    (side : Side) (action : Action)
    (decoded : action? (rows actors choices whole) ⟨position choices whole oldEvent, side⟩ = some action)
    (localActor : action.actor = observer) :
    action? (rows actors choices whole) ⟨position choices whole incoming, .receive⟩ =
        some ⟨observer, incoming.message.receiver, .receive⟩ ∧
      Relation.TransGen (SourcePointEdge whole.layout (rows actors choices whole))
        (ActionId.entryPoint ⟨position choices whole oldEvent, side⟩)
        (.committed ⟨position choices whole incoming, .receive⟩) := by
  have oldInWhole := selected_subtree_retains_full_occurrences embedded oldEvent oldSelected
  have involved := a_decoded_projected_action_uses_its_original_physical_actor
    actors choices whole oldEvent oldInWhole side action observer decoded localActor
  obtain ⟨oldFirst, oldLast, returned, oldPosition⟩ :=
    every_selected_observer_action_has_its_actual_controller_return actors choices controller observer
      different armDerived checks.backward oldEvent oldSelected involved
  obtain ⟨newFirst, informed⟩ :=
    a_checked_target_input_has_its_actual_informing_receipt_chain
      actors eligible choices controller observer target wholeDerived targetCheck incoming incomingSelected
      incomingOrigin incomingAllowed incomingActor remote
  have oldFields := chain_endpoints_are_actual _ _ _ returned
  have newFields := chain_endpoints_are_actual _ _ _ informed
  have oldBounds := selected_occurrence_keeps_its_original_source_bounds choices armDerived oldLast oldFields.2.1
  have newBounds := selected_occurrence_keeps_its_original_source_bounds choices wholeDerived newFirst newFields.1
  have newAllowed := the_first_message_of_an_informing_chain_is_eligible informed
  have sourceBefore := afterRegion oldLast.origin newFirst.origin oldBounds.1 oldBounds.2
    (by simpa only [Nat.zero_add] using newBounds.2) newAllowed
  have separated := the_overlap_guard_separates_every_active_occurrence
    (domain newFirst.origin newAllowed) oldBounds
  have returnedWhole := a_queried_selected_arm_keeps_its_actual_return_chain
    embedded actors (fun _ => true) returned
  have boundary := original_order_without_a_shared_roll_orders_every_selected_occurrence
    choices wholeDerived oldLast newFirst
    (selected_subtree_retains_full_occurrences embedded oldLast oldFields.2.1) newFields.1
    (by simpa only [Nat.sub_zero] using sourceBefore) separated
  have positionWhole : (whole.erase choices).Before oldEvent.identity oldFirst.identity ∨ oldFirst = oldEvent :=
    oldPosition.imp (selected_subtree_retains_its_source_order embedded _ _) id
  exact an_old_fixed_image_action_precedes_the_exact_informing_receipt actors choices wholeDerived
    coherent unique (fun _ => true) eligible returnedWhole informed boundary oldInWhole positionWhole
    side action decoded localActor

/-- The other checked analyses retain their all-path guarantees. In
    particular a suffix row outside the propagation domain is still checked
    when required marks it as an observer output. -/
theorem checked_analyses_keep_active_and_suffix_send_receipts
    (actors : Actors) (eligible required : Nat → Bool) (choices : Choices)
    (controller observer : Nat) (different : observer ≠ controller)
    {nullable : Address → Bool} {original active : Source}
    {activeSite : Address} {activeContext : List Stamp} {activeStart : Nat}
    {whole arm : Padded}
    (wholeDerived : Derives nullable original [] [] 0 whole)
    (armDerived : Derives nullable active activeSite activeContext activeStart arm)
    (checks : CheckedAnalyses actors eligible required controller observer nullable original active
      activeSite activeStart) :
    (∀ event ∈ (arm.erase choices).occurrences, (actors event.origin).1 = observer →
      ∃ first last, ReceiptChain (arm.erase choices) actors (fun _ => true)
        controller observer first last ∧ (arm.erase choices).Before last.identity event.identity) ∧
    (∀ event ∈ (whole.erase choices).occurrences, required event.origin = true →
      (actors event.origin).1 = observer →
      ∃ first last, ReceiptChain (whole.erase choices) actors eligible
        controller observer first last ∧ (whole.erase choices).Before last.identity event.identity) := by
  constructor
  · intro event selected sender
    exact active_observer_send_has_an_actual_current_receipt actors choices controller observer different
      armDerived checks.activeForward event selected sender
  · intro event selected needed sender
    exact checked_guarded_source_gives_each_required_output_its_selected_receipt
      actors eligible required choices controller observer different wholeDerived checks.suffix
      event selected needed sender

theorem the_mandatory_end_fact_has_a_real_selected_informing_chain
    (actors : Actors) (eligible required : Nat → Bool) (choices : Choices)
    (controller observer : Nat) (different : observer ≠ controller)
    {nullable : Address → Bool} {original active : Source}
    {activeSite : Address} {activeStart : Nat} {whole : Padded}
    (wholeDerived : Derives nullable original [] [] 0 whole)
    (checks : CheckedAnalyses actors eligible required controller observer nullable original active
      activeSite activeStart) :
    ∃ first last, ReceiptChain (whole.erase choices) actors eligible controller observer first last := by
  let seeds : Marks := fun actor => decide (actor = controller)
  have dominates := every_actual_derivation_preserves_a_checked_leaf_analysis
    (guardedAtom actors eligible required observer)
    (guarded_atom_well_behaved actors eligible required observer) choices wholeDerived seeds
  have known := dominates.1 observer checks.mandatory
  rw [selected_fold_is_its_actual_erasure,
    guarded_expansion_retains_exact_forward_facts] at known
  have reached := (forward_scan_has_actual_receipts actors eligible observer
    (whole.erase choices) seeds).1 observer known
  rcases reached with seeded | ⟨initial, first, last, seeded, chain⟩
  · exact False.elim (different (of_decide_eq_true seeded))
  · have same : initial = controller := of_decide_eq_true seeded
    subst initial
    exact ⟨first, last, chain⟩

#print axioms the_first_message_of_an_informing_chain_is_eligible
#print axioms a_decoded_projected_action_uses_its_original_physical_actor
#print axioms checked_analyses_give_the_old_action_to_exact_incoming_path
#print axioms checked_analyses_keep_active_and_suffix_send_receipts
#print axioms the_mandatory_end_fact_has_a_real_selected_informing_chain

end Hibana.ReceiptComposition
