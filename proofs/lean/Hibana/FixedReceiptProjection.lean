import Hibana.ReceiptIncoming
import Hibana.SelectedReceiptGeometry
import Hibana.OwnershipDescriptor
import Hibana.ReceiptPositionConstructive

set_option autoImplicit false

namespace Hibana.FixedReceiptProjection
open EndpointDelegation NullableExpansion NullableExpansionAdapter ReceiptFrontier

/-- This is the immutable original row's complete message and physical actor
    pair, repeated at each selected occurrence. It does not re-elaborate
    ownership or manufacture a live Endpoint. -/
def bindingAt (actors : Actors) (event : Occurrence) : Binding := {
  message := event.message
  senderActor := (actors event.origin).1
  receiverActor := (actors event.origin).2
}

def rows (actors : Actors) (choices : Choices) (tree : Padded) : List (Nat × Binding) :=
  (selectedRows choices tree 0).map fun (slot, event) => (slot, bindingAt actors event)

theorem every_selected_occurrence_has_its_actual_layout_slot
    (choices : Choices) (tree : Padded) (event : Occurrence)
    (selected : event ∈ (tree.erase choices).occurrences) :
    ∃ slot, (slot, event) ∈ selectedRows choices tree 0 := by
  rw [← selected_rows_are_exactly_semantic_erasure choices tree 0] at selected
  obtain ⟨row, member, same⟩ := List.mem_map.mp selected
  rcases row with ⟨slot, actual⟩
  change actual = event at same
  subst actual
  exact ⟨slot, member⟩

def position (choices : Choices) (tree : Padded) (event : Occurrence) : Nat :=
  ReceiptPositionConstructive.position choices tree event

theorem position_is_its_exact_full_selected_occurrence
    (choices : Choices) (tree : Padded) (event : Occurrence)
    (selected : event ∈ (tree.erase choices).occurrences) :
    (position choices tree event, event) ∈ selectedRows choices tree 0 :=
  ReceiptPositionConstructive.finite_position_has_the_exact_selected_occurrence choices tree event selected

/-- Geometry is proved from actual selectedRows and full unique Instance IDs.
    No supplied order oracle or normalized expanded actor comparison occurs. -/
noncomputable def slots (choices : Choices) (tree : Padded)
    (unique : (tree.erase choices).identities.Nodup) : OccurrenceSlots choices tree where
  position := position choices tree
  present := position_is_its_exact_full_selected_occurrence choices tree
  ordered := fun first last one two before =>
    SelectedReceiptGeometry.actual_semantic_before_is_the_original_padded_slot_order
      choices tree unique _ _ first last
      (position_is_its_exact_full_selected_occurrence choices tree first one)
      (position_is_its_exact_full_selected_occurrence choices tree last two) before

theorem immutable_projection_lookup_retains_full_message_and_actors
    (actors : Actors) (choices : Choices) (tree : Padded)
    (slot : Nat) (event : Occurrence)
    (selected : (slot, event) ∈ selectedRows choices tree 0) :
    (rows actors choices tree).find? (fun row => row.1 == slot) =
      some (slot, bindingAt actors event) := by
  apply a_unique_selected_binding_is_its_actual_lookup
  · simpa only [rows, List.map_map, Function.comp_def] using
      selected_layout_positions_are_unique choices tree 0
  · exact List.mem_map.mpr ⟨(slot, event), selected, rfl⟩

/-- A finite original-row shape check. It is unrelated to live custody. -/
def localCoherenceCheck (actors : Actors) (source : Source) (start : Nat) : Bool :=
  (source.messageEntries start).all fun (event, message) =>
    decide (message.sender = message.receiver → (actors event).1 = (actors event).2)

theorem an_original_local_row_check_holds_for_every_selected_copy
    (actors : Actors) (choices : Choices)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (checked : localCoherenceCheck actors source start = true) :
    ∀ event ∈ (tree.erase choices).occurrences,
      event.message.sender = event.message.receiver →
        (actors event.origin).1 = (actors event.origin).2 := by
  intro event selected
  have original := derived_selected_messages_have_exact_original_origins derived choices event selected
  exact of_decide_eq_true (List.all_eq_true.mp checked (event.origin, event.message) original)

theorem projected_cross_actor_atom_has_the_exact_send_and_receive
    (actors : Actors) (choices : Choices) (tree : Padded)
    (positions : OccurrenceSlots choices tree)
    (coherent : ∀ event ∈ (tree.erase choices).occurrences,
      event.message.sender = event.message.receiver →
        (actors event.origin).1 = (actors event.origin).2)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences)
    (different : (actors event.origin).1 ≠ (actors event.origin).2) :
    action? (rows actors choices tree) ⟨positions.position event, .send⟩ =
        some ⟨(actors event.origin).1, event.message.sender, .send⟩ ∧
      action? (rows actors choices tree) ⟨positions.position event, .receive⟩ =
        some ⟨(actors event.origin).2, event.message.receiver, .receive⟩ ∧
      action? (rows actors choices tree) ⟨positions.position event, .local⟩ = none := by
  have located := immutable_projection_lookup_retains_full_message_and_actors
    actors choices tree (positions.position event) event (positions.present event selected)
  have nonlocal : event.message.sender ≠ event.message.receiver :=
    fun same => different (coherent event selected same)
  simp [action?, located, bindingAt, nonlocal]

theorem selected_receipt_chain_is_a_fixed_image_point_path
    (actors : Actors) (choices : Choices) (tree : Padded)
    (positions : OccurrenceSlots choices tree)
    (coherent : ∀ event ∈ (tree.erase choices).occurrences,
      event.message.sender = event.message.receiver →
        (actors event.origin).1 = (actors event.origin).2)
    (eligible : Nat → Bool) {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain (tree.erase choices) actors eligible initial final first last) :
    Relation.TransGen (SourcePointEdge tree.layout (rows actors choices tree))
      (.accepted (positions.position first)) (.committed ⟨positions.position last, .receive⟩) := by
  induction chain with
  | single present allowed different => exact .single (.deliver _)
  | @tail initial middle first last event prior present allowed different sameActor ordered ih =>
      have previous := chain_endpoints_are_actual _ _ _ prior
      have oldActions := projected_cross_actor_atom_has_the_exact_send_and_receive
        actors choices tree positions coherent last previous.2.1
        (chain_last_is_a_real_cross_actor_receipt _ _ _ prior)
      have newActions := projected_cross_actor_atom_has_the_exact_send_and_receive
        actors choices tree positions coherent event present different
      have connects : (actors last.origin).2 = (actors event.origin).1 :=
        previous.2.2.2.symm.trans sameActor
      have edge := exact_local_source_order_is_a_point_edge tree.layout (rows actors choices tree)
        ⟨positions.position last, .receive⟩ ⟨positions.position event, .send⟩ _ _
        oldActions.2.1 newActions.1 connects
        (positions.ordered last event previous.2.1 present ordered)
      exact .tail (.tail ih edge) (.deliver _)

theorem every_old_action_entry_reaches_its_fixed_image_return
    (actors : Actors) (choices : Choices) (tree : Padded)
    (positions : OccurrenceSlots choices tree)
    (coherent : ∀ event ∈ (tree.erase choices).occurrences,
      event.message.sender = event.message.receiver →
        (actors event.origin).1 = (actors event.origin).2)
    (eligible : Nat → Bool) {observer controller : Nat} {first last event : Occurrence}
    (returned : ReceiptChain (tree.erase choices) actors eligible observer controller first last)
    (selected : event ∈ (tree.erase choices).occurrences)
    (ordered : (tree.erase choices).Before event.identity first.identity ∨ first = event)
    (side : Side) (action : Action)
    (decoded : action? (rows actors choices tree) ⟨positions.position event, side⟩ = some action)
    (localActor : action.actor = observer) :
    Relation.TransGen (SourcePointEdge tree.layout (rows actors choices tree))
      (ActionId.entryPoint ⟨positions.position event, side⟩)
      (.committed ⟨positions.position last, .receive⟩) := by
  have fields := chain_endpoints_are_actual _ _ _ returned
  have firstDifferent := chain_first_is_a_real_cross_actor_receipt _ _ _ returned
  have firstActions := projected_cross_actor_atom_has_the_exact_send_and_receive
    actors choices tree positions coherent first fields.1 firstDifferent
  have returnPoints := selected_receipt_chain_is_a_fixed_image_point_path
    actors choices tree positions coherent eligible returned
  rcases ordered with before | equal
  · have edge := exact_local_source_order_is_a_point_edge tree.layout (rows actors choices tree)
      ⟨positions.position event, side⟩ ⟨positions.position first, .send⟩ _ _ decoded firstActions.1
      (localActor.trans fields.2.2.1) (positions.ordered _ _ selected fields.1 before)
    cases side with
    | send => exact point_paths_compose (.tail (.single (.publish _)) edge) returnPoints
    | receive => exact point_paths_compose (.single edge) returnPoints
    | «local» => exact point_paths_compose (.single edge) returnPoints
  · subst first
    cases side with
    | send => exact returnPoints
    | receive =>
        have same := Option.some.inj (firstActions.2.1.symm.trans decoded)
        have receiverActor : (actors event.origin).2 = observer :=
          (congrArg Action.actor same).trans localActor
        exact False.elim (firstDifferent (fields.2.2.1.symm.trans receiverActor.symm))
    | «local» =>
        rw [firstActions.2.2] at decoded
        contradiction

/-- This final graph corollary contains no expanded ownership normalization,
    actorRowsMatched premise or assumed position/order interface. The remaining
    source-to-image and operational edge correspondence refer to the existing
    immutable rows and ordinary admission/transport, not to this projection. -/
theorem an_old_fixed_image_action_precedes_the_exact_informing_receipt
    (actors : Actors) (choices : Choices)
    {nullable : Address → Bool} {original : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable original site context start tree)
    (checked : localCoherenceCheck actors original start = true)
    (unique : (tree.erase choices).identities.Nodup)
    (oldEligible newEligible : Nat → Bool)
    {observer controller : Nat} {oldFirst oldLast newFirst incoming oldEvent : Occurrence}
    (returned : ReceiptChain (tree.erase choices) actors oldEligible observer controller oldFirst oldLast)
    (informed : ReceiptChain (tree.erase choices) actors newEligible controller observer newFirst incoming)
    (boundary : (tree.erase choices).Before oldLast.identity newFirst.identity)
    (oldSelected : oldEvent ∈ (tree.erase choices).occurrences)
    (oldPosition : (tree.erase choices).Before oldEvent.identity oldFirst.identity ∨ oldFirst = oldEvent)
    (side : Side) (action : Action)
    (decoded : action? (rows actors choices tree) ⟨position choices tree oldEvent, side⟩ = some action)
    (localActor : action.actor = observer) :
    action? (rows actors choices tree) ⟨position choices tree incoming, .receive⟩ =
        some ⟨observer, incoming.message.receiver, .receive⟩ ∧
      Relation.TransGen (SourcePointEdge tree.layout (rows actors choices tree))
        (ActionId.entryPoint ⟨position choices tree oldEvent, side⟩)
        (.committed ⟨position choices tree incoming, .receive⟩) := by
  let positions := slots choices tree unique
  have coherent := an_original_local_row_check_holds_for_every_selected_copy actors choices derived checked
  have oldPoints := every_old_action_entry_reaches_its_fixed_image_return
    actors choices tree positions coherent oldEligible returned oldSelected oldPosition side action decoded localActor
  have newPoints := selected_receipt_chain_is_a_fixed_image_point_path
    actors choices tree positions coherent newEligible informed
  have oldFields := chain_endpoints_are_actual _ _ _ returned
  have newFields := chain_endpoints_are_actual _ _ _ informed
  have oldActions := projected_cross_actor_atom_has_the_exact_send_and_receive
    actors choices tree positions coherent oldLast oldFields.2.1
    (chain_last_is_a_real_cross_actor_receipt _ _ _ returned)
  have newActions := projected_cross_actor_atom_has_the_exact_send_and_receive
    actors choices tree positions coherent newFirst newFields.1
    (chain_first_is_a_real_cross_actor_receipt _ _ _ informed)
  have incomingActions := projected_cross_actor_atom_has_the_exact_send_and_receive
    actors choices tree positions coherent incoming newFields.2.1
    (chain_last_is_a_real_cross_actor_receipt _ _ _ informed)
  have sameActor : (actors oldLast.origin).2 = (actors newFirst.origin).1 :=
    oldFields.2.2.2.symm.trans newFields.2.2.1
  have join := exact_local_source_order_is_a_point_edge tree.layout (rows actors choices tree)
    ⟨positions.position oldLast, .receive⟩ ⟨positions.position newFirst, .send⟩ _ _
    oldActions.2.1 newActions.1 sameActor (positions.ordered _ _ oldFields.2.1 newFields.1 boundary)
  refine ⟨?_, point_paths_compose (.tail oldPoints join) newPoints⟩
  simpa only [← newFields.2.2.2] using incomingActions.2.1

/-- A successful ordinary actor selection for a direct immutable reference
    identifies that actor independently of all branch/visit choices. This
    theorem establishes a row identity only, never custody of its Endpoint. -/
theorem an_admitted_direct_actor_reference_is_its_original_row_actor
    (columns : DecodedProgramColumns) (selected : Nat → Option RouteArm)
    {reference actor : Nat} (direct : reference < 256)
    (admitted : columns.selectedActor? selected reference = some actor) : actor = reference := by
  have fixed := fixed_actor_reference_is_choice_independent columns selected direct
  exact (Option.some.inj (fixed.symm.trans admitted)).symm

#print axioms every_selected_occurrence_has_its_actual_layout_slot
#print axioms position_is_its_exact_full_selected_occurrence
#print axioms immutable_projection_lookup_retains_full_message_and_actors
#print axioms an_original_local_row_check_holds_for_every_selected_copy
#print axioms projected_cross_actor_atom_has_the_exact_send_and_receive
#print axioms selected_receipt_chain_is_a_fixed_image_point_path
#print axioms every_old_action_entry_reaches_its_fixed_image_return
#print axioms an_old_fixed_image_action_precedes_the_exact_informing_receipt
#print axioms an_admitted_direct_actor_reference_is_its_original_row_actor

end Hibana.FixedReceiptProjection
