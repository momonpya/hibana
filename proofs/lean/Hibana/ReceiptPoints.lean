import Hibana.ReceiptBindings

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion NullableExpansionAdapter NullableExpansionBinding

/-- Pure position correspondence. The geometry lemma supplies ordered from
    exact selectedRows and unique Instance identities; it grants no actor fact. -/
structure OccurrenceSlots (choices : Choices) (tree : Padded) where
  position : Occurrence → Nat
  present : ∀ event, event ∈ (tree.erase choices).occurrences →
    (position event, event) ∈ selectedRows choices tree 0
  ordered : ∀ first last, first ∈ (tree.erase choices).occurrences →
    last ∈ (tree.erase choices).occurrences →
    (tree.erase choices).Before first.identity last.identity →
    tree.layout.before (position first) (position last) = true

theorem chain_last_is_a_real_cross_actor_receipt (tree : Expansion) (actors : Actors)
    (eligible : Nat → Bool) {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain tree actors eligible initial final first last) :
    (actors last.origin).1 ≠ (actors last.origin).2 := by
  cases chain with
  | single present allowed different => exact different
  | tail prior present allowed different sameActor ordered => exact different

/-- A physical-self identity was removed by the chain extraction. Actual
    ownership normalization now proves each remaining atom is a wire, with
    both exact logical endpoints, full message and physical actor columns. -/
theorem a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (event : Occurrence)
    (selected : event ∈ (tree.erase choices).occurrences)
    (different : (actors event.origin).1 ≠ (actors event.origin).2) :
    action? indexed.bindings ⟨slots.position event, .send⟩ =
        some ⟨(actors event.origin).1, event.message.sender, .send⟩ ∧
      action? indexed.bindings ⟨slots.position event, .receive⟩ =
        some ⟨(actors event.origin).2, event.message.receiver, .receive⟩ ∧
      action? indexed.bindings ⟨slots.position event, .local⟩ = none := by
  obtain ⟨binding, located, message, pair, coherent⟩ :=
    checked_indexed_occurrence_has_its_exact_binding_lookup indexed actors matched
      (slots.position event) event (slots.present event selected)
  have senderAt : (actors event.origin).1 = binding.senderActor := congrArg Prod.fst pair
  have receiverAt : (actors event.origin).2 = binding.receiverActor := congrArg Prod.snd pair
  have nonlocal : event.message.sender ≠ event.message.receiver := by
    intro same
    have sameBinding : binding.message.sender = binding.message.receiver := by simpa [message] using same
    have sameActor := coherent sameBinding
    exact different (senderAt.trans (sameActor.trans receiverAt.symm))
  simp [action?, located, message, nonlocal]
  exact ⟨senderAt.symm, receiverAt.symm⟩

theorem exact_local_source_order_is_a_point_edge
    (source : Source) (bindings : List (Nat × Binding))
    (first last : ActionId) (one two : Action)
    (firstAt : action? bindings first = some one)
    (lastAt : action? bindings last = some two)
    (sameActor : one.actor = two.actor)
    (ordered : source.before first.event last.event = true) :
    SourcePointEdge source bindings (.committed first) last.entryPoint := by
  have increases := source_order_strictly_increases_event ordered
  have actors : (one.actor == two.actor) = true := decide_eq_true sameActor
  have events : (first.event == last.event) = false :=
    decide_eq_false (Nat.ne_of_lt increases)
  apply SourcePointEdge.ordered
  unfold precedes
  rw [firstAt, lastAt]
  change (one.actor == two.actor &&
    (if first.event == last.event then first.side == Side.send && last.side == Side.receive
      else source.before first.event last.event)) = true
  rw [actors, events]
  exact ordered

theorem actual_selected_receipt_chain_is_a_source_point_path
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (eligible : Nat → Bool)
    {initial final : Nat} {first last : Occurrence}
    (chain : ReceiptChain (tree.erase choices) actors eligible initial final first last) :
    Relation.TransGen (SourcePointEdge tree.layout indexed.bindings)
      (.accepted (slots.position first)) (.committed ⟨slots.position last, .receive⟩) := by
  induction chain with
  | single present allowed different => exact .single (.deliver _)
  | @tail initial middle first last event prior present allowed different sameActor ordered ih =>
      have previous := chain_endpoints_are_actual _ _ _ prior
      have oldDifferent := chain_last_is_a_real_cross_actor_receipt _ _ _ prior
      have oldActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
        indexed actors matched slots last previous.2.1 oldDifferent
      have newActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
        indexed actors matched slots event present different
      have connects : (actors last.origin).2 = (actors event.origin).1 := previous.2.2.2.symm.trans sameActor
      have localEdge := exact_local_source_order_is_a_point_edge tree.layout indexed.bindings
        ⟨slots.position last, .receive⟩ ⟨slots.position event, .send⟩ _ _
        oldActions.2.1 newActions.1 connects (slots.ordered last event previous.2.1 present ordered)
      exact .tail (.tail ih localEdge) (.deliver _)

theorem point_paths_compose {source : Source} {bindings : List (Nat × Binding)}
    {first middle last : SourcePoint}
    (one : Relation.TransGen (SourcePointEdge source bindings) first middle)
    (two : Relation.TransGen (SourcePointEdge source bindings) middle last) :
    Relation.TransGen (SourcePointEdge source bindings) first last := by
  induction two with
  | single edge => exact .tail one edge
  | tail prior edge ih => exact .tail ih edge

/-- The branch-dependent return and future relay meet at an actual committed
    controller receipt and a later actual controller send. No synthetic
    controller event or sender-publication-to-remote-receive edge is added. -/
theorem actual_return_and_informing_chains_compose
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (oldEligible newEligible : Nat → Bool)
    {observer controller : Nat} {oldFirst oldLast newFirst newLast : Occurrence}
    (returned : ReceiptChain (tree.erase choices) actors oldEligible observer controller oldFirst oldLast)
    (informed : ReceiptChain (tree.erase choices) actors newEligible controller observer newFirst newLast)
    (boundary : (tree.erase choices).Before oldLast.identity newFirst.identity) :
    Relation.TransGen (SourcePointEdge tree.layout indexed.bindings)
      (.accepted (slots.position oldFirst)) (.committed ⟨slots.position newLast, .receive⟩) := by
  have oldPoints := actual_selected_receipt_chain_is_a_source_point_path indexed actors matched slots oldEligible returned
  have newPoints := actual_selected_receipt_chain_is_a_source_point_path indexed actors matched slots newEligible informed
  have oldFields := chain_endpoints_are_actual _ _ _ returned
  have newFields := chain_endpoints_are_actual _ _ _ informed
  have oldActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots oldLast oldFields.2.1 (chain_last_is_a_real_cross_actor_receipt _ _ _ returned)
  have newActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots newFirst newFields.1 (chain_first_is_a_real_cross_actor_receipt _ _ _ informed)
  have sameActor : (actors oldLast.origin).2 = (actors newFirst.origin).1 :=
    oldFields.2.2.2.symm.trans newFields.2.2.1
  have join := exact_local_source_order_is_a_point_edge tree.layout indexed.bindings
    ⟨slots.position oldLast, .receive⟩ ⟨slots.position newFirst, .send⟩ _ _
    oldActions.2.1 newActions.1 sameActor (slots.ordered _ _ oldFields.2.1 newFields.1 boundary)
  exact point_paths_compose (.tail oldPoints join) newPoints

theorem a_receipt_chain_before_an_actual_observer_output_is_its_committed_predecessor
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (eligible : Nat → Bool)
    {controller observer : Nat} {first last output : Occurrence}
    (chain : ReceiptChain (tree.erase choices) actors eligible controller observer first last)
    (outputSelected : output ∈ (tree.erase choices).occurrences)
    (ordered : (tree.erase choices).Before last.identity output.identity)
    (side : Side) (action : Action)
    (decoded : action? indexed.bindings ⟨slots.position output, side⟩ = some action)
    (localActor : action.actor = observer) :
    ∃ receipt : Action,
      action? indexed.bindings ⟨slots.position last, .receive⟩ = some receipt ∧
      receipt.actor = observer ∧
      SourcePointEdge tree.layout indexed.bindings
        (.committed ⟨slots.position last, .receive⟩) (ActionId.entryPoint ⟨slots.position output, side⟩) := by
  have fields := chain_endpoints_are_actual _ _ _ chain
  have actual := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots last fields.2.1 (chain_last_is_a_real_cross_actor_receipt _ _ _ chain)
  refine ⟨_, actual.2.1, fields.2.2.2.symm, ?_⟩
  exact exact_local_source_order_is_a_point_edge tree.layout indexed.bindings
    ⟨slots.position last, .receive⟩ ⟨slots.position output, side⟩ _ _ actual.2.1 decoded
    (fields.2.2.2.symm.trans localActor.symm) (slots.ordered _ _ fields.2.1 outputSelected ordered)

/-- If an old action is the acknowledgement itself, only its send-acceptance
    point is required. Earlier local actions use their actual committed edge.
    A receive/local action cannot be mistaken for the same outgoing wire. -/
theorem every_actual_observer_action_entry_reaches_its_return_receipt
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (eligible : Nat → Bool)
    {observer controller : Nat} {first last event : Occurrence}
    (returned : ReceiptChain (tree.erase choices) actors eligible observer controller first last)
    (selected : event ∈ (tree.erase choices).occurrences)
    (position : (tree.erase choices).Before event.identity first.identity ∨ first = event)
    (side : Side) (action : Action)
    (decoded : action? indexed.bindings ⟨slots.position event, side⟩ = some action)
    (localActor : action.actor = observer) :
    Relation.TransGen (SourcePointEdge tree.layout indexed.bindings)
      (ActionId.entryPoint ⟨slots.position event, side⟩)
      (.committed ⟨slots.position last, .receive⟩) := by
  have fields := chain_endpoints_are_actual _ _ _ returned
  have firstDifferent := chain_first_is_a_real_cross_actor_receipt _ _ _ returned
  have firstActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots first fields.1 firstDifferent
  have returnPoints := actual_selected_receipt_chain_is_a_source_point_path
    indexed actors matched slots eligible returned
  rcases position with before | equal
  · have edge := exact_local_source_order_is_a_point_edge tree.layout indexed.bindings
      ⟨slots.position event, side⟩ ⟨slots.position first, .send⟩ _ _ decoded firstActions.1
      (localActor.trans fields.2.2.1) (slots.ordered _ _ selected fields.1 before)
    cases side with
    | send => exact point_paths_compose (.tail (.single (.publish _)) edge) returnPoints
    | receive => exact point_paths_compose (.single edge) returnPoints
    | «local» => exact point_paths_compose (.single edge) returnPoints
  · subst first
    cases side with
    | send => exact returnPoints
    | receive =>
        have same := Option.some.inj (firstActions.2.1.symm.trans decoded)
        have receiverActor : (actors event.origin).2 = observer := (congrArg Action.actor same).trans localActor
        exact False.elim (firstDifferent (fields.2.2.1.symm.trans receiverActor.symm))
    | «local» =>
        rw [firstActions.2.2] at decoded
        contradiction

theorem an_old_observer_entry_precedes_the_real_informing_receipt
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (oldEligible newEligible : Nat → Bool)
    {observer controller : Nat} {oldFirst oldLast newFirst newLast oldEvent : Occurrence}
    (returned : ReceiptChain (tree.erase choices) actors oldEligible observer controller oldFirst oldLast)
    (informed : ReceiptChain (tree.erase choices) actors newEligible controller observer newFirst newLast)
    (boundary : (tree.erase choices).Before oldLast.identity newFirst.identity)
    (oldSelected : oldEvent ∈ (tree.erase choices).occurrences)
    (oldPosition : (tree.erase choices).Before oldEvent.identity oldFirst.identity ∨ oldFirst = oldEvent)
    (side : Side) (action : Action)
    (decoded : action? indexed.bindings ⟨slots.position oldEvent, side⟩ = some action)
    (localActor : action.actor = observer) :
    Relation.TransGen (SourcePointEdge tree.layout indexed.bindings)
      (ActionId.entryPoint ⟨slots.position oldEvent, side⟩)
      (.committed ⟨slots.position newLast, .receive⟩) := by
  have oldPoints := every_actual_observer_action_entry_reaches_its_return_receipt
    indexed actors matched slots oldEligible returned oldSelected oldPosition side action decoded localActor
  have newPoints := actual_selected_receipt_chain_is_a_source_point_path
    indexed actors matched slots newEligible informed
  have oldFields := chain_endpoints_are_actual _ _ _ returned
  have newFields := chain_endpoints_are_actual _ _ _ informed
  have oldActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots oldLast oldFields.2.1 (chain_last_is_a_real_cross_actor_receipt _ _ _ returned)
  have newActions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots newFirst newFields.1 (chain_first_is_a_real_cross_actor_receipt _ _ _ informed)
  have sameActor : (actors oldLast.origin).2 = (actors newFirst.origin).1 :=
    oldFields.2.2.2.symm.trans newFields.2.2.1
  have join := exact_local_source_order_is_a_point_edge tree.layout indexed.bindings
    ⟨slots.position oldLast, .receive⟩ ⟨slots.position newFirst, .send⟩ _ _
    oldActions.2.1 newActions.1 sameActor (slots.ordered _ _ oldFields.2.1 newFields.1 boundary)
  exact point_paths_compose (.tail oldPoints join) newPoints

theorem closed_actual_source_points_retain_every_causal_predecessor
    {source : Source} {bindings : List (Nat × Binding)} (observed : SourcePoint → Prop)
    (closed : ∀ first last, SourcePointEdge source bindings first last → observed last → observed first)
    {first last : SourcePoint} (path : Relation.TransGen (SourcePointEdge source bindings) first last)
    (seen : observed last) : observed first := by
  induction path with
  | single edge => exact closed _ _ edge seen
  | tail prior edge ih => exact ih (closed _ _ edge seen)

#print axioms chain_last_is_a_real_cross_actor_receipt
#print axioms a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
#print axioms exact_local_source_order_is_a_point_edge
#print axioms actual_selected_receipt_chain_is_a_source_point_path
#print axioms point_paths_compose
#print axioms actual_return_and_informing_chains_compose
#print axioms a_receipt_chain_before_an_actual_observer_output_is_its_committed_predecessor
#print axioms every_actual_observer_action_entry_reaches_its_return_receipt
#print axioms an_old_observer_entry_precedes_the_real_informing_receipt
#print axioms closed_actual_source_points_retain_every_causal_predecessor

end Hibana.ReceiptFrontier
