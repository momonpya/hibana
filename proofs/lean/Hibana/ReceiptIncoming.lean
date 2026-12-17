import Hibana.GuardedFrontier
import Hibana.ReceiptPoints

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion NullableExpansionAdapter NullableExpansionBinding

/-- A structural selected subtree has no fabricated occurrence or order.
    It can name one actual queried arm in a selected original derivation. -/
inductive SelectedSubtree : Expansion → Expansion → Prop where
  | here (tree : Expansion) : SelectedSubtree tree tree
  | seqLeft {child left right} (inside : SelectedSubtree child left) :
      SelectedSubtree child (.seq left right)
  | seqRight {child left right} (inside : SelectedSubtree child right) :
      SelectedSubtree child (.seq left right)
  | parLeft {child left right} (inside : SelectedSubtree child left) :
      SelectedSubtree child (.par left right)
  | parRight {child left right} (inside : SelectedSubtree child right) :
      SelectedSubtree child (.par left right)

theorem selected_subtree_retains_full_occurrences {child whole : Expansion}
    (inside : SelectedSubtree child whole) (event : Occurrence)
    (present : event ∈ child.occurrences) : event ∈ whole.occurrences := by
  induction inside with
  | here => exact present
  | seqLeft prior ih | parLeft prior ih => exact List.mem_append_left _ ih
  | seqRight prior ih | parRight prior ih => exact List.mem_append_right _ ih

theorem selected_subtree_retains_its_source_order {child whole : Expansion}
    (inside : SelectedSubtree child whole) (first last : Instance)
    (ordered : child.Before first last) : whole.Before first last := by
  induction inside with
  | here => exact ordered
  | seqLeft prior ih | parLeft prior ih => exact .inl ih
  | seqRight prior ih => exact .inr (.inl ih)
  | parRight prior ih => exact .inr ih

theorem a_queried_selected_arm_keeps_its_actual_return_chain
    {child whole : Expansion} (inside : SelectedSubtree child whole)
    (actors : Actors) (eligible : Nat → Bool) {observer controller : Nat}
    {first last : Occurrence}
    (chain : ReceiptChain child actors eligible observer controller first last) :
    ReceiptChain whole actors eligible observer controller first last :=
  chain_lifts child whole actors eligible (selected_subtree_retains_full_occurrences inside)
    (selected_subtree_retains_its_source_order inside) chain

/-- The runtime target probe is the singleton-required forward check: only
    this original row's sender is tested, before its receipt bit is inserted.
    Every selected copy of that row therefore has the actual informing chain.
    A source-controller send is the direct one-message case. -/
theorem a_checked_target_input_has_its_actual_informing_receipt_chain
    (actors : Actors) (eligible : Nat → Bool) (choices : Choices)
    (controller observer target : Nat)
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (checked : (guardedScan actors eligible (fun event => decide (event = target))
      (actors target).1 nullable source site start (fun actor => decide (actor = controller))).valid = true)
    (event : Occurrence) (selected : event ∈ (tree.erase choices).occurrences)
    (origin : event.origin = target) (allowed : eligible target = true)
    (receiver : (actors target).2 = observer) (remote : (actors target).1 ≠ observer) :
    ∃ first, ReceiptChain (tree.erase choices) actors eligible controller observer first event := by
  have different : (actors event.origin).1 ≠ (actors event.origin).2 := by
    simpa only [origin, receiver] using remote
  by_cases direct : (actors target).1 = controller
  · have chain := ReceiptChain.single (actors := actors) selected (by simpa only [origin] using allowed) different
    rw [origin, direct, receiver] at chain
    exact ⟨event, chain⟩
  · obtain ⟨first, last, earlier, before⟩ :=
      checked_guarded_source_gives_each_required_output_its_selected_receipt
        actors eligible (fun event => decide (event = target)) choices controller (actors target).1 direct
        derived checked event selected (by simp [origin]) (by simp only [origin])
    have chain := ReceiptChain.tail earlier selected (by simpa only [origin] using allowed) different
      (by simp only [origin]) before
    rw [origin, receiver] at chain
    exact ⟨first, chain⟩

theorem the_checked_current_incoming_is_the_last_actual_received_source_point
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slots : OccurrenceSlots choices tree) (eligible : Nat → Bool)
    {controller observer : Nat} {first incoming : Occurrence}
    (chain : ReceiptChain (tree.erase choices) actors eligible controller observer first incoming) :
    action? indexed.bindings ⟨slots.position incoming, .receive⟩ =
      some ⟨observer, incoming.message.receiver, .receive⟩ ∧
    Relation.TransGen (SourcePointEdge tree.layout indexed.bindings)
      (.accepted (slots.position first)) (.committed ⟨slots.position incoming, .receive⟩) := by
  have fields := chain_endpoints_are_actual _ _ _ chain
  have actions := a_selected_cross_actor_chain_atom_has_its_actual_wire_actions
    indexed actors matched slots incoming fields.2.1 (chain_last_is_a_real_cross_actor_receipt _ _ _ chain)
  refine ⟨?_, actual_selected_receipt_chain_is_a_source_point_path indexed actors matched slots eligible chain⟩
  simpa only [← fields.2.2.2] using actions.2.1

#print axioms selected_subtree_retains_full_occurrences
#print axioms selected_subtree_retains_its_source_order
#print axioms a_queried_selected_arm_keeps_its_actual_return_chain
#print axioms a_checked_target_input_has_its_actual_informing_receipt_chain
#print axioms the_checked_current_incoming_is_the_last_actual_received_source_point

end Hibana.ReceiptFrontier
