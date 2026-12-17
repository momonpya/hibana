import Hibana.ReceiptReturns
import Hibana.SourceResourceContinuation

set_option autoImplicit false

namespace Hibana.ReceiptFrontier
open EndpointDelegation NullableExpansion NullableExpansionAdapter NullableExpansionBinding

/- This dependency-light reflection is the generic first part of the already
checked SourceActorProjection27 checker. The concrete selected-source pass
compares full messages and original-image actors before recording bindings. -/
def actorRowsMatched (actors : Actors) : List Occurrence → List (Nat × Binding) → Bool
  | [], [] => true
  | row :: rows, (_, binding) :: bindings =>
      decide (binding.message = row.message) &&
        decide (actors row.origin = (binding.senderActor, binding.receiverActor)) &&
        actorRowsMatched actors rows bindings
  | _, _ => false

inductive ReflectedActors (actors : Actors) : List Occurrence → List (Nat × Binding) → Prop where
  | nil : ReflectedActors actors [] []
  | cons {row : Occurrence} {rows : List Occurrence} {event : Nat}
      {binding : Binding} {bindings : List (Nat × Binding)}
      (message : binding.message = row.message)
      (pair : actors row.origin = (binding.senderActor, binding.receiverActor))
      (rest : ReflectedActors actors rows bindings) :
      ReflectedActors actors (row :: rows) ((event, binding) :: bindings)

theorem complete_actor_comparison_reflects_each_full_selected_message
    (actors : Actors) (rows : List Occurrence) (bindings : List (Nat × Binding))
    (matched : actorRowsMatched actors rows bindings = true) :
    ReflectedActors actors rows bindings := by
  induction rows generalizing bindings with
  | nil =>
      cases bindings with
      | nil => exact .nil
      | cons => simp [actorRowsMatched] at matched
  | cons row rows ih =>
      cases bindings with
      | nil => simp [actorRowsMatched] at matched
      | cons head tail =>
          have both := Bool.and_eq_true_iff.mp matched
          have first := Bool.and_eq_true_iff.mp both.1
          exact .cons (of_decide_eq_true first.1) (of_decide_eq_true first.2) (ih tail both.2)

theorem reflected_and_reindexed_rows_have_the_exact_actor_binding
    (actors : Actors) {rows : List (Nat × Occurrence)}
    {bindings output : List (Nat × Binding)} {compact : Nat}
    (aligned : Aligned rows bindings compact output)
    (reflected : ReflectedActors actors (rows.map Prod.snd) bindings)
    (slot : Nat) (occurrence : Occurrence) (selected : (slot, occurrence) ∈ rows) :
    ∃ binding, (slot, binding) ∈ output ∧ binding.message = occurrence.message ∧
      actors occurrence.origin = (binding.senderActor, binding.receiverActor) := by
  induction aligned with
  | nil => simp at selected
  | @cons headSlot event compact headOccurrence binding rows bindings output index message rest ih =>
      cases reflected with
      | cons same actorsAt remaining =>
          rcases List.mem_cons.mp selected with head | tail
          · cases head
            exact ⟨binding, List.mem_cons_self, same, actorsAt⟩
          · obtain ⟨found, present, same, actorsAt⟩ := ih remaining tail
            exact ⟨found, List.mem_cons_of_mem _ present, same, actorsAt⟩

theorem a_unique_selected_binding_is_its_actual_lookup
    {rows : List (Nat × Binding)} {event : Nat} {binding : Binding}
    (unique : (rows.map Prod.fst).Nodup) (present : (event, binding) ∈ rows) :
    rows.find? (fun row => row.1 == event) = some (event, binding) := by
  induction rows with
  | nil => simp at present
  | cons head tail ih =>
      have fields := List.nodup_cons.mp unique
      rcases List.mem_cons.mp present with same | inside
      · subst head
        have matched : ((event, binding).1 == event) = true :=
          decide_eq_true (Eq.refl event)
        rw [List.find?_cons, matched]
      · have different : head.1 ≠ event := by
          intro same
          apply fields.1
          rw [same]
          exact List.mem_map.mpr ⟨(event, binding), inside, rfl⟩
        have rejected : (head.1 == event) = false := decide_eq_false different
        rw [List.find?_cons, rejected]
        exact ih fields.2 inside

theorem source_elaboration_keeps_one_actor_for_a_logical_local_message
    {source : Source} {resources : List EndpointKey} {owners : OwnerMap}
    {path : List Selection} {start event : Nat} {run : Elaboration} {binding : SymbolicBinding}
    (accepted : elaborate resources owners path source start = some run)
    (member : (event, binding) ∈ run.bindings)
    (sameKey : binding.message.sender = binding.message.receiver) :
    binding.sender = binding.receiver := by
  induction source generalizing owners start run with
  | send message =>
      cases validAt : validMessage message with
      | false => simp [elaborate, validAt] at accepted
      | true =>
          cases payloadAt : message.payload with
          | wire schema | endpoint key =>
              simp only [elaborate, validAt, Bool.not_true, Bool.false_eq_true,
                ite_false, payloadAt] at accepted
              have same := Option.some.inj accepted
              subst run
              have pair := List.mem_singleton.mp member
              cases pair
              exact congrArg owners sameKey
  | seq left right leftIH rightIH =>
      change (elaborate resources owners path left start).bind _ = some run at accepted
      obtain ⟨first, firstAt, remaining⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨second, secondAt, written⟩ := Option.bind_eq_some_iff.mp remaining
      have same := Option.some.inj written
      subst run
      rcases List.mem_append.mp member with leftMember | rightMember
      · exact leftIH firstAt leftMember
      · exact rightIH secondAt rightMember
  | par left right leftIH rightIH =>
      obtain ⟨first, second, firstAt, secondAt, _, rfl⟩ :=
        accepted_parallel_elaboration_has_separated_children accepted
      rcases List.mem_append.mp member with leftMember | rightMember
      · exact leftIH firstAt leftMember
      · exact rightIH secondAt rightMember
  | route resolver left right leftIH rightIH =>
      simp only [elaborate] at accepted
      split at accepted
      next invalid => simp at accepted
      next valid =>
        obtain ⟨arm, armAt, selected⟩ := Option.bind_eq_some_iff.mp accepted
        cases arm with
        | left => exact leftIH selected member
        | right => exact rightIH selected member
  | roll body bodyIH =>
      change (elaborate resources owners path body start).bind _ = some run at accepted
      obtain ⟨inner, innerAt, written⟩ := Option.bind_eq_some_iff.mp accepted
      have same := Option.some.inj written
      subst run
      exact bodyIH innerAt member

theorem instantiated_local_binding_keeps_its_single_actor
    (issuance : List Issuance) (symbolic : SymbolicBinding) (binding : Binding)
    (accepted : instantiateBinding issuance symbolic = some binding)
    (coherent : symbolic.message.sender = symbolic.message.receiver → symbolic.sender = symbolic.receiver) :
    binding.message = symbolic.message ∧
      (binding.message.sender = binding.message.receiver → binding.senderActor = binding.receiverActor) := by
  unfold instantiateBinding at accepted
  obtain ⟨sender, senderAt, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨receiver, receiverAt, written⟩ := Option.bind_eq_some_iff.mp remaining
  cases written
  refine ⟨rfl, ?_⟩
  intro same
  have equal := coherent same
  rw [← equal] at receiverAt
  exact Option.some.inj (senderAt.symm.trans receiverAt)

theorem selected_normalization_keeps_local_actor_identity
    (original : Source) (issuance : List Issuance) (selected : Option Source)
    (normal : Normalization) (path : NormalizedPath)
    (accepted : normalizeSelected original issuance selected = some normal)
    (chosen : path ∈ normal.paths) {event : Nat} {binding : Binding}
    (present : (event, binding) ∈ path.bindings)
    (sameKey : binding.message.sender = binding.message.receiver) :
    binding.senderActor = binding.receiverActor := by
  cases selected with
  | none =>
      cases accepted
      have same := List.mem_singleton.mp chosen
      subst path
      simp at present
  | some source =>
      unfold normalizeSelected at accepted
      obtain ⟨run, runAt, remaining⟩ := Option.bind_eq_some_iff.mp accepted
      split at remaining
      · contradiction
      · obtain ⟨bindings, mapped, written⟩ := Option.bind_eq_some_iff.mp remaining
        cases written
        have pathAt := List.mem_singleton.mp chosen
        subst path
        obtain ⟨input, member, bound⟩ := successful_option_mapM_has_input mapped (event, binding) present
        rcases input with ⟨position, symbolic⟩
        obtain ⟨concrete, instantiated, pairAt⟩ := Option.bind_eq_some_iff.mp bound
        cases pairAt
        have coherent := fun same => source_elaboration_keeps_one_actor_for_a_logical_local_message runAt member same
        exact (instantiated_local_binding_keeps_its_single_actor issuance symbolic binding instantiated coherent).2 sameKey

theorem indexed_normalization_keeps_local_actor_identity
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree)
    {event : Nat} {binding : Binding} (present : (event, binding) ∈ indexed.bindings)
    (sameKey : binding.message.sender = binding.message.receiver) :
    binding.senderActor = binding.receiverActor := by
  have fields := indexed_path_preserves_normalized_physical_actors_and_payloads indexed
  have member : binding ∈ indexed.path.bindings.map Prod.snd := by
    rw [← fields]
    exact List.mem_map.mpr ⟨(event, binding), present, rfl⟩
  obtain ⟨row, rowAt, same⟩ := List.mem_map.mp member
  rcases row with ⟨position, actual⟩
  change actual = binding at same
  subst actual
  exact selected_normalization_keeps_local_actor_identity original
    indexed.certificate.originalNormalization.issuance (tree.selectedSource? choices)
    indexed.certificate.selectedNormalization indexed.path indexed.certificate.selectedAccepted
    indexed.selectedPath rowAt sameKey

/-- The imported accepted ownership normalization supplies the Binding list;
    the complete existing actor comparison supplies the immutable-image link. -/
theorem checked_indexed_occurrence_has_its_exact_binding_lookup
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (actors : Actors)
    (matched : actorRowsMatched actors (tree.erase choices).occurrences indexed.path.bindings = true)
    (slot : Nat) (occurrence : Occurrence)
    (selected : (slot, occurrence) ∈ selectedRows choices tree 0) :
    ∃ binding, indexed.bindings.find? (fun row => row.1 == slot) = some (slot, binding) ∧
      binding.message = occurrence.message ∧
      actors occurrence.origin = (binding.senderActor, binding.receiverActor) ∧
      (binding.message.sender = binding.message.receiver → binding.senderActor = binding.receiverActor) := by
  have alignment := checked_reindex_is_exact_alignment _ _ _ _ indexed.checked
  have reflection := complete_actor_comparison_reflects_each_full_selected_message
    actors (tree.erase choices).occurrences indexed.path.bindings matched
  rw [← selected_rows_are_exactly_semantic_erasure choices tree 0] at reflection
  obtain ⟨binding, member, message, pair⟩ := reflected_and_reindexed_rows_have_the_exact_actor_binding
    actors alignment reflection slot occurrence selected
  have sameSlots := (alignment_preserves_all_original_binding_fields_and_exact_slots alignment).1
  have unique : (indexed.bindings.map Prod.fst).Nodup := by
    rw [sameSlots]
    exact selected_layout_positions_are_unique choices tree 0
  exact ⟨binding, a_unique_selected_binding_is_its_actual_lookup unique member, message, pair,
    indexed_normalization_keeps_local_actor_identity indexed member⟩

#print axioms complete_actor_comparison_reflects_each_full_selected_message
#print axioms reflected_and_reindexed_rows_have_the_exact_actor_binding
#print axioms a_unique_selected_binding_is_its_actual_lookup
#print axioms source_elaboration_keeps_one_actor_for_a_logical_local_message
#print axioms instantiated_local_binding_keeps_its_single_actor
#print axioms selected_normalization_keeps_local_actor_identity
#print axioms indexed_normalization_keeps_local_actor_identity
#print axioms checked_indexed_occurrence_has_its_exact_binding_lookup

end Hibana.ReceiptFrontier
