import Hibana.NullableExpansionWeave
import Hibana.NullableRetainedContext
import Hibana.NullableTerminalCut

set_option autoImplicit false

namespace Hibana.NullableTerminalVisit
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullableExpansionBinding NullableExpansionWeave
open NullableEntryCut NullableTransferCut NullableZeroCut NullableHardOrigins NullableTerminalCut

/- Exact noncontiguous VisitKey domains reuse TerminalCut on unchanged
   normalized bindings and unchanged actual layout slots. Source-word hard
   closure remains a separate checked premise; source_before alone does not
   supply it. This module does not infer a zero cut from an empty domain. -/

def visitTag (key : VisitKey) : NullableEntryCut.Instance :=
  ⟨key.scope.site, (key.scope.site, key.ordinal) ::
    key.scope.enclosing.map (fun stamp => (stamp.site, stamp.visit))⟩

def visitEnvelope (key : VisitKey) (tree : Padded) : Body :=
  ⟨visitTag key, 0, tree.layout.eventCount⟩

def visitBindings (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) : List (Nat × Binding) :=
  bodyRows bindings (visitDomainBool key choices tree)

theorem visit_binding_membership_is_exact
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (row : Nat × Binding) :
    row ∈ visitBindings key choices tree bindings ↔
      row ∈ bindings ∧ visitDomainBool key choices tree row.1 = true := by
  simp [visitBindings, bodyRows]

theorem an_exact_visit_slot_stays_inside_its_positive_layout
    {key : VisitKey} {choices : Choices} {tree : Padded} {event : Nat}
    (inside : visitDomainBool key choices tree event = true) :
    event < tree.layout.eventCount := by
  obtain ⟨occurrence, selected, _⟩ :=
    (checked_visit_domain_is_exact_selected_membership key choices tree event).mp inside
  have bounded := selected_rows_stay_in_positive_layout choices tree 0
    (event, occurrence) selected
  simpa using bounded.2

theorem the_terminal_catalogue_contains_every_exact_visit_binding
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) :
    originalRows (visitBindings key choices tree bindings) (visitEnvelope key tree) =
      visitBindings key choices tree bindings := by
  apply List.filter_eq_self.mpr
  intro row present
  have domain := (visit_binding_membership_is_exact key choices tree bindings row).mp present
  have bounded := an_exact_visit_slot_stays_inside_its_positive_layout domain.2
  simp [originalBodyDomain, visitEnvelope, bounded]

theorem filtering_a_visit_preserves_the_exact_binding_lookup
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (event : Nat)
    (inside : visitDomainBool key choices tree event = true) :
    (visitBindings key choices tree bindings).find? (fun row => row.1 == event) =
      bindings.find? (fun row => row.1 == event) := by
  unfold visitBindings bodyRows
  induction bindings with
  | nil => rfl
  | cons row rest ih =>
      cases matched : (row.1 == event) with
      | false =>
          cases retained : visitDomainBool key choices tree row.1 with
          | false =>
              simp only [List.filter_cons, retained, Bool.false_eq_true, ite_false,
                List.find?_cons, matched]
              exact ih
          | true =>
              simp only [List.filter_cons, retained, ite_true,
                List.find?_cons, matched]
              exact ih
      | true =>
          have same : row.1 = event := of_decide_eq_true matched
          have retained : visitDomainBool key choices tree row.1 = true := by
            rw [same]
            exact inside
          simp only [List.filter_cons, retained, ite_true, List.find?_cons, matched]

theorem no_outside_binding_can_appear_in_a_visit_lookup
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (event : Nat)
    (outside : visitDomainBool key choices tree event = false) :
    (visitBindings key choices tree bindings).find? (fun row => row.1 == event) = none := by
  apply List.find?_eq_none.mpr
  intro row present matched
  have domain := (visit_binding_membership_is_exact key choices tree bindings row).mp present
  have same : row.1 = event := by simpa using matched
  rw [same, outside] at domain
  cases domain.2

theorem every_inside_action_keeps_its_actual_actor_carrier_and_side
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (action : ActionId)
    (inside : visitDomainBool key choices tree action.event = true) :
    action? (visitBindings key choices tree bindings) action = action? bindings action := by
  unfold action?
  rw [filtering_a_visit_preserves_the_exact_binding_lookup _ _ _ _ _ inside]

theorem every_inside_point_keeps_its_actual_physical_actor
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (point : Point)
    (inside : visitDomainBool key choices tree point.event = true) :
    actor? (visitBindings key choices tree bindings) point = actor? bindings point := by
  cases point with
  | accepted event =>
      simp only [actor?]
      rw [every_inside_action_keeps_its_actual_actor_carrier_and_side _ _ _ _ _ inside]
  | committed action =>
      simp only [actor?]
      rw [every_inside_action_keeps_its_actual_actor_carrier_and_side _ _ _ _ _ inside]

theorem an_outside_point_has_no_action_in_this_visit
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (point : Point)
    (outside : visitDomainBool key choices tree point.event = false) :
    actor? (visitBindings key choices tree bindings) point = none := by
  cases point with
  | accepted event =>
      simp only [actor?, action?]
      rw [no_outside_binding_can_appear_in_a_visit_lookup key choices tree bindings event outside]
      rfl
  | committed action =>
      simp only [actor?, action?]
      rw [no_outside_binding_can_appear_in_a_visit_lookup key choices tree bindings action.event outside]
      rfl

theorem the_envelope_does_not_fill_gaps_in_the_visit_domain
    (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (point : Point) :
    (visitEnvelope key tree).contains (visitBindings key choices tree bindings) point =
      (visitDomainBool key choices tree point.event && (actor? bindings point).isSome) := by
  cases domain : visitDomainBool key choices tree point.event with
  | false =>
      have absent := an_outside_point_has_no_action_in_this_visit
        key choices tree bindings point domain
      simp [Body.contains, absent]
  | true =>
      have same := every_inside_point_keeps_its_actual_physical_actor
        key choices tree bindings point domain
      have bounded := an_exact_visit_slot_stays_inside_its_positive_layout domain
      simp [Body.contains, visitEnvelope, same, bounded]

theorem indexed_visit_rows_retain_their_original_selected_binding
    {nullable : Address → Bool} {original : Source} {choices : Choices} {tree : Padded}
    (indexed : IndexedPath nullable original choices tree) (key : VisitKey) (event : Nat)
    (inside : visitDomainBool key choices tree event = true) :
    key ∈ selectedVisitKeys choices tree ∧
      ∃ occurrence binding, (event, occurrence) ∈ selectedRows choices tree 0 ∧
        (event, binding) ∈ visitBindings key choices tree indexed.bindings ∧
        key.contains occurrence = true ∧ binding.message = occurrence.message := by
  obtain ⟨actual, occurrence, binding, selected, bound, member, same⟩ :=
    indexed_visit_domain_is_complete_and_bound_to_real_source_invocation indexed key event inside
  exact ⟨actual, occurrence, binding, selected,
    (visit_binding_membership_is_exact _ _ _ _ _).mpr ⟨bound, inside⟩, member, same⟩

theorem a_woven_visit_row_keeps_full_context_and_original_normalized_binding
    {nullable : Address → Bool} {original : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable original choices oldTree newTree)
    (key : VisitKey) (event : Nat)
    (inside : visitDomainBool key choices newTree event = true) :
    key ∈ selectedVisitKeys choices oldTree ∧
      ∃ occurrence binding, (event, occurrence) ∈ selectedRows choices newTree 0 ∧
        (event, binding) ∈ visitBindings key choices newTree image.bindings ∧
        (image.mapping.original event, binding) ∈ image.indexed.bindings ∧
        key.contains occurrence = true ∧ binding.message = occurrence.message ∧
        (occurrence.origin, occurrence.message) ∈ original.messageEntries 0 := by
  obtain ⟨occurrence, selected, member⟩ :=
    (checked_visit_domain_is_exact_selected_membership key choices newTree event).mp inside
  obtain ⟨binding, bound, same⟩ := every_selected_row_has_its_exact_normalized_binding
    (checked_reindex_is_exact_alignment _ _ _ _ image.bindingsIndexed) event occurrence selected
  exact ⟨weave_visit_membership_still_names_the_original_actual_invocation image selected member,
    occurrence, binding, selected,
    (visit_binding_membership_is_exact _ _ _ _ _).mpr ⟨bound, inside⟩,
    every_new_row_has_the_same_old_value image.bindingsChecked bound, member, same,
    a_checked_weave_keeps_every_selected_origin_and_message image selected⟩

/-- The actual finite layout supplies order. Its checked hard-path closure is
separate: a source_before edge which the original resumption rules discharge
must never be used merely because both points share a parent VisitKey. -/
def visitReceipts (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (owner : Nat)
    (witnesses : List (Nat × FinishWitness)) (visible : Point → Bool) : Bool :=
  terminalReceipts tree.layout (fun _ => false)
    (visitBindings key choices tree bindings) (visitEnvelope key tree)
    owner witnesses visible

theorem every_noncontiguous_visit_receipt_has_the_same_actual_sink
    {key : VisitKey} {choices : Choices} {tree : Padded}
    {bindings : List (Nat × Binding)} {owner : Nat}
    {witnesses : List (Nat × FinishWitness)} {visible : Point → Bool}
    (checked : visitReceipts key choices tree bindings owner witnesses visible = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : visitDomainBool key choices tree row.1 = true) :
    ∃ witness, finishFor witnesses row.1 = some witness ∧
      witness.identity = visitTag key ∧
      actor? (visitBindings key choices tree bindings) (.committed witness.sink) = some owner ∧
      hardPath tree.layout (fun _ => false) (visitBindings key choices tree bindings)
        (visitEnvelope key tree) (.committed witness.sink) (receivePoint row) witness.rest = true ∧
      visible (.committed witness.sink) = true := by
  have bounded := an_exact_visit_slot_stays_inside_its_positive_layout inside
  exact a_checked_terminal_catalogue_supplies_an_actual_owner_commit checked
    ((visit_binding_membership_is_exact _ _ _ _ _).mpr ⟨present, inside⟩)
    (by simp [originalBodyDomain, visitEnvelope, bounded])

theorem actual_hard_path_closure_and_receipts_close_every_exact_visit_message
    {key : VisitKey} {choices : Choices} {tree : Padded}
    {bindings : List (Nat × Binding)} {owner : Nat}
    {witnesses : List (Nat × FinishWitness)} {word : List Point}
    (closure : NullableHardOrigins.closed tree.layout (fun _ => false)
      (visitBindings key choices tree bindings) (visitEnvelope key tree) (seen word))
    (checked : visitReceipts key choices tree bindings owner witnesses (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : visitDomainBool key choices tree row.1 = true) :
    seen word (receivePoint row) = true := by
  obtain ⟨witness, _, _, _, path, visible⟩ :=
    every_noncontiguous_visit_receipt_has_the_same_actual_sink checked present inside
  have actual : seen word (.committed witness.sink) = true := by
    simpa only [replay_committed_rows_are_exact] using visible
  exact hard_path_preserves_actual_observation closure path actual

theorem an_unreceived_current_child_rejects_every_terminal_receipt_catalogue
    {key : VisitKey} {choices : Choices} {tree : Padded}
    {bindings : List (Nat × Binding)} {owner : Nat}
    {witnesses : List (Nat × FinishWitness)} {word : List Point}
    (closure : NullableHardOrigins.closed tree.layout (fun _ => false)
      (visitBindings key choices tree bindings) (visitEnvelope key tree) (seen word))
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : visitDomainBool key choices tree row.1 = true)
    (unreceived : seen word (receivePoint row) = false) :
    visitReceipts key choices tree bindings owner witnesses (replay word).observe = false := by
  cases checked : visitReceipts key choices tree bindings owner witnesses (replay word).observe with
  | false => rfl
  | true =>
      have received := actual_hard_path_closure_and_receipts_close_every_exact_visit_message
        closure checked present inside
      simp [unreceived] at received

theorem distinct_child_ordinals_have_distinct_terminal_tags
    (scope : NullableExpansion.Instance) (oldOrdinal newOrdinal : Nat)
    (different : oldOrdinal ≠ newOrdinal) :
    visitTag ⟨scope, oldOrdinal⟩ ≠ visitTag ⟨scope, newOrdinal⟩ := by
  intro same
  have head := congrArg (fun tag : NullableEntryCut.Instance =>
    tag.enclosing.head?.map Prod.snd) same
  simp [visitTag] at head
  exact different head

theorem distinct_child_visits_cannot_supply_the_same_receipt_identity
    {nullable : Address → Bool} {body : Source} {scope : NullableExpansion.Instance}
    {oldOrdinal newOrdinal origin : Nat} {oldBody newBody : Padded}
    (oldDerived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, oldOrdinal⟩ :: scope.enclosing) origin oldBody)
    (newDerived : Derives nullable body (2 :: scope.site)
      (⟨scope.site, newOrdinal⟩ :: scope.enclosing) origin newBody)
    (different : oldOrdinal ≠ newOrdinal) (choices : Choices)
    (oldOccurrence newOccurrence : Occurrence)
    (oldPresent : oldOccurrence ∈ (oldBody.erase choices).occurrences)
    (newPresent : newOccurrence ∈ (newBody.erase choices).occurrences) :
    oldOccurrence.identity ≠ newOccurrence.identity :=
  NullableRetainedContext.different_child_visits_cannot_share_a_full_occurrence_identity
    oldDerived newDerived different choices oldOccurrence newOccurrence oldPresent newPresent

/-- Re-export the original zero obligation without connecting it to an
empty selected visit. The original hypothetical all-path catalogue is still
required independently of every receipt theorem above. -/
theorem original_zero_catalogue_remains_an_independent_obligation
    {source : Source} {nullable : Address → Bool} {bindings : List (Nat × Binding)}
    {body : Body} {owner : Nat} {witnesses : List (Nat × Witness)} {word : List Point}
    (history : NullableHardOrigins.History source nullable bindings body word)
    (catalogue : fullOrigins source nullable bindings body owner witnesses = true)
    (quiet : quietCheck bindings body owner (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    seen word (entryPoint row) = false :=
  full_owner_quiet_excludes_even_a_remote_nonresource_prefix
    history catalogue quiet present inside

/- The real later resource return can certify a child receipt even when the
return is outside the parent's original visit domain. Keep the obligation
domain exact, but let the checked path use the SAME full expanded Binding
list. This is an actual cross-domain path, never an old parent receipt bit. -/
def visitReceiptsAcross (key : VisitKey) (choices : Choices) (tree : Padded)
    (bindings : List (Nat × Binding)) (owner : Nat)
    (witnesses : List (Nat × FinishWitness)) (visible : Point → Bool) : Bool :=
  (visitBindings key choices tree bindings).all fun row =>
    match finishFor witnesses row.1 with
    | none => false
    | some witness =>
        witness.check tree.layout (fun _ => false) bindings (visitEnvelope key tree)
          owner (receivePoint row) && visible (.committed witness.sink)

theorem a_cross_domain_receipt_keeps_the_exact_target_and_actual_sink
    {key : VisitKey} {choices : Choices} {tree : Padded}
    {bindings : List (Nat × Binding)} {owner : Nat}
    {witnesses : List (Nat × FinishWitness)} {visible : Point → Bool}
    (checked : visitReceiptsAcross key choices tree bindings owner witnesses visible = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : visitDomainBool key choices tree row.1 = true) :
    ∃ witness, finishFor witnesses row.1 = some witness ∧
      witness.identity = visitTag key ∧
      actor? bindings (.committed witness.sink) = some owner ∧
      hardPath tree.layout (fun _ => false) bindings (visitEnvelope key tree)
        (.committed witness.sink) (receivePoint row) witness.rest = true ∧
      visible (.committed witness.sink) = true := by
  have member := (visit_binding_membership_is_exact _ _ _ _ _).mpr ⟨present, inside⟩
  have checkedRow := List.all_eq_true.mp checked row member
  cases found : finishFor witnesses row.1 with
  | none => simp [found] at checkedRow
  | some witness =>
      have both : witness.check tree.layout (fun _ => false) bindings
          (visitEnvelope key tree) owner (receivePoint row) = true ∧
          visible (.committed witness.sink) = true := by
        simpa [found] using checkedRow
      have fields := Bool.and_eq_true_iff.mp both.1
      have head := Bool.and_eq_true_iff.mp fields.1
      exact ⟨witness, rfl, of_decide_eq_true head.1, of_decide_eq_true head.2,
        fields.2, both.2⟩

theorem actual_cross_domain_paths_close_every_exact_visit_message
    {key : VisitKey} {choices : Choices} {tree : Padded}
    {bindings : List (Nat × Binding)} {owner : Nat}
    {witnesses : List (Nat × FinishWitness)} {word : List Point}
    (closure : NullableHardOrigins.closed tree.layout (fun _ => false)
      bindings (visitEnvelope key tree) (seen word))
    (checked : visitReceiptsAcross key choices tree bindings owner witnesses (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : visitDomainBool key choices tree row.1 = true) :
    seen word (receivePoint row) = true := by
  obtain ⟨witness, _, _, _, path, visible⟩ :=
    a_cross_domain_receipt_keeps_the_exact_target_and_actual_sink checked present inside
  have actual : seen word (.committed witness.sink) = true := by
    simpa only [replay_committed_rows_are_exact] using visible
  exact hard_path_preserves_actual_observation closure path actual

theorem an_old_sink_cannot_hide_a_missing_current_receipt_across_domains
    {key : VisitKey} {choices : Choices} {tree : Padded}
    {bindings : List (Nat × Binding)} {owner : Nat}
    {witnesses : List (Nat × FinishWitness)} {word : List Point}
    (closure : NullableHardOrigins.closed tree.layout (fun _ => false)
      bindings (visitEnvelope key tree) (seen word))
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : visitDomainBool key choices tree row.1 = true)
    (unreceived : seen word (receivePoint row) = false) :
    visitReceiptsAcross key choices tree bindings owner witnesses (replay word).observe = false := by
  cases checked : visitReceiptsAcross key choices tree bindings owner witnesses (replay word).observe with
  | false => rfl
  | true =>
      have received := actual_cross_domain_paths_close_every_exact_visit_message
        closure checked present inside
      simp [unreceived] at received

end Hibana.NullableTerminalVisit
