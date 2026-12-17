import RetainedAdmissionWord

/-! Joint erased source/call observations with actual retained-credit
preparation. The call projection uses the existing SourceCallHistory and its
per-call matching; unrelated operations of the same actor are not serialized.
Actual physical transfer/receipt measurement is a later correspondence.
-/

namespace Hibana.RetainedCallHistory
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_source_identity_has_its_actual_row_columns
    {image : RustDescriptorImage} {choreo : Choreo} {pathIndex event eff : Nat}
    {binding : Binding} {side : Side}
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, side)) :
    event < image.eventCount ∧ image.eventEffIndex? event = some eff ∧ image.sourceRowSide? event = some side := by
  unfold sourceOperationIdentity? at identity
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at identity
  obtain ⟨data, decoded, path, pathAt, row, rowAt, entry, entryAt, actual, effectAt, same⟩ := identity
  have effectSame := congrArg Prod.fst same
  have sideSame := congrArg (fun triple : Nat × Binding × Side => triple.2.2) same
  have rowsAt := (decoded_actor_order_fields decoded).2.2.2.2.1
  have ownIndex := decoded_actor_row_lookup_preserves_its_index rowsAt rowAt
  obtain ⟨_, action, actionAt, sideAt⟩ := decoded_actor_rows_bind_operation_identity rowsAt (List.mem_of_getElem? rowAt)
  have eventBound : event < image.eventCount := by
    unfold RustDescriptorImage.eventEffIndex? at effectAt
    split at effectAt
    · assumption
    · contradiction
  refine ⟨eventBound, ?_, ?_⟩
  · exact effectAt.trans (congrArg some effectSame)
  · simp only [RustDescriptorImage.sourceRowSide?, ← ownIndex, actionAt, Option.map_some]
    exact congrArg some (sideAt.symm.trans sideSame)

private theorem a_retained_publication_uses_its_actual_row
    {entry : SourceAcceptance} {record : ActorCommitRecord} {choreo : Choreo} {session : Nat}
    (distinct : entry.sample.image.sourceRowIdentityCheck = true)
    (paired : retainedSendPublicationCheck entry record choreo session = true) :
    entry.sample.event = record.step.event := by
  obtain ⟨_, _, _, eff, binding, sent, committed, _⟩ :=
    a_retained_publication_preserves_its_source_and_wire paired
  have left := a_source_identity_has_its_actual_row_columns sent
  have right := a_source_identity_has_its_actual_row_columns committed
  have checked := List.all_eq_true.mp
    (List.all_eq_true.mp distinct entry.sample.event (List.mem_range.mpr left.1))
    record.step.event (List.mem_range.mpr right.1)
  have sameKey : entry.sample.image.eventEffIndex? entry.sample.event =
      entry.sample.image.eventEffIndex? record.step.event ∧
      entry.sample.image.sourceRowSide? entry.sample.event =
      entry.sample.image.sourceRowSide? record.step.event :=
    ⟨left.2.1.trans right.2.1.symm, left.2.2.trans right.2.2.symm⟩
  simpa only [if_pos sameKey, beq_iff_eq] using checked

private theorem a_removed_pending_row_has_no_remaining_alias
    {left right : List SourceAcceptance} {entry other : SourceAcceptance}
    (distinct : ((left ++ entry :: right).map SourceAcceptance.callRow).Nodup)
    (present : other ∈ left ++ right) (same : other.callRow = entry.callRow) : False := by
  have parts := List.nodup_append.mp
    (show (left.map SourceAcceptance.callRow ++ entry.callRow :: right.map SourceAcceptance.callRow).Nodup by
      simpa only [List.map_append, List.map_cons] using distinct)
  rcases List.mem_append.mp present with earlier | later
  · exact parts.2.2 other.callRow (List.mem_map.mpr ⟨other, earlier, rfl⟩)
      entry.callRow (by simp) same
  · have member : other.callRow ∈ right.map SourceAcceptance.callRow := List.mem_map.mpr ⟨other, later, rfl⟩
    rw [same] at member
    exact (List.nodup_cons.mp parts.2.1).1 member


/-- This is the local projection of chronological checked source commits and
real send-call boundaries. Lists are erased observations. A fresh source base
uses the actual pure preparation with its credit list. Acceptance uses the
existing checked source send, and publication consumes that exact retained
call. Further transport/header checks only restrict the modeled chronology. -/
inductive Calls (image : RustDescriptorImage) (choreo : Choreo) (session : Nat) :
    ActorProgressObservation → ActorProgressObservation → List ActorCommitRecord →
      List SourceCallBoundary → List SourceAcceptance →
      List (SourceAcceptance × ActorCommitRecord) → List SourceAcceptance → Prop where
  | refl (state) : Calls image choreo session state state [] [] [] [] []
  | quiet {first middle last : ActorProgressObservation} {records calls entries published pending}
      (history : Calls image choreo session first middle records calls entries published pending)
      (progress : ∀ event, last.doneState.done event = middle.doneState.done event)
      (choices : last.choices = middle.choices) :
      Calls image choreo session first last records calls entries published pending
  | accept {first current : ActorProgressObservation} {records calls entries published pending}
      {entry : SourceAcceptance}
      (history : Calls image choreo session first current records calls entries published pending)
      (imageAt : entry.sample.image = image)
      (checked : entry.sample.check choreo session = true)
      (origin : PreparedBase image choreo current entry.sample.base)
      (fresh : entries.all (fun old => old.callKey != entry.callKey) = true)
      (slotFree : pending.all (fun old => !(old.sample.image.role == entry.sample.image.role &&
        old.sample.event == entry.sample.event)) = true) :
      Calls image choreo session first current records (calls ++ [.accept entry])
        (entries ++ [entry]) published (pending ++ [entry])
  | publish {first current after : ActorProgressObservation}
      {records calls entries published left right} {entry : SourceAcceptance} {record : ActorCommitRecord}
      (history : Calls image choreo session first current records calls entries published (left ++ entry :: right))
      (paired : retainedSendPublicationCheck entry record choreo session = true)
      (committed : CheckedCommit image choreo session current after record) :
      Calls image choreo session first after (records ++ [record])
        (calls ++ [.publish entry.callKey record]) entries (published ++ [(entry, record)]) (left ++ right)
  | nonsend {first current after : ActorProgressObservation}
      {records calls entries published pending} {record : ActorCommitRecord} {side : Side}
      (history : Calls image choreo session first current records calls entries published pending)
      (committed : CheckedCommit image choreo session current after record)
      (sideAt : image.sourceRowSide? record.step.event = some side)
      (nonSend : side ≠ .send) :
      Calls image choreo session first after (records ++ [record]) calls entries published pending

theorem the_call_chronology_has_its_actual_retained_source_history
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending) :
    History image choreo session first last records := by
  induction history with
  | refl => exact .refl _
  | quiet history progress choices ih => exact .quiet ih progress choices
  | accept history imageAt checked origin fresh slotFree ih => exact ih
  | publish history paired committed ih => exact .commit ih committed
  | nonsend history committed sideAt nonSend ih => exact .commit ih committed

theorem the_same_call_chronology_has_exact_acceptance_publication_matching
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending) :
    SourceCallHistory choreo session calls entries published pending := by
  induction history with
  | refl => exact .nil
  | quiet history progress choices ih => exact ih
  | accept history imageAt checked origin fresh slotFree ih => exact .accept ih checked fresh slotFree
  | publish history paired committed ih => exact .publish ih paired
  | nonsend history committed sideAt nonSend ih => exact ih

theorem the_same_history_preserves_all_actual_accepted_checks
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending) :
    ∀ entry ∈ entries, entry.sample.image = image ∧ entry.sample.check choreo session = true := by
  induction history with
  | refl => intro entry absent; simp at absent
  | quiet history progress choices ih => exact ih
  | @accept current records calls entries published pending entry history imageAt checked origin fresh slotFree ih =>
      intro actual member
      rcases List.mem_append.mp member with old | new
      · exact ih actual old
      · have same := List.mem_singleton.mp new
        subst actual
        exact ⟨imageAt, checked⟩
  | publish history paired committed ih => exact ih
  | nonsend history committed sideAt nonSend ih => exact ih

private theorem a_pending_call_has_its_actual_image
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    {entry : SourceAcceptance} (member : entry ∈ pending) : entry.sample.image = image := by
  have partition := a_source_call_history_partitions_its_acceptances
    (the_same_call_chronology_has_exact_acceptance_publication_matching history)
  have accepted : entry ∈ entries := partition.mem_iff.mpr (List.mem_append.mpr (.inr member))
  exact (the_same_history_preserves_all_actual_accepted_checks history entry accepted).1

private theorem a_pending_call_has_its_actual_send_side
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    {entry : SourceAcceptance} (member : entry ∈ pending) :
    image.sourceRowSide? entry.sample.event = some .send := by
  have partition := a_source_call_history_partitions_its_acceptances
    (the_same_call_chronology_has_exact_acceptance_publication_matching history)
  have accepted : entry ∈ entries := partition.mem_iff.mpr (List.mem_append.mpr (.inr member))
  have facts := the_same_history_preserves_all_actual_accepted_checks history entry accepted
  obtain ⟨_, _, identity, _⟩ := checked_source_send_has_its_bound_wire_columns facts.2
  have columns := a_source_identity_has_its_actual_row_columns identity
  simpa only [facts.1] using columns.2.2

private theorem the_next_real_commit_keeps_the_group_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first current after : ActorProgressObservation}
    {records calls entries published pending} {record : ActorCommitRecord}
    (single : oneContainingScope group)
    (history : Calls image choreo session first current records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (committed : CheckedCommit image choreo session current after record)
    (member : record.step.event ∈ group.rows) :
    group.rows[(groupWord group.rows records).length % group.rows.length]? = some record.step.event := by
  obtain ⟨_, cycles, position, initialSegment, known, balance⟩ :=
    an_actual_retained_history_has_its_exact_source_word_and_prefix single
      (the_call_chronology_has_its_actual_retained_source_history history) initial
  obtain ⟨_, _, _, _, _, next⟩ :=
    an_actual_retained_commit_extends_its_source_word single committed initialSegment known balance
  exact next member

def pendingNext (rows : List Nat) (records : List ActorCommitRecord)
    (pending : List SourceAcceptance) : Prop :=
  ∀ entry ∈ pending, entry.sample.event ∈ rows →
    rows[(groupWord rows records).length % rows.length]? = some entry.sample.event

/-- An accepted but unpublished group send remains exactly the next source
letter. A different publication, receive or local operation cannot pass it.
Independent operations outside this group remain allowed. This conclusion is
derived from readiness, actual checked commits, and the existing unique-call
slot contract; it is not a premise of the chronology. -/
theorem actual_pending_calls_keep_their_source_letter_with_retained_children
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first last : ActorProgressObservation}
    {records calls entries published pending}
    (single : oneContainingScope group)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true) :
    pendingNext group.rows records pending := by
  induction history with
  | refl => simp [pendingNext]
  | quiet history progress choices ih => exact ih
  | @accept current records calls entries published pending accepted history imageAt checked origin fresh slotFree ih =>
      intro entry member inside
      rcases List.mem_append.mp member with old | new
      · exact ih entry old inside
      · have same := List.mem_singleton.mp new
        subst entry
        exact a_checked_retained_send_is_the_next_actual_group_letter single
          (the_call_chronology_has_its_actual_retained_source_history history) initial
          imageAt checked origin inside
  | @publish current after records calls entries published left right accepted record history paired committed ih =>
      have keeps : pendingNext group.rows records (left ++ right) := by
        intro entry member
        exact ih entry (((List.sublist_cons_self accepted right).append_left left).subset member)
      by_cases inGroup : record.step.event ∈ group.rows
      · intro entry member inside
        have next := the_next_real_commit_keeps_the_group_letter single history initial committed inGroup
        have sameEvent := Option.some.inj ((keeps entry member inside).symm.trans next)
        have acceptedMember : accepted ∈ left ++ accepted :: right := by simp
        have entryMember : entry ∈ left ++ accepted :: right :=
          ((List.sublist_cons_self accepted right).append_left left).subset member
        have acceptedImage := a_pending_call_has_its_actual_image history acceptedMember
        have entryImage := a_pending_call_has_its_actual_image history entryMember
        have rowMatch := a_retained_publication_uses_its_actual_row
          (by simpa only [acceptedImage] using distinct) paired
        have sameCall : entry.callRow = accepted.callRow := by
          apply Prod.ext
          · change entry.sample.image.role = accepted.sample.image.role
            rw [entryImage, acceptedImage]
          · exact sameEvent.trans rowMatch.symm
        have unique := a_source_call_history_has_unique_outstanding_rows
          (the_same_call_chronology_has_exact_acceptance_publication_matching history)
        exact False.elim (a_removed_pending_row_has_no_remaining_alias unique member sameCall)
      · simpa [pendingNext, groupWord, List.filterMap_append, inGroup] using keeps
  | @nonsend current after records calls entries published pending record side history committed sideAt nonSend ih =>
      by_cases inGroup : record.step.event ∈ group.rows
      · intro entry member inside
        have next := the_next_real_commit_keeps_the_group_letter single history initial committed inGroup
        have sameEvent := Option.some.inj ((ih entry member inside).symm.trans next)
        have sending := a_pending_call_has_its_actual_send_side history member
        rw [sameEvent] at sending
        exact False.elim (nonSend (Option.some.inj (sideAt.symm.trans sending)))
      · simpa [pendingNext, groupWord, List.filterMap_append, inGroup] using ih

end Hibana.RetainedCallHistory
