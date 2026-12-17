import RetainedCallHistory
import RestorationCycleWords

/-! Exact source receipt and physical-acceptance counts for an A four-row
group. Sender publication may lag behind any number of unrelated calls.
The counts are projections of the same Calls history, not assumed equal to a
successful sender word. Complete physical full-key classification is separate.
-/

namespace Hibana.RetainedHandoffCounts
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open RetainedCallHistory RestorationCycleWords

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


def commitRows (records : List ActorCommitRecord) : List Nat := records.map (·.step.event)
def acceptedRows (entries : List SourceAcceptance) : List Nat := entries.map (·.sample.event)
def publicationRows (published : List (SourceAcceptance × ActorCommitRecord)) : List Nat :=
  published.map (·.2.step.event)

theorem an_ordered_group_counts_all_its_own_real_commits
    {rows : List Nat} (records : List ActorCommitRecord) {event : Nat} (member : event ∈ rows) :
    (groupWord rows records).count event = (commitRows records).count event := by
  simp only [groupWord, commitRows, List.count_eq_countP, List.countP_filterMap, List.countP_map]
  apply List.countP_congr
  intro record _
  by_cases same : record.step.event = event
  · simp [same, member]
  · by_cases inside : record.step.event ∈ rows <;> simp [inside, same]

theorem every_send_row_commit_is_a_matched_actual_publication
    {image : RustDescriptorImage} {choreo : Choreo} {session event : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    (sending : image.sourceRowSide? event = some .send) :
    (commitRows records).count event = (publicationRows published).count event := by
  induction history with
  | refl => rfl
  | quiet history progress choices ih => exact ih
  | accept history imageAt checked origin fresh slotFree ih => exact ih
  | @publish current after records calls entries published left right entry record history paired committed ih =>
      simpa only [commitRows, publicationRows, List.map_append, List.map_cons,
        List.map_nil, List.count_append] using congrArg (· + [record.step.event].count event) ih
  | @nonsend current after records calls entries published pending record side history committed sideAt nonSend ih =>
      have different : record.step.event ≠ event := by
        intro same
        rw [same] at sideAt
        exact nonSend (Option.some.inj (sideAt.symm.trans sending))
      simpa [commitRows, List.map_append, different] using ih

private theorem every_pending_row_has_the_same_actor_image
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    {entry : SourceAcceptance} (member : entry ∈ pending) : entry.sample.image = image := by
  have partition := a_source_call_history_partitions_its_acceptances
    (the_same_call_chronology_has_exact_acceptance_publication_matching history)
  have present := partition.mem_iff.mpr (List.mem_append.mpr (.inr member))
  exact (the_same_history_preserves_all_actual_accepted_checks history entry present).1

theorem actual_acceptances_are_exactly_publications_and_pending_calls
    {image : RustDescriptorImage} {choreo : Choreo} {session event : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    (distinct : image.sourceRowIdentityCheck = true) :
    (acceptedRows entries).count event =
      (publicationRows published).count event + (acceptedRows pending).count event := by
  have actualCalls := the_same_call_chronology_has_exact_acceptance_publication_matching history
  have partition := a_source_call_history_partitions_its_acceptances actualCalls
  have equalRows : published.map (fun pair => pair.1.sample.event) = publicationRows published := by
    apply List.map_congr_left
    intro pair member
    have present : pair.1 ∈ entries := partition.mem_iff.mpr
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨pair, member, rfl⟩)))
    have sameImage := (the_same_history_preserves_all_actual_accepted_checks history pair.1 present).1
    have checked := a_source_call_history_checks_every_publication actualCalls pair member
    exact a_retained_publication_uses_its_actual_row (by simpa only [sameImage] using distinct) checked
  have counted := (partition.map (fun entry => entry.sample.event)).count_eq event
  simpa only [acceptedRows, List.map_append, List.map_map, Function.comp_def,
    List.count_append, equalRows]
    using counted

theorem an_actual_row_has_at_most_one_pending_acceptance
    {image : RustDescriptorImage} {choreo : Choreo} {session event : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending) :
    (acceptedRows pending).count event ≤ 1 := by
  have unique := a_source_call_history_has_unique_outstanding_rows
    (the_same_call_chronology_has_exact_acceptance_publication_matching history)
  have countSame : (pending.map SourceAcceptance.callRow).count (image.role, event) =
      (acceptedRows pending).count event := by
    simp only [acceptedRows, List.count_eq_countP, List.countP_map]
    apply List.countP_congr
    intro entry member
    have sameImage := every_pending_row_has_the_same_actor_image history member
    simp [SourceAcceptance.callRow, sameImage]
  have bound := (List.nodup_iff_count.mp unique) (image.role, event)
  simpa only [countSame] using bound

private theorem a_pending_group_row_is_an_admissible_next_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session event : Nat} {first last : ActorProgressObservation}
    {records calls entries published pending}
    (single : oneContainingScope group)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true) (member : event ∈ group.rows)
    (positive : 0 < (acceptedRows pending).count event) :
    sourceFrameWord group.rows (groupWord group.rows records ++ [event]) := by
  have present : event ∈ acceptedRows pending := List.count_pos_iff.mp positive
  obtain ⟨entry, inPending, same⟩ := List.mem_map.mp present
  have next := actual_pending_calls_keep_their_source_letter_with_retained_children
    single history initial distinct entry inPending (by simpa only [same] using member)
  have ordered := (an_actual_retained_history_has_its_exact_source_word_and_prefix
    single (the_call_chronology_has_its_actual_retained_source_history history) initial).1
  exact a_source_word_extends_by_its_next_actual_letter ordered (by simpa only [same] using next)

/-- Acceptances of a later group row never outnumber actual commits of an
 earlier row, even while the later row's original sender Future is retained. -/
theorem a_later_group_send_acceptance_is_after_the_earlier_actual_row
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session earlier later earlierIndex laterIndex : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (single : oneContainingScope group)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (earlierAt : group.rows[earlierIndex]? = some earlier)
    (laterAt : group.rows[laterIndex]? = some later)
    (before : earlierIndex < laterIndex)
    (sending : image.sourceRowSide? later = some .send) :
    (acceptedRows entries).count later ≤ (commitRows records).count earlier := by
  have earlierMember := List.mem_of_getElem? earlierAt
  have laterMember := List.mem_of_getElem? laterAt
  have ordered := (an_actual_retained_history_has_its_exact_source_word_and_prefix
    single (the_call_chronology_has_its_actual_retained_source_history history) initial).1
  have committed := (ordered_source_word_phase_counts_differ_by_at_most_one
    group.distinct ordered earlierAt laterAt before).1
  have earlierCount := an_ordered_group_counts_all_its_own_real_commits records earlierMember
  have laterCount := an_ordered_group_counts_all_its_own_real_commits records laterMember
  have publishedCount := every_send_row_commit_is_a_matched_actual_publication history sending
  have acceptanceCount := actual_acceptances_are_exactly_publications_and_pending_calls (event := later) history distinct
  have onePending := an_actual_row_has_at_most_one_pending_acceptance (event := later) history
  by_cases absent : (acceptedRows pending).count later = 0
  · rw [acceptanceCount, absent, Nat.add_zero, ← publishedCount]
    simpa only [earlierCount, laterCount] using committed
  · have positive : 0 < (acceptedRows pending).count later := by omega
    have appended := a_pending_group_row_is_an_admissible_next_letter
      single history initial distinct laterMember positive
    have bound := (ordered_source_word_phase_counts_differ_by_at_most_one
      group.distinct appended earlierAt laterAt before).1
    have different : later ≠ earlier := by
      intro same
      have indices := (List.getElem?_inj (List.getElem?_eq_some_iff.mp laterAt).1 group.distinct).mp
        ((laterAt.trans (congrArg some same)).trans earlierAt.symm)
      omega
    have strict : (commitRows records).count later + 1 ≤ (commitRows records).count earlier := by
      simpa [different, earlierCount, laterCount] using bound
    rw [acceptanceCount, ← publishedCount]
    omega

/-- This is the R balance required by physical custody. It counts actual R
receipts and actual accepted R returns, never merely sender publications. -/
theorem an_actual_four_row_excursion_has_nonnegative_R_balance
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session receivedR receivedG returnedG returnedR : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (single : oneContainingScope group)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (sending : image.sourceRowSide? returnedR = some .send) :
    (acceptedRows entries).count returnedR ≤ (commitRows records).count receivedR := by
  exact a_later_group_send_acceptance_is_after_the_earlier_actual_row single history initial distinct
    (earlierIndex := 0) (laterIndex := 3) (by simp [rows]) (by simp [rows]) (by decide) sending

/-- The accepted R return is after the preceding G return publication. That
publication has its own real acceptance in the same call history. -/
theorem every_actual_R_return_is_after_an_actual_G_return_acceptance
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session receivedR receivedG returnedG returnedR : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (single : oneContainingScope group)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (sendingG : image.sourceRowSide? returnedG = some .send)
    (sendingR : image.sourceRowSide? returnedR = some .send) :
    (acceptedRows entries).count returnedR ≤ (acceptedRows entries).count returnedG := by
  have ordered := a_later_group_send_acceptance_is_after_the_earlier_actual_row
    single history initial distinct (earlier := returnedG) (later := returnedR)
    (earlierIndex := 2) (laterIndex := 3)
    (by simp [rows]) (by simp [rows]) (by decide) sendingR
  have publications := every_send_row_commit_is_a_matched_actual_publication history sendingG
  have acceptances := actual_acceptances_are_exactly_publications_and_pending_calls
    (event := returnedG) history distinct
  omega

/-- If this group's real G receipt has not been matched by a real G return,
its R receipt is likewise unmatched. Complete raw R classification then turns
this strict source balance into the existing physical custody conclusion. -/
theorem an_outstanding_actual_G_receipt_has_an_outstanding_actual_R_receipt
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session receivedR receivedG returnedG returnedR : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (single : oneContainingScope group)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (sendingG : image.sourceRowSide? returnedG = some .send)
    (sendingR : image.sourceRowSide? returnedR = some .send)
    (outstanding : (acceptedRows entries).count returnedG < (commitRows records).count receivedG) :
    (acceptedRows entries).count returnedR < (commitRows records).count receivedR := by
  have ordered := (an_actual_retained_history_has_its_exact_source_word_and_prefix
    single (the_call_chronology_has_its_actual_retained_source_history history) initial).1
  have initialOrder := (ordered_source_word_phase_counts_differ_by_at_most_one
    group.distinct ordered (leftIndex := 0) (rightIndex := 1)
    (left := receivedR) (right := receivedG) (by simp [rows]) (by simp [rows]) (by decide)).1
  have receivedRCount := an_ordered_group_counts_all_its_own_real_commits records
    (rows := group.rows) (event := receivedR) (by simp [rows])
  have receivedGCount := an_ordered_group_counts_all_its_own_real_commits records
    (rows := group.rows) (event := receivedG) (by simp [rows])
  have returns := every_actual_R_return_is_after_an_actual_G_return_acceptance
    single history initial distinct rows sendingG sendingR
  rw [receivedRCount, receivedGCount] at initialOrder
  omega

end Hibana.RetainedHandoffCounts
