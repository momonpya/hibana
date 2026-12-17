import Hibana.PublicCandidateAdmission
import Hibana.ResourceHeaderTransfer

namespace Hibana.PositiveEntrySelector

/-- The table and actor reference are the existing decoded source entry
obligations. No additional live owner state is introduced. -/
theorem required_local_entry_is_issued
    {snapshot : ActorProgressObservation} {columns : DecodedProgramColumns}
    {entries : List (Nat × Nat)} {role reference : Nat}
    (member : (role, reference) ∈ entries)
    (resolved : columns.selectedActor? snapshot.doneState.selected reference = some snapshot.actor)
    (accepted : observedEntryHeadersMatch snapshot columns entries = true) :
    snapshot.viewIssued role = true := by
  have one := List.all_eq_true.mp accepted (role, reference) member
  simpa only [resolved, observedEntryHeaderMatches, if_pos rfl] using one

theorem missing_required_local_entry_rejects
    {snapshot : ActorProgressObservation} {columns : DecodedProgramColumns}
    {entries : List (Nat × Nat)} {role reference : Nat}
    (member : (role, reference) ∈ entries)
    (resolved : columns.selectedActor? snapshot.doneState.selected reference = some snapshot.actor)
    (absent : snapshot.viewIssued role = false) :
    observedEntryHeadersMatch snapshot columns entries = false := by
  cases result : observedEntryHeadersMatch snapshot columns entries with
  | false => rfl
  | true =>
      have present := required_local_entry_is_issued member resolved result
      simp [absent] at present

theorem missing_tag_has_no_issued_view
    {snapshot : ActorProgressObservation} {role : Nat}
    (absent : observedResourceTag? snapshot role = none) : snapshot.viewIssued role = false := by
  cases result : snapshot.viewIssued role with
  | false => rfl
  | true =>
      obtain ⟨view, _, _, _, present⟩ := an_issued_resource_header_has_its_exact_observed_tag result
      simp [absent] at present

/-- This starts at the actual local owned-send commit, not at a transport
preview or merely accepted envelope. It assumes nothing about when the
receiver commits its acquisition. -/
theorem actual_owned_send_removes_its_positive_entry_view
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session : Nat} {facts : OwnedCommitFacts}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts) (sending : facts.side = .send) :
    sample.after.viewIssued facts.resource.role = false := by
  obtain ⟨_, _, _, retired⟩ :=
    checked_owned_send_retires_its_exact_observed_tag checked decoded sending
  exact missing_tag_has_no_issued_view retired

/-- A suffix with no acquisition of this one actual resource. A different
view's issuance may advance the actor's counter; only this resource's existing
tag matters. These are proof observations, not an application state machine.
The source witness must establish the no-acquisition restriction. -/
inductive NoGuardAcquisition (role : Nat) :
    ActorProgressObservation → ActorProgressObservation → Prop where
  | refl (snapshot) : NoGuardAcquisition role snapshot snapshot
  | preserve {first before after}
      (history : NoGuardAcquisition role first before)
      (unchanged : observedResourceTag? after role = observedResourceTag? before role) :
      NoGuardAcquisition role first after
  | retire {first before after}
      (history : NoGuardAcquisition role first before)
      (retired : observedResourceTag? after role = none) :
      NoGuardAcquisition role first after

theorem absent_guard_stays_absent_without_acquisition
    {role : Nat} {first last : ActorProgressObservation}
    (history : NoGuardAcquisition role first last)
    (absent : observedResourceTag? first role = none) :
    observedResourceTag? last role = none := by
  induction history with
  | refl => exact absent
  | preserve _ unchanged ih => exact unchanged.trans ih
  | retire _ retired _ => exact retired

/-- The old candidate cannot restart while its positive entry view is absent.
The resource and table entry refer to the same physical actor and same role;
remote receiver absence is deliberately not a hypothesis. -/
theorem permanent_actual_departure_excludes_old_entry
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session : Nat} {facts : OwnedCommitFacts}
    {last : ActorProgressObservation} {columns : DecodedProgramColumns}
    {entries : List (Nat × Nat)} {reference : Nat}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts) (sending : facts.side = .send)
    (suffix : NoGuardAcquisition facts.resource.role sample.after last)
    (member : (facts.resource.role, reference) ∈ entries)
    (resolved : columns.selectedActor? last.doneState.selected reference = some last.actor) :
    observedEntryHeadersMatch last columns entries = false := by
  obtain ⟨_, _, _, retired⟩ :=
    checked_owned_send_retires_its_exact_observed_tag checked decoded sending
  exact missing_required_local_entry_rejects member resolved
    (missing_tag_has_no_issued_view (absent_guard_stays_absent_without_acquisition suffix retired))

/-- Every conflicting old head needs its own exclusion. A single proven head
does not license omission of another same-contract head. -/
theorem all_conflicting_heads_are_disjoint
    {Head Cut : Type} (conflicts : List Head) (oldReady : Head → Cut → Prop)
    (laterReady : Cut → Prop) (issued : Head → Cut → Prop)
    (positive : ∀ head ∈ conflicts, ∀ cut, oldReady head cut → issued head cut)
    (departed : ∀ head ∈ conflicts, ∀ cut, laterReady cut → ¬issued head cut) :
    ∀ cut, laterReady cut → ∀ head ∈ conflicts, ¬oldReady head cut := by
  intro cut later head member old
  exact departed head member cut later (positive head member cut old)

/-- Candidate filtering is precise only when every discarded candidate is
already inadmissible under the unchanged operation checks. The full ordered
list of admitted rows, including duplicates, is identical. -/
theorem filtering_excluded_candidates_preserves_all_admitted_rows
    {Candidate : Type} (candidates : List Candidate)
    (excluded admitted : Candidate → Bool)
    (sound : ∀ candidate ∈ candidates, excluded candidate = true → admitted candidate = false) :
    (candidates.filter fun candidate => !excluded candidate).filter admitted =
      candidates.filter admitted := by
  induction candidates with
  | nil => rfl
  | cons candidate rest ih =>
      have tailSound : ∀ item ∈ rest, excluded item = true → admitted item = false := by
        intro item member removed
        exact sound item (List.mem_cons_of_mem candidate member) removed
      cases removal : excluded candidate with
      | false => simp [List.filter_cons, removal, ih tailSound]
      | true =>
          have rejected := sound candidate (List.mem_cons_self ..) removal
          simp [removal, rejected, ih tailSound]

theorem filtering_preserves_the_first_admitted_candidate
    {Candidate : Type} (candidates : List Candidate)
    (excluded admitted : Candidate → Bool)
    (sound : ∀ candidate ∈ candidates, excluded candidate = true → admitted candidate = false) :
    ((candidates.filter fun candidate => !excluded candidate).filter admitted).head? =
      (candidates.filter admitted).head? := by
  rw [filtering_excluded_candidates_preserves_all_admitted_rows candidates excluded admitted sound]

theorem filtering_cannot_create_an_admitted_candidate
    {Candidate : Type} (candidates : List Candidate)
    (excluded admitted : Candidate → Bool) {candidate : Candidate}
    (found : candidate ∈ (candidates.filter fun item => !excluded item).filter admitted) :
    candidate ∈ candidates ∧ admitted candidate = true := by
  obtain ⟨retained, accepted⟩ := List.mem_filter.mp found
  exact ⟨(List.mem_filter.mp retained).1, accepted⟩

/-- No known sender-local positive resource means no justified exception.
One remote custody bit is insufficient even when the receiver is elsewhere. -/
theorem an_unrelated_sender_fact_does_not_establish_positive_exclusion :
    ¬ (∀ (senderHasGuard receiverAway : Bool), receiverAway = true → senderHasGuard = false) := by
  intro invalid
  have impossible := invalid true true rfl
  cases impossible

/-- Initial unavailability, before the actual guard operation commits, is not
the permanent-departure witness. This preserves the old candidate's ordinary
pending/error interpretation until that source-bound publication occurs. -/
def excludeAfterActualGuard (committed absent : Bool) : Bool := committed && absent

theorem an_uncommitted_guard_never_filters (absent : Bool) :
    excludeAfterActualGuard false absent = false := rfl

theorem actual_guard_filter_requires_both_observations {committed absent : Bool}
    (excluded : excludeAfterActualGuard committed absent = true) :
    committed = true ∧ absent = true := by
  simpa only [excludeAfterActualGuard, Bool.and_eq_true] using excluded

end Hibana.PositiveEntrySelector
