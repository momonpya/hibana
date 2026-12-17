import Hibana.PartitionGuardFuture

namespace Hibana.PositiveEntryChoice
open EndpointDelegation PositiveEntrySelector

/-- The existing linear image certificate is used on live rows only. If an
actual body could clear one, its existing positive G entry would contradict
the observed absence of G. No complete-all-rows certificate is assumed. -/
theorem a_live_receipt_cannot_be_reset_after_actual_guard_departure
    {sample : ActorReentryCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {role oldScope receipt : Nat} {live : List Nat}
    {roll : DecodedRollRow} {step : ActorCommitObservation}
    (certificate : guardLinearRollResetCertificate image live oldScope role sample.before.actor = true)
    (fixedActor : sample.before.actor < 256)
    (checked : sample.check image choreo = true)
    (prepared : sample.prepared? image choreo = some (roll, step))
    (absent : observedResourceTag? sample.before role = none)
    (member : receipt ∈ live) :
    ¬(roll.eventStart ≤ receipt ∧ receipt < roll.eventStart + roll.eventLength) := by
  intro inside
  obtain ⟨base, baseAt, _, _, _⟩ := prepared_body_reentry_is_derived_before_commit prepared
  obtain ⟨_, _, _, rolls, _, _, _, _, rollsAt, rollMember, scopeAt, _⟩ :=
    prepared_actor_body_source_facts baseAt
  have headers := accepted_body_reentry_requires_entry_headers checked
  cases columnsAt : image.decodeProgramColumns? with
  | none => simp [observedRollEntryHeadersMatch, columnsAt] at headers
  | some columns =>
    cases entriesAt : image.decodeRollEntryResources? with
    | none => simp [observedRollEntryHeadersMatch, columnsAt, entriesAt] at headers
    | some entries =>
      obtain ⟨_, required, requiredAt, requiredMember⟩ :=
        every_checked_roll_reset_that_meets_a_receipt_requires_the_guard
          certificate rollsAt entriesAt rollMember member inside
      have selectedAt : resolveUnique? (entries.filter fun row => row.1.scope == sample.scope) =
          some (roll, required) := by simpa only [scopeAt] using requiredAt
      have actual : observedEntryHeadersMatch sample.before columns required = true := by
        simpa only [observedRollEntryHeadersMatch, columnsAt, entriesAt, selectedAt] using headers
      have present := required_local_entry_is_issued requiredMember
        (fixed_actor_reference_is_choice_independent columns sample.before.doneState.selected fixedActor)
        actual
      have missing := missing_tag_has_no_issued_view absent
      have impossible : false = true := missing.symm.trans present
      cases impossible

theorem actual_body_preparation_preserves_the_live_partition_and_conflict_choices
    {sample : ActorReentryCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {guardEff role oldScope : Nat} {live : List Nat}
    {roll : DecodedRollRow} {step : ActorCommitObservation}
    (certificate : guardLinearRollResetCertificate image live oldScope role sample.before.actor = true)
    (fixedActor : sample.before.actor < 256)
    (checked : sample.check image choreo = true)
    (prepared : sample.prepared? image choreo = some (roll, step))
    (barrier : PartitionBarrier image choreo guardEff role live sample.before) :
    PartitionBarrier image choreo guardEff role live step.before := by
  obtain ⟨base, baseAt, sameBase, _, _⟩ := prepared_body_reentry_is_derived_before_commit prepared
  obtain ⟨_, _, _, _, choices, _, _, _, _, _, _, _, reset, _⟩ :=
    prepared_actor_body_source_facts baseAt
  rw [sameBase, reset]
  refine ⟨barrier.1, ?_, ?_⟩
  · intro receipt member
    rw [resetting_outside_a_receipt_preserves_its_actual_done_bit]
    · exact barrier.2.1 receipt member
    · exact a_live_receipt_cannot_be_reset_after_actual_guard_departure
        certificate fixedActor checked prepared barrier.1 member
  · intro receipt conflict
    have retained := a_nonrepeating_guard_choice_survives_the_actual_prepared_base
      conflict.nonrepeating conflict.bounds conflict.inside baseAt (barrier.2.2 receipt conflict)
    simpa only [reset] using retained

theorem an_actual_route_reset_preserves_the_live_partition_and_conflict_choices
    {image : RustDescriptorImage} {choreo : Choreo} {guardEff role slot : Nat}
    {live : List Nat} {snapshot : ActorProgressObservation} {range : DecodedRollRow}
    {choices : List (Nat × Option RouteArm)} {oldArm newArm : RouteArm}
    (certificate : guardRouteResetCertificate image live = true)
    (slotBound : slot < image.routeScopeCount)
    (rolled : guardRouteReentry? image slot = some .rolled)
    (rangeAt : guardRouteResetRange? image slot = some (some range))
    (choiceDelta : observedRouteChoiceReset? image slot oldArm newArm snapshot.choices = some choices)
    (barrier : PartitionBarrier image choreo guardEff role live snapshot) :
    PartitionBarrier image choreo guardEff role live (resetObservedActor snapshot range choices) := by
  refine ⟨barrier.1, ?_, ?_⟩
  · intro receipt member
    rw [resetting_outside_a_receipt_preserves_its_actual_done_bit]
    · exact barrier.2.1 receipt member
    · exact every_checked_reentrant_route_reset_avoids_every_catalog_receipt
        certificate slotBound rolled rangeAt member
  · intro receipt conflict
    exact an_actual_route_only_reset_preserves_the_checked_outer_choice
      conflict.resetFree choiceDelta (barrier.2.2 receipt conflict)

theorem an_actual_nonacquiring_source_commit_preserves_the_partition
    {image : RustDescriptorImage} {choreo : Choreo} {guardEff role : Nat}
    {live : List Nat} {sample : ActorCommitObservation}
    (checked : sample.check image choreo = true)
    (headers : observedResourceTag? sample.after role = observedResourceTag? sample.before role)
    (barrier : PartitionBarrier image choreo guardEff role live sample.before) :
    PartitionBarrier image choreo guardEff role live sample.after := by
  refine ⟨headers.trans barrier.1, ?_,
    an_actual_source_commit_preserves_all_exact_conflict_choices checked barrier.2.2⟩
  intro receipt member
  exact checked_physical_transition_preserves_completed_receipts
    (a_checked_source_commit_has_its_physical_transition checked) (barrier.2.1 receipt member)

theorem an_actual_zero_write_boundary_preserves_the_partition
    {image : RustDescriptorImage} {choreo : Choreo} {guardEff role session beforeCount afterCount : Nat}
    {live : List Nat} {before after : ActorProgressObservation}
    (checked : actorCommitMutationHistoryCheck image choreo session
      before beforeCount after afterCount [] = true)
    (headers : observedResourceTag? after role = observedResourceTag? before role ∨
      observedResourceTag? after role = none)
    (barrier : PartitionBarrier image choreo guardEff role live before) :
    PartitionBarrier image choreo guardEff role live after := by
  refine ⟨?_, ?_, ?_⟩
  · rcases headers with same | retired
    · exact same.trans barrier.1
    · exact retired
  · intro receipt member
    exact (a_measured_history_preserves_completed_events checked (barrier.2.1 receipt member)).1
  · intro receipt conflict
    simpa only [a_zero_write_measured_gap_preserves_committed_choices checked] using
      barrier.2.2 receipt conflict

end Hibana.PositiveEntryChoice
