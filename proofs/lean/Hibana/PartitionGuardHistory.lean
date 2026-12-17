import Hibana.PartitionGuardUpdates

namespace Hibana.PositiveEntryChoice
open EndpointDelegation PositiveEntrySelector

/-- A proof-only sequence of actual source commits and existing reset
operations. Unlike the earlier done-only image history, route reset uses
the exact decoded choice update and every non-reset boundary retains the
existing checked source publication or measured zero-write equality. The
header premise on non-owned operations is their actual unchanged-header
obligation; acquisition is handled only by the owned-commit constructor. -/
inductive PartitionGuardHistory (image : RustDescriptorImage) (choreo : Choreo)
    (session role actor : Nat) : ActorProgressObservation → ActorProgressObservation → Prop where
  | refl (snapshot) : PartitionGuardHistory image choreo session role actor snapshot snapshot
  | owned {first} (sample : ActorCommitObservation) (wire : OwnedWireObservation)
      (facts : OwnedCommitFacts)
      (prior : PartitionGuardHistory image choreo session role actor first sample.before)
      (checked : sample.ownedCheck image choreo wire session = true)
      (decoded : sample.ownedFacts? image choreo = some facts) :
      PartitionGuardHistory image choreo session role actor first sample.after
  | ordinary {first} (sample : ActorCommitObservation)
      (prior : PartitionGuardHistory image choreo session role actor first sample.before)
      (checked : sample.check image choreo = true)
      (headers : observedResourceTag? sample.after role = observedResourceTag? sample.before role) :
      PartitionGuardHistory image choreo session role actor first sample.after
  | quiet {first before after} (beforeCount afterCount : Nat)
      (prior : PartitionGuardHistory image choreo session role actor first before)
      (checked : actorCommitMutationHistoryCheck image choreo session
        before beforeCount after afterCount [] = true)
      (headers : observedResourceTag? after role = observedResourceTag? before role ∨
        observedResourceTag? after role = none) :
      PartitionGuardHistory image choreo session role actor first after
  | body {first} (sample : ActorReentryCommitObservation)
      (range : DecodedRollRow) (step : ActorCommitObservation)
      (prior : PartitionGuardHistory image choreo session role actor first sample.before)
      (sameActor : sample.before.actor = actor)
      (checked : sample.check image choreo = true)
      (prepared : sample.prepared? image choreo = some (range, step)) :
      PartitionGuardHistory image choreo session role actor first step.before
  | route {first before} (slot : Nat) (range : DecodedRollRow)
      (oldArm newArm : RouteArm) (choices : List (Nat × Option RouteArm))
      (prior : PartitionGuardHistory image choreo session role actor first before)
      (slotBound : slot < image.routeScopeCount)
      (rolled : guardRouteReentry? image slot = some .rolled)
      (rangeAt : guardRouteResetRange? image slot = some (some range))
      (choiceDelta : observedRouteChoiceReset? image slot oldArm newArm before.choices = some choices) :
      PartitionGuardHistory image choreo session role actor first
        (resetObservedActor before range choices)

/-- Only the live partition needs the existing receipt-reset certificates.
Every other complete raw row keeps its independently checked permanent
source conflict along this same history. NoGuardAcquisition is derived. -/
theorem actual_partition_history_preserves_every_live_receipt_and_permanent_conflict
    {image : RustDescriptorImage} {choreo : Choreo} {raw live : List Nat}
    {session guardEff role actor oldScope : Nat} {first last : ActorProgressObservation}
    (complete : ∀ event ∈ allGuardReceiveRows image choreo role, event ∈ raw)
    (partition : ∀ receipt ∈ raw, receipt ∈ live ∨
      Nonempty (PermanentReceiptConflict image choreo guardEff receipt))
    (bodyChecked : guardLinearRollResetCertificate image live oldScope role actor = true)
    (routeChecked : guardRouteResetCertificate image live = true)
    (fixedActor : actor < 256)
    (history : PartitionGuardHistory image choreo session role actor first last)
    (initial : PartitionBarrier image choreo guardEff role live first) :
    PartitionBarrier image choreo guardEff role live last ∧ NoGuardAcquisition role first last := by
  induction history with
  | refl => exact ⟨initial, .refl _⟩
  | owned sample wire facts prior checked decoded ih =>
    have next := an_actual_owned_commit_preserves_the_partition_barrier
      complete partition checked decoded ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | ordinary sample prior checked headers ih =>
    have next := an_actual_nonacquiring_source_commit_preserves_the_partition checked headers ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | quiet beforeCount afterCount prior checked headers ih =>
    have next := an_actual_zero_write_boundary_preserves_the_partition checked headers ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | body sample range step prior sameActor checked prepared ih =>
    have next := actual_body_preparation_preserves_the_live_partition_and_conflict_choices
      (sameActor.symm ▸ bodyChecked) (sameActor.symm ▸ fixedActor) checked prepared ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | route slot range oldArm newArm choices prior slotBound rolled rangeAt choiceDelta ih =>
    have next := an_actual_route_reset_preserves_the_live_partition_and_conflict_choices
      routeChecked slotBound rolled rangeAt choiceDelta ih.1
    exact ⟨next, .retire ih.2 next.1⟩

/-- Coverage comes from the unchanged complete catalog and source checker.
The initial guard absence and all conflicting choices come from the same
actual guard send, rather than a supplied no-acquisition history. -/
theorem complete_actual_catalog_and_guard_commit_prohibit_future_acquisition
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role actor oldScope first length session : Nat}
    {expected : List (Nat × Nat)} {actual live : List Nat}
    {guard : ActorCommitObservation} {wire : OwnedWireObservation} {facts : OwnedCommitFacts}
    {after : ActorProgressObservation}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount) (fixedActor : actor < 256)
    (guardChecked : guard.ownedCheck image choreo wire session = true)
    (guardDecoded : guard.ownedFacts? image choreo = some facts)
    (sameRole : facts.resource.role = role) (sending : facts.side = .send)
    (partition : ∀ receipt ∈ (actual.drop first).take length, receipt ∈ live ∨
      Nonempty (PermanentReceiptConflict image choreo facts.effIndex receipt))
    (bodyChecked : guardLinearRollResetCertificate image live oldScope role actor = true)
    (routeChecked : guardRouteResetCertificate image live = true)
    (done : ∀ receipt ∈ live, guard.after.doneState.done receipt = true)
    (history : PartitionGuardHistory image choreo session role actor guard.after after) :
    PartitionBarrier image choreo facts.effIndex role live after ∧
      NoGuardAcquisition role guard.after after := by
  have complete : ∀ event ∈ allGuardReceiveRows image choreo role,
      event ∈ (actual.drop first).take length := by
    intro event member
    exact the_existing_guard_slice_covers_all_normalized_source_receipts
      sourceChecked catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound member
  obtain ⟨_, _, _, absent⟩ :=
    checked_owned_send_retires_its_exact_observed_tag guardChecked guardDecoded sending
  have initial : PartitionBarrier image choreo facts.effIndex role live guard.after :=
    ⟨sameRole ▸ absent, done,
      an_actual_guard_establishes_all_its_exact_conflict_choices guardChecked guardDecoded⟩
  exact actual_partition_history_preserves_every_live_receipt_and_permanent_conflict
    complete partition bodyChecked routeChecked fixedActor history initial

/-- At any later boundary of this actual history, each potential G receive
is still either an already committed row or an impossible opposite-arm row.
The complete raw population, including inactive arms, is not reduced. -/
theorem a_preserved_partition_rejects_every_future_actual_guard_receive
    {image : RustDescriptorImage} {choreo : Choreo} {raw live : List Nat}
    {session guardEff role actor oldScope : Nat} {first : ActorProgressObservation}
    {attempted : ActorCommitObservation} {wire : OwnedWireObservation} {facts : OwnedCommitFacts}
    (complete : ∀ event ∈ allGuardReceiveRows image choreo role, event ∈ raw)
    (partition : ∀ receipt ∈ raw, receipt ∈ live ∨
      Nonempty (PermanentReceiptConflict image choreo guardEff receipt))
    (bodyChecked : guardLinearRollResetCertificate image live oldScope role actor = true)
    (routeChecked : guardRouteResetCertificate image live = true)
    (fixedActor : actor < 256)
    (history : PartitionGuardHistory image choreo session role actor first attempted.before)
    (initial : PartitionBarrier image choreo guardEff role live first)
    (decoded : attempted.ownedFacts? image choreo = some facts)
    (sameRole : facts.resource.role = role) (receiving : facts.side = .receive) :
    attempted.ownedCheck image choreo wire session = false := by
  have preserved := (actual_partition_history_preserves_every_live_receipt_and_permanent_conflict
    complete partition bodyChecked routeChecked fixedActor history initial).1
  have member := complete attempted.event
    (every_decoded_guard_receive_is_in_the_complete_row_population decoded sameRole receiving)
  rcases partition attempted.event member with liveMember | packed
  · cases checked : attempted.ownedCheck image choreo wire session with
    | false => rfl
    | true =>
      have unfinished := checked_physical_transition_requires_an_unfinished_row
        (a_checked_source_commit_has_its_physical_transition (Bool.and_eq_true_iff.mp checked).1)
      have impossible : true = false := (preserved.2.1 _ liveMember).symm.trans unfinished
      cases impossible
  · obtain ⟨conflict⟩ := packed
    exact an_actual_known_conflict_rejects_its_same_raw_owned_row preserved.2.2 decoded conflict

end Hibana.PositiveEntryChoice
