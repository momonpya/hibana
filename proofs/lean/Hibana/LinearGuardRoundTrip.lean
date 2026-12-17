import Hibana.PositiveEntrySelector
import Hibana.PublicAdmissionCustody

namespace Hibana.PositiveEntrySelector
open EndpointDelegation EndpointTransfer

-- Use the existing lawful Boolean equality directly. The generic ReflBEq
-- search also finds an order-derived instance with Classical.choice in Lean
-- 4.30; that instance is unnecessary for this constructive equality fact.
private theorem natural_self_equality (value : Nat) : (value == value) = true :=
  beq_iff_eq.mpr rfl

/-- An immutable transfer occurrence, copied from a source atom and its solved
actor binding. These fields are not resident ownership or progress state. -/
structure GuardTransfer where
  event : Nat
  senderView : Nat
  receiverView : Nat
  senderActor : Nat
  receiverActor : Nat
  deriving DecidableEq, Repr

/-- A deliberately small source fragment: exactly one real outward transfer
and its real return. The two carriers are the same logical Endpoint views in
both directions. Both source occurrences precede the guard, in a linear body.
The caller must separately establish that this list is the complete list of G
transfers in that body and that its source order is mandatory. -/
def oneRoundTrip (home away homeView awayView guard : Nat)
    (moves : List GuardTransfer) : Bool :=
  match moves with
  | [outward, returned] =>
      home != away && homeView != awayView &&
      outward.senderActor == home && outward.receiverActor == away &&
      outward.senderView == homeView && outward.receiverView == awayView &&
      returned.senderActor == away && returned.receiverActor == home &&
      returned.senderView == awayView && returned.receiverView == homeView &&
      outward.event < returned.event && returned.event < guard
  | _ => false

theorem accepted_round_trip_has_exactly_two_ordered_transfers
    {home away homeView awayView guard : Nat} {moves : List GuardTransfer}
    (accepted : oneRoundTrip home away homeView awayView guard moves = true) :
    ∃ outward returned, moves = [outward, returned] ∧ home ≠ away ∧ homeView ≠ awayView ∧
      outward.senderActor = home ∧ outward.receiverActor = away ∧
      outward.senderView = homeView ∧ outward.receiverView = awayView ∧
      returned.senderActor = away ∧ returned.receiverActor = home ∧
      returned.senderView = awayView ∧ returned.receiverView = homeView ∧
      outward.event < returned.event ∧ returned.event < guard := by
  cases moves with
  | nil => simp [oneRoundTrip] at accepted
  | cons outward tail =>
    cases tail with
    | nil => simp [oneRoundTrip] at accepted
    | cons returned tail =>
      cases tail with
      | cons => simp [oneRoundTrip] at accepted
      | nil =>
        refine ⟨outward, returned, rfl, ?_⟩
        simpa only [oneRoundTrip, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
          decide_eq_true_eq, and_assoc] using accepted

theorem accepted_round_trip_has_only_its_final_incoming_transfer
    {home away homeView awayView guard : Nat} {moves : List GuardTransfer}
    (accepted : oneRoundTrip home away homeView awayView guard moves = true) :
    ∃ returned, returned ∈ moves ∧ returned.receiverActor = home ∧
      returned.receiverView = homeView ∧ returned.event < guard ∧
      ∀ incoming ∈ moves, incoming.receiverActor = home → incoming = returned := by
  obtain ⟨outward, returned, rfl, different, _, outHome, outAway, _, _,
    backAway, backHome, _, backView, _, before⟩ :=
    accepted_round_trip_has_exactly_two_ordered_transfers accepted
  refine ⟨returned, by simp, backHome, backView, before, ?_⟩
  intro incoming member recipient
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl
  · exact False.elim (different (recipient.symm.trans outAway))
  · rfl

/-- A body may also use G locally without transferring it at all. There is no
body receipt to exclude in that simpler case. This preserves actual FILE
retirement as a possible guard rather than demanding an artificial loan. -/
def linearGuardPath (home away homeView awayView guard : Nat)
    (moves : List GuardTransfer) : Bool :=
  moves.isEmpty || oneRoundTrip home away homeView awayView guard moves

theorem accepted_linear_guard_path_is_empty_or_one_real_round_trip
    {home away homeView awayView guard : Nat} {moves : List GuardTransfer}
    (accepted : linearGuardPath home away homeView awayView guard moves = true) :
    moves = [] ∨ oneRoundTrip home away homeView awayView guard moves = true := by
  cases moves with
  | nil => exact .inl rfl
  | cons head tail =>
    exact .inr (by simpa only [linearGuardPath, List.isEmpty_cons, Bool.false_or] using accepted)

theorem a_body_without_guard_transfers_has_no_incoming_guard_transfer
    {moves : List GuardTransfer} (empty : moves = []) (incoming : GuardTransfer) :
    incoming ∉ moves := by simp only [empty, List.mem_nil_iff, not_false_eq_true]

/-- At the actual sealing of the guard payload, no older return of this same
physical binding can also be queued. This uses value custody, not raw issued
headers or the timing of sender publication. -/
theorem actual_guard_payload_excludes_an_old_in_flight_return
    {View Frame : Type} {initialValue guardValue : View}
    {before : Observation View Frame}
    (execution : Execution (initial initialValue) before)
    (payload : guardValue ∈ before.usable) : before.inFlight = [] := by
  apply application_value_and_in_flight_receipt_are_exclusive execution
  intro empty
  simp only [empty, List.mem_nil_iff] at payload

/-- Extract the existing current-visit requirement. A checked physical commit
cannot use an already-completed row without a separate admitted reentry. -/
theorem checked_physical_transition_requires_an_unfinished_row
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    (checked : sample.transitionCheck image choreo = true) :
    sample.before.doneState.done sample.event = false := by
  unfold ActorCommitObservation.transitionCheck at checked
  have checked := (Bool.and_eq_true_iff.mp checked).1
  cases dataAt : image.decodeActorOrder? choreo with
  | none => simp [dataAt] at checked
  | some data =>
    cases pathAt : data.normalized.paths[sample.pathIndex]? with
    | none => simp [dataAt, pathAt] at checked
    | some path =>
      cases rowAt : data.rows[sample.event]? with
      | none => simp [dataAt, pathAt, rowAt] at checked
      | some row =>
        cases bindingAt : path.bindings.find? (fun binding => binding.1 == row.actionId.event) with
        | none => simp [dataAt, pathAt, rowAt, bindingAt] at checked
        | some binding =>
          simp only [dataAt, pathAt, rowAt, bindingAt, Bool.and_eq_true] at checked
          have unfinished := beq_iff_eq.mp checked.2.2.2.2.1.1
          change sample.before.progress[sample.event]?.getD false = false
          rw [unfinished]
          rfl

theorem a_done_receipt_cannot_be_committed_again_without_reentry
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    (done : sample.before.doneState.done sample.event = true) :
    sample.transitionCheck image choreo = false := by
  cases checked : sample.transitionCheck image choreo with
  | false => rfl
  | true =>
    have unfinished := checked_physical_transition_requires_an_unfinished_row checked
    simp only [done, Bool.true_eq_false] at unfinished

theorem checked_physical_transition_preserves_completed_receipts
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    (checked : sample.transitionCheck image choreo = true) {receipt : Nat}
    (done : sample.before.doneState.done receipt = true) :
    sample.after.doneState.done receipt = true := by
  obtain ⟨current, others⟩ := a_checked_physical_transition_marks_exactly_its_event checked
  by_cases same : receipt = sample.event
  · simpa only [same] using current
  · exact (others receipt same).trans done

/-- The received G row is an actual source predecessor of the checked guard
at this same actor. Static preorder alone is not this membership premise. -/
theorem checked_guard_has_completed_its_same_actor_incoming_rows
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {data : DecodedActorOrder} {path : NormalizedPath} {receipt : Nat}
    (checked : sample.check image choreo = true)
    (decoded : image.decodeActorOrder? choreo = some data)
    (pathAt : data.normalized.paths[sample.pathIndex]? = some path)
    (predecessor : receipt ∈ data.sourcePredecessors path sample.event) :
    sample.after.doneState.done receipt = true := by
  obtain ⟨_, actual, actualPath, row, binding, actualAt, actualPathAt,
    _, _, _, _, _, predecessors, _⟩ := accepted_actor_commit_matches_source_progress checked
  have sameData : actual = data := Option.some.inj (actualAt.symm.trans decoded)
  subst actual
  have samePath : actualPath = path := Option.some.inj (actualPathAt.symm.trans pathAt)
  subst actualPath
  exact checked_physical_transition_preserves_completed_receipts
    (a_checked_source_commit_has_its_physical_transition checked)
    (List.all_eq_true.mp predecessors receipt predecessor)

/-- A proof observation of existing header and done bits. No new runtime
record, counter, logical permit, or future-publication ordering is introduced. -/
def receiptBarrier (role : Nat) (incoming : List Nat)
    (snapshot : ActorProgressObservation) : Prop :=
  observedResourceTag? snapshot role = none ∧
    ∀ receipt ∈ incoming, snapshot.doneState.done receipt = true

/-- Complete immutable receive-row population, including all normalized source
paths. This proof definition is not emitted as a new runtime table. A source
certificate must place every member before the guard; excluding merely an
observed or convenient subset would not establish the barrier. -/
def allGuardReceiveRows (image : RustDescriptorImage) (choreo : Choreo)
    (role : Nat) : List Nat :=
  match image.decodeActorOrder? choreo with
  | none => []
  | some data =>
    (List.range data.normalized.paths.length).flatMap fun path =>
      (List.range data.rows.length).filter fun event =>
        (image.ownedSourceFacts? choreo path event).any fun facts =>
          facts.resource.role == role && decide (facts.side = .receive)

theorem every_decoded_guard_receive_is_in_the_complete_row_population
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {facts : OwnedCommitFacts} {role : Nat}
    (decoded : sample.ownedFacts? image choreo = some facts)
    (same : facts.resource.role = role) (receiving : facts.side = .receive) :
    sample.event ∈ allGuardReceiveRows image choreo role := by
  have sourceAt := decoded_owned_commit_retains_its_source_facts decoded
  obtain ⟨data, path, row, entry, dataAt, pathAt, rowAt, _, _, _, _⟩ :=
    decoded_owned_source_facts_retain_the_exact_source_row sourceAt
  simp only [allGuardReceiveRows, dataAt]
  apply List.mem_flatMap.mpr
  refine ⟨sample.pathIndex, List.mem_range.mpr (List.getElem?_eq_some_iff.mp pathAt).1, ?_⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp rowAt).1, ?_⟩
  simp only [sourceAt, Option.any_some, OwnedCommitFacts.sourceFacts, same,
    receiving, natural_self_equality, decide_true, Bool.and_self]

theorem same_actor_source_order_is_an_actual_local_predecessor
    {data : DecodedActorOrder} {path : NormalizedPath} {earlier later : DecodedActorRow}
    {left right : EndpointDelegation.Action}
    (earlierActive : earlier ∈ data.activeRows path)
    (laterActive : later ∈ data.activeRows path)
    (leftAt : action? path.bindings earlier.actionId = some left)
    (rightAt : action? path.bindings later.actionId = some right)
    (actor : left.actor = right.actor)
    (different : earlier.actionId.event ≠ later.actionId.event)
    (order : data.source.before earlier.actionId.event later.actionId.event = true) :
    earlier.eventId ∈ data.sourcePredecessors path later.eventId := by
  apply List.mem_filterMap.mpr
  refine ⟨earlier, earlierActive, ?_⟩
  have relation : precedes data.source path.bindings earlier.actionId later.actionId = true := by
    simp only [precedes, leftAt, rightAt, actor, natural_self_equality,
      beq_eq_false_iff_ne.mpr different, Bool.false_eq_true, if_false, Bool.true_and, order]
  have afterExists : (data.activeRows path).any (fun after =>
      after.eventId == later.eventId &&
        precedes data.source path.bindings earlier.actionId after.actionId) = true :=
    List.any_eq_true.mpr ⟨later, laterActive, by simp only [natural_self_equality, relation, Bool.and_self]⟩
  simp only [afterExists, if_true]

/-- Header changes are classified from the checked exact source payload.
All receives of G must be included in the immutable incoming-row list. This
completeness is the remaining source-table correspondence obligation, not a
claim that arbitrary source IDs imply chronological order. -/
theorem checked_owned_commit_cannot_introduce_a_protected_guard
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session role : Nat} {facts : OwnedCommitFacts}
    {incoming : List Nat}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (complete : facts.resource.role = role → facts.side = .receive → sample.event ∈ incoming)
    (barrier : receiptBarrier role incoming sample.before) :
    observedResourceTag? sample.after role = none := by
  by_cases same : role = facts.resource.role
  · cases sideAt : facts.side with
    | send =>
      obtain ⟨_, _, _, absent⟩ := checked_owned_send_retires_its_exact_observed_tag checked decoded sideAt
      simpa only [same] using absent
    | receive =>
      have member := complete same.symm sideAt
      have done := barrier.2 sample.event member
      have ordinary := (Bool.and_eq_true_iff.mp checked).1
      have impossible := checked_physical_transition_requires_an_unfinished_row
        (a_checked_source_commit_has_its_physical_transition ordinary)
      simp only [done, Bool.true_eq_false] at impossible
    | «local» =>
      have changed := (checked_owned_commit_has_its_exact_resource_header_change checked decoded).2.2
      cases found : observedActorView? sample.before facts.resource.role <;>
        simp [observedViewCommitMatches, found, sideAt] at changed
  · exact (checked_owned_commit_preserves_other_resource_tags checked decoded same).trans barrier.1

theorem checked_owned_commit_preserves_the_receipt_barrier
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session role : Nat} {facts : OwnedCommitFacts}
    {incoming : List Nat}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (complete : facts.resource.role = role → facts.side = .receive → sample.event ∈ incoming)
    (barrier : receiptBarrier role incoming sample.before) :
    receiptBarrier role incoming sample.after := by
  refine ⟨checked_owned_commit_cannot_introduce_a_protected_guard checked decoded complete barrier, ?_⟩
  intro receipt member
  exact checked_physical_transition_preserves_completed_receipts
    (a_checked_source_commit_has_its_physical_transition (Bool.and_eq_true_iff.mp checked).1)
    (barrier.2 receipt member)

theorem checked_owned_commit_preserves_the_complete_receive_barrier
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session role : Nat} {facts : OwnedCommitFacts}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (barrier : receiptBarrier role (allGuardReceiveRows image choreo role) sample.before) :
    receiptBarrier role (allGuardReceiveRows image choreo role) sample.after :=
  checked_owned_commit_preserves_the_receipt_barrier checked decoded
    (every_decoded_guard_receive_is_in_the_complete_row_population decoded) barrier

/-- Source analysis may permit a reset only when it misses all incoming rows,
or the reset checks the same positive G entry. This is an erased implication
about the unchanged runtime check, not a second live reset policy. -/
theorem an_absent_guard_prevents_resetting_its_protected_receipts
    {before base : ActorProgressObservation} {role reference : Nat}
    {incoming : List Nat} {entries : List (Nat × Nat)} {columns : DecodedProgramColumns}
    (barrier : receiptBarrier role incoming before)
    (headers : observedResourceTag? base role = observedResourceTag? before role)
    (reset : (∀ receipt ∈ incoming, base.doneState.done receipt = before.doneState.done receipt) ∨
      observedEntryHeadersMatch before columns entries = true)
    (member : (role, reference) ∈ entries)
    (resolved : columns.selectedActor? before.doneState.selected reference = some before.actor) :
    receiptBarrier role incoming base := by
  refine ⟨headers.trans barrier.1, ?_⟩
  rcases reset with unchanged | checked
  · intro receipt actual
    exact (unchanged receipt actual).trans (barrier.2 receipt actual)
  · have absent := missing_tag_has_no_issued_view barrier.1
    have present := required_local_entry_is_issued member resolved checked
    simp only [absent, Bool.false_eq_true] at present

/-- The guard's real local send supplies absence and its source-checked
predecessor set supplies completion. A raw accepted sender witness is not a
substitute for this checked commit. -/
theorem checked_guard_establishes_the_receipt_barrier
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session : Nat} {facts : OwnedCommitFacts}
    {data : DecodedActorOrder} {path : NormalizedPath} {incoming : List Nat}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (sending : facts.side = .send)
    (dataAt : image.decodeActorOrder? choreo = some data)
    (pathAt : data.normalized.paths[sample.pathIndex]? = some path)
    (allBefore : ∀ receipt ∈ incoming, receipt ∈ data.sourcePredecessors path sample.event) :
    receiptBarrier facts.resource.role incoming sample.after := by
  obtain ⟨_, _, _, retired⟩ := checked_owned_send_retires_its_exact_observed_tag checked decoded sending
  refine ⟨retired, ?_⟩
  intro receipt member
  exact checked_guard_has_completed_its_same_actor_incoming_rows
    (Bool.and_eq_true_iff.mp checked).1 dataAt pathAt (allBefore receipt member)

/-- Proof-only coverage of a complete actor suffix. Owned commits retain the
unchanged production checker and decode their real source row. Non-owned
updates preserve G's tag; real retirement can remove it. A prepared reset must
either preserve every incoming row or pass the existing positive-entry check.
The source certificate must establish this reset alternative for every scope
that can clear an incoming row. No constructor assumes `NoGuardAcquisition`. -/
inductive GuardBarrierHistory (image : RustDescriptorImage) (choreo : Choreo) (role : Nat) :
    ActorProgressObservation → ActorProgressObservation → Prop where
  | refl (snapshot) : GuardBarrierHistory image choreo role snapshot snapshot
  | owned {first} (sample : ActorCommitObservation) (wire : OwnedWireObservation)
      (session : Nat) (facts : OwnedCommitFacts)
      (prior : GuardBarrierHistory image choreo role first sample.before)
      (checked : sample.ownedCheck image choreo wire session = true)
      (decoded : sample.ownedFacts? image choreo = some facts) :
      GuardBarrierHistory image choreo role first sample.after
  | preserve {first before after}
      (prior : GuardBarrierHistory image choreo role first before)
      (headers : observedResourceTag? after role = observedResourceTag? before role)
      (progress : ∀ receipt ∈ allGuardReceiveRows image choreo role,
        before.doneState.done receipt = true → after.doneState.done receipt = true) :
      GuardBarrierHistory image choreo role first after
  | retire {first before after}
      (prior : GuardBarrierHistory image choreo role first before)
      (retired : observedResourceTag? after role = none)
      (progress : ∀ receipt ∈ allGuardReceiveRows image choreo role,
        before.doneState.done receipt = true → after.doneState.done receipt = true) :
      GuardBarrierHistory image choreo role first after
  | prepare {first before base}
      (prior : GuardBarrierHistory image choreo role first before)
      (columns : DecodedProgramColumns) (entries : List (Nat × Nat)) (reference : Nat)
      (headers : observedResourceTag? base role = observedResourceTag? before role)
      (reset : (∀ receipt ∈ allGuardReceiveRows image choreo role,
        base.doneState.done receipt = before.doneState.done receipt) ∨
          observedEntryHeadersMatch before columns entries = true)
      (member : (role, reference) ∈ entries)
      (resolved : columns.selectedActor? before.doneState.selected reference = some before.actor) :
      GuardBarrierHistory image choreo role first base

theorem a_checked_guard_suffix_preserves_its_complete_receive_barrier
    {image : RustDescriptorImage} {choreo : Choreo} {role : Nat}
    {first last : ActorProgressObservation}
    (history : GuardBarrierHistory image choreo role first last)
    (initial : receiptBarrier role (allGuardReceiveRows image choreo role) first) :
    receiptBarrier role (allGuardReceiveRows image choreo role) last ∧
      NoGuardAcquisition role first last := by
  induction history with
  | refl => exact ⟨initial, .refl _⟩
  | owned sample wire session facts prior checked decoded ih =>
    have next := checked_owned_commit_preserves_the_complete_receive_barrier checked decoded ih.1
    exact ⟨next, .retire ih.2 next.1⟩
  | preserve prior headers progress ih =>
    exact ⟨⟨headers.trans ih.1.1, fun receipt member => progress receipt member (ih.1.2 receipt member)⟩,
      .preserve ih.2 headers⟩
  | retire prior retired progress ih =>
    exact ⟨⟨retired, fun receipt member => progress receipt member (ih.1.2 receipt member)⟩,
      .retire ih.2 retired⟩
  | prepare prior columns entries reference headers reset member resolved ih =>
    exact ⟨an_absent_guard_prevents_resetting_its_protected_receipts
      ih.1 headers reset member resolved, .preserve ih.2 headers⟩

/-- The prior selector theorem's no-acquisition premise is now derived from
checked done/header transitions and complete immutable receipt coverage. The
remaining implementation obligation is to map the recognized source fragment
to the guard predecessor and reset-coverage premises of this suffix. -/
theorem a_checked_guard_barrier_derives_no_future_guard_acquisition
    {image : RustDescriptorImage} {choreo : Choreo} {role : Nat}
    {first last : ActorProgressObservation}
    (history : GuardBarrierHistory image choreo role first last)
    (initial : receiptBarrier role (allGuardReceiveRows image choreo role) first) :
    NoGuardAcquisition role first last :=
  (a_checked_guard_suffix_preserves_its_complete_receive_barrier history initial).2

end Hibana.PositiveEntrySelector
