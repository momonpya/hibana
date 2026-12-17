import Hibana.LinearGuardRoundTrip

namespace Hibana.PositiveEntrySelector

/-- Erased translation evidence over the complete existing local image. Every
reset range which can clear a G receive row must contain the same fixed G
entry obligation. This is not an extra runtime reset policy or a resident
table. Establishing it from the source recognizer remains a separate compiler
correspondence obligation. -/
def guardResetCertificate (image : RustDescriptorImage) (choreo : Choreo)
    (role actor : Nat) : Bool :=
  match image.decodeRollRows?, image.decodeRollEntryResources? with
  | some rolls, some entries =>
      rolls.all fun roll =>
        if (allGuardReceiveRows image choreo role).any (fun receipt =>
            roll.eventStart ≤ receipt && receipt < roll.eventStart + roll.eventLength) then
          match resolveUnique? (entries.filter fun row => row.1.scope == roll.scope) with
          | some (actual, required) => actual == roll && required.contains (role, actor)
          | none => false
        else true
  | _, _ => false

theorem a_certified_reset_range_that_contains_a_receipt_requires_its_guard
    {image : RustDescriptorImage} {choreo : Choreo} {role actor receipt : Nat}
    {rolls : List DecodedRollRow} {entries : OwnedEntryResources} {roll : DecodedRollRow}
    (checked : guardResetCertificate image choreo role actor = true)
    (rollsAt : image.decodeRollRows? = some rolls)
    (entriesAt : image.decodeRollEntryResources? = some entries)
    (rollMember : roll ∈ rolls)
    (receiptMember : receipt ∈ allGuardReceiveRows image choreo role)
    (inside : roll.eventStart ≤ receipt ∧ receipt < roll.eventStart + roll.eventLength) :
    ∃ required,
      resolveUnique? (entries.filter fun row => row.1.scope == roll.scope) =
        some (roll, required) ∧ (role, actor) ∈ required := by
  simp only [guardResetCertificate, rollsAt, entriesAt] at checked
  have one := List.all_eq_true.mp checked roll rollMember
  have overlaps : (allGuardReceiveRows image choreo role).any (fun event =>
      roll.eventStart ≤ event && event < roll.eventStart + roll.eventLength) = true :=
    List.any_eq_true.mpr ⟨receipt, receiptMember, by simpa using inside⟩
  simp only [overlaps, if_true] at one
  cases entryAt : resolveUnique? (entries.filter fun row => row.1.scope == roll.scope) with
  | none => simp [entryAt] at one
  | some entry =>
      rcases entry with ⟨actual, required⟩
      simp only [entryAt, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at one
      rcases one with ⟨same, requiredMember⟩
      subst actual
      exact ⟨required, rfl, requiredMember⟩

/-- An actual checked reentry cannot clear a protected G receipt after G's
departure. The result is derived from the production model's prepared range
and entry-header check; it does not assume the generic reset alternative used
by GuardBarrierHistory. -/
theorem an_actual_checked_reentry_cannot_reset_a_protected_guard_receipt
    {sample : ActorReentryCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {role receipt : Nat} {roll : DecodedRollRow} {step : ActorCommitObservation}
    (certificate : guardResetCertificate image choreo role sample.before.actor = true)
    (fixedActor : sample.before.actor < 256)
    (checked : sample.check image choreo = true)
    (prepared : sample.prepared? image choreo = some (roll, step))
    (barrier : receiptBarrier role (allGuardReceiveRows image choreo role) sample.before)
    (member : receipt ∈ allGuardReceiveRows image choreo role) :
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
      obtain ⟨required, requiredAt, requiredMember⟩ :=
        a_certified_reset_range_that_contains_a_receipt_requires_its_guard
          certificate rollsAt entriesAt rollMember member inside
      have selectedAt :
          resolveUnique? (entries.filter fun row => row.1.scope == sample.scope) =
            some (roll, required) := by simpa only [scopeAt] using requiredAt
      have actual : observedEntryHeadersMatch sample.before columns required = true := by
        simpa only [observedRollEntryHeadersMatch, columnsAt, entriesAt, selectedAt] using headers
      have present := required_local_entry_is_issued requiredMember
        (fixed_actor_reference_is_choice_independent columns sample.before.doneState.selected fixedActor)
        actual
      have absent := missing_tag_has_no_issued_view barrier.1
      simp only [absent, Bool.false_eq_true] at present

theorem resetting_outside_a_receipt_preserves_its_actual_done_bit
    (snapshot : ActorProgressObservation) (roll : DecodedRollRow)
    (choices : List (Nat × Option RouteArm)) (receipt : Nat)
    (outside : ¬(roll.eventStart ≤ receipt ∧ receipt < roll.eventStart + roll.eventLength)) :
    (resetObservedActor snapshot roll choices).doneState.done receipt =
      snapshot.doneState.done receipt := by
  have outsideBool :
      (decide (roll.eventStart ≤ receipt) &&
        decide (receipt < roll.eventStart + roll.eventLength)) = false := by
    cases inside : decide (roll.eventStart ≤ receipt) &&
        decide (receipt < roll.eventStart + roll.eventLength) with
    | false => rfl
    | true =>
      exact False.elim (outside ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp inside).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2⟩)
  simp only [resetObservedActor, ActorProgressObservation.doneState,
    ActorProgressObservation.progress, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  cases stepAt : snapshot.steps[receipt]? <;>
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      List.any_nil, Bool.false_eq_true, if_false, outsideBool]

/-- The prepared base of an actual successful reentry retains the complete
receipt barrier. Only immutable image checks, actual source preparation and
the existing positive G entry check occur in the premises. -/
theorem a_certified_actual_reentry_preserves_the_barrier_before_its_commit
    {sample : ActorReentryCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {role : Nat} {roll : DecodedRollRow} {step : ActorCommitObservation}
    (certificate : guardResetCertificate image choreo role sample.before.actor = true)
    (fixedActor : sample.before.actor < 256)
    (checked : sample.check image choreo = true)
    (prepared : sample.prepared? image choreo = some (roll, step))
    (barrier : receiptBarrier role (allGuardReceiveRows image choreo role) sample.before) :
    receiptBarrier role (allGuardReceiveRows image choreo role) step.before := by
  obtain ⟨base, baseAt, sameBase, _, _⟩ :=
    prepared_body_reentry_is_derived_before_commit prepared
  obtain ⟨_, _, _, _, choices, _, _, _, _, _, _, _, reset, _⟩ :=
    prepared_actor_body_source_facts baseAt
  rw [sameBase, reset]
  refine ⟨?_, ?_⟩
  · exact barrier.1
  · intro receipt member
    rw [resetting_outside_a_receipt_preserves_its_actual_done_bit]
    · exact barrier.2 receipt member
    · exact an_actual_checked_reentry_cannot_reset_a_protected_guard_receipt
        certificate fixedActor checked prepared barrier member

theorem a_certified_actual_owned_reentry_cannot_reacquire_the_departed_guard
    {sample : ActorReentryCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session role : Nat}
    {roll : DecodedRollRow} {step : ActorCommitObservation} {facts : OwnedCommitFacts}
    (certificate : guardResetCertificate image choreo role sample.before.actor = true)
    (fixedActor : sample.before.actor < 256)
    (checked : sample.ownedCheck image choreo wire session = true)
    (prepared : sample.prepared? image choreo = some (roll, step))
    (decoded : step.ownedFacts? image choreo = some facts)
    (barrier : receiptBarrier role (allGuardReceiveRows image choreo role) sample.before) :
    receiptBarrier role (allGuardReceiveRows image choreo role) sample.after := by
  have ordinary := accepted_owned_body_reentry_also_checks_source_reset checked
  have base := a_certified_actual_reentry_preserves_the_barrier_before_its_commit
    certificate fixedActor ordinary prepared barrier
  have owned : step.ownedCheck image choreo wire session = true := by
    simpa only [ActorReentryCommitObservation.ownedCheck, prepared] using checked
  have next := checked_owned_commit_preserves_the_complete_receive_barrier owned decoded base
  simpa only [(prepared_body_reentry_keeps_its_actual_operation prepared).2.1] using next

end Hibana.PositiveEntrySelector
