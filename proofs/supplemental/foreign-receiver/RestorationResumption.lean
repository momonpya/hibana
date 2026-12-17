import Hibana.ActorReentryCommit
import Hibana.SourceResumptionProgress

/-!
The missing earlier-restoration boundary is separated into three actual checks:
the complete raw transfer catalogue, the same R view's operation lease, and the
current expanded source occurrence's resumption dependency. This module proves
those checks, without declaring that an arbitrary raw source satisfies their
structural correspondence. No runtime state or source event is added.

In particular, a source row number does not identify a rolled occurrence. The
resumption lemmas below use the points of the existing SourceOccurrenceCut.
They do not infer a current return from a previously observed equal FrameLabel.
-/

namespace Hibana.RestorationResumption
open EndpointDelegation

structure RawTransfer where
  event : Nat
  key : EndpointKey
  senderView : EndpointKey
  senderActor : Nat
  receiverActor : Nat
  deriving DecidableEq

/-- Every raw G transfer is inspected, including unselected routes. Conditional
actor references decline the alternative. Earlier incoming G loans at A must
send through the exact queried R view at its original physical owner O. -/
def earlierRestorationsUseR (rows : List RawTransfer) (carrier receiver : EndpointKey)
    (actor owner boundary : Nat) : Bool :=
  rows.all fun row => if row.key = carrier then
    row.senderActor < 256 && row.receiverActor < 256 &&
      (if row.event < boundary && row.receiverActor == actor then
        row.senderView == receiver && row.senderActor == owner
      else true)
    else true

theorem every_earlier_raw_restoration_uses_the_exact_R_view
    {rows : List RawTransfer} {carrier receiver : EndpointKey}
    {actor owner boundary : Nat} {row : RawTransfer}
    (checked : earlierRestorationsUseR rows carrier receiver actor owner boundary = true)
    (member : row ∈ rows) (same : row.key = carrier)
    (earlier : row.event < boundary) (incoming : row.receiverActor = actor) :
    row.senderView = receiver ∧ row.senderActor = owner := by
  have one := List.all_eq_true.mp checked row member
  have relevant : (decide (row.event < boundary) && row.receiverActor == actor) = true := by
    simp only [earlier, decide_true, incoming, beq_self_eq_true, Bool.and_self]
  have field : (if (decide (row.event < boundary) && row.receiverActor == actor) = true
      then row.senderView == receiver && row.senderActor == owner else true) = true :=
    (Bool.and_eq_true_iff.mp (by simpa only [same, ite_true] using one)).2
  simpa only [relevant, if_true, Bool.and_eq_true, beq_iff_eq] using field

theorem the_raw_sender_check_survives_every_arm_selection
    {rows selected : List RawTransfer} {carrier receiver : EndpointKey}
    {actor owner boundary : Nat}
    (checked : earlierRestorationsUseR rows carrier receiver actor owner boundary = true)
    (included : ∀ row ∈ selected, row ∈ rows) :
    earlierRestorationsUseR selected carrier receiver actor owner boundary = true := by
  apply List.all_eq_true.mpr
  intro row member
  exact List.all_eq_true.mp checked row (included row member)

theorem an_unrelated_earlier_carrier_declines_the_alternative
    {rows : List RawTransfer} {carrier receiver : EndpointKey}
    {actor owner boundary : Nat} {row : RawTransfer}
    (member : row ∈ rows) (same : row.key = carrier)
    (earlier : row.event < boundary) (incoming : row.receiverActor = actor)
    (unrelated : row.senderView ≠ receiver) :
    earlierRestorationsUseR rows carrier receiver actor owner boundary ≠ true := by
  intro checked
  exact unrelated (every_earlier_raw_restoration_uses_the_exact_R_view
    checked member same earlier incoming).1

theorem a_conditional_carrier_transfer_declines_the_alternative
    {rows : List RawTransfer} {carrier receiver : EndpointKey}
    {actor owner boundary : Nat} {row : RawTransfer}
    (member : row ∈ rows) (same : row.key = carrier)
    (conditional : 256 ≤ row.senderActor ∨ 256 ≤ row.receiverActor) :
    earlierRestorationsUseR rows carrier receiver actor owner boundary ≠ true := by
  intro checked
  have one := List.all_eq_true.mp checked row member
  have fixed := (Bool.and_eq_true_iff.mp
    (by simpa only [same, ite_true] using one)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fixed
  rcases conditional with sender | receiver <;> omega

/-- Literal all-slot preflight of reserve_transfer_out. A pending send through
R keeps R's carrier slot busy; R cannot simultaneously become another send's
owned payload, even between transport acceptance and sender publication. -/
def payloadSlotsIdle (slots : List PublicOperationPhase) : Bool :=
  slots.all fun phase => decide (phase = .idle)

theorem a_pending_send_prevents_transferring_its_carrier_as_a_payload
    {slots : List PublicOperationPhase} {phase : PublicOperationPhase}
    (member : phase ∈ slots) (pending : phase = .send ∨ phase = .branchSend) :
    payloadSlotsIdle slots = false := by
  cases checked : payloadSlotsIdle slots with
  | false => rfl
  | true =>
      have idle := of_decide_eq_true (List.all_eq_true.mp checked phase member)
      rcases pending with rfl | rfl <;> contradiction

theorem a_send_slot_cannot_be_acquired_as_an_owned_payload :
    (transitionPublicOperation .send .beginSendPayload).lease = .rejected := rfl

theorem a_branch_send_slot_cannot_be_acquired_as_an_owned_payload :
    (transitionPublicOperation .branchSend .beginSendPayload).lease = .rejected := rfl

theorem an_absent_R_view_cannot_publish_the_old_R_carried_loan
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    (absent : sample.before.viewIssued sample.view = false) :
    sample.check image choreo = false := by
  cases checked : sample.check image choreo with
  | false => rfl
  | true =>
      have issued : sample.before.viewIssued sample.view = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
      simp only [absent, Bool.false_eq_true] at issued

/-- These definitions expose, without changing, the private helpers of the
existing resumption query. The tail bound retains the exact expanded interval. -/
def inCurrentBody (scope : SourceResumption) (event : Nat) : Bool :=
  scope.body.contains event && scope.tail.all (event < ·)

def committedInCurrentBody (scope : SourceResumption) : SourcePoint → Bool
  | .accepted _ => false
  | .committed action => inCurrentBody scope action.event

theorem a_transport_acceptance_alone_is_not_a_committed_body_operation
    (scope : SourceResumption) (event : Nat) :
    committedInCurrentBody scope (.accepted event) = false := rfl

/-- Starting this actual retained visit at O makes every selected O operation
in that same body a prerequisite of the later outgoing R continuation. The
return is the exact expanded receive point, not a static label or visit count. -/
theorem a_committed_old_loan_requires_its_current_return_before_R_departure
    {source : Source} (plan : SourceOccurrenceCut source)
    {scope : SourceResumption} {loan returned : ActionId} {departure owner : Nat}
    (scopePresent : scope ∈ plan.unfolding.resumptions 0)
    (loanLocal : .committed loan ∈ occurrenceLocalDomain plan owner)
    (loanInside : inCurrentBody scope loan.event = true)
    (loanCommitted : plan.observed (.committed loan) = true)
    (returnInside : inCurrentBody scope returned.event = true)
    (returnLocal : occurrenceActor? plan (.committed returned) = some owner)
    (inTail : scope.tail.contains departure = true)
    (departureLocal : occurrenceActor? plan (.accepted departure) = some owner) :
    plan.resumptionDepends plan.observed (.committed returned) (.accepted departure) = true := by
  unfold SourceOccurrenceCut.resumptionDepends
  simp only [departureLocal, returnLocal, beq_self_eq_true, Bool.true_and]
  apply List.any_eq_true.mpr
  refine ⟨scope, scopePresent, ?_⟩
  change (inCurrentBody scope returned.event && scope.tail.contains departure &&
    (occurrenceLocalDomain plan owner).any (fun point =>
      committedInCurrentBody scope point && plan.observed point)) = true
  simp only [returnInside, inTail, Bool.true_and]
  apply List.any_eq_true.mpr
  exact ⟨.committed loan, loanLocal, by
    simp only [committedInCurrentBody, loanInside, loanCommitted, Bool.and_self]⟩

theorem an_admitted_R_departure_has_the_actual_current_G_return
    {source : Source} {plan : SourceOccurrenceCut source}
    {returned : ActionId} {departure : Nat}
    (returnPresent : .committed returned ∈ sourceVisitPoints plan.path.bindings)
    (required : plan.resumptionDepends plan.observed
      (.committed returned) (.accepted departure) = true)
    (ready : plan.resumptionReady (.accepted departure) = true) :
    plan.observed (.committed returned) = true := by
  have one := List.all_eq_true.mp ready (.committed returned) returnPresent
  simpa only [required, Bool.not_true, Bool.false_or] using one

theorem an_unreceived_current_return_blocks_R_departure_even_if_old_labels_match
    {source : Source} {plan : SourceOccurrenceCut source}
    {returned : ActionId} {departure : Nat}
    (returnPresent : .committed returned ∈ sourceVisitPoints plan.path.bindings)
    (required : plan.resumptionDepends plan.observed
      (.committed returned) (.accepted departure) = true)
    (pending : plan.observed (.committed returned) = false) :
    plan.resumptionReady (.accepted departure) = false := by
  cases ready : plan.resumptionReady (.accepted departure) with
  | false => rfl
  | true =>
      have observed := an_admitted_R_departure_has_the_actual_current_G_return
        returnPresent required ready
      simp only [pending, Bool.false_eq_true] at observed

theorem this_return_obligation_uses_only_Os_own_observations
    {source : Source} (plan : SourceOccurrenceCut source)
    (points : List SourcePoint) (departure owner : Nat)
    (atOwner : occurrenceActor? plan (.accepted departure) = some owner) :
    (occurrenceCut plan points).resumptionReady (.accepted departure) =
      (occurrenceCut plan (occurrenceLocalHistory plan owner points)).resumptionReady
        (.accepted departure) :=
  a_resumption_query_uses_only_its_actor_history plan points (.accepted departure) atOwner

end Hibana.RestorationResumption
