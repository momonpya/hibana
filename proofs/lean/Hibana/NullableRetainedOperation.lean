import Hibana.SourceResumptionProgress

set_option autoImplicit false

namespace Hibana.NullableRetainedOperation
open EndpointDelegation

/-!
Source-level correspondences for an actual retained child during a later
continuation. This module does not change the source unfolding constructors or
admit a nullable capture. Its plan premise is the original, checked
SourceOccurrenceCut, including normalization and the selected resumption guard.

The runtime adapter must separately identify that same child and transport the
actual captured observations. In particular an old child receipt is not an
observation of a new child occurrence, and an unpublished prepared reset cannot
use the old completion bits.
-/

/-- A receive uses the exact receiver carrier and physical actor in its
selected normalized binding. The sender key remains part of the message's
all-used-key entry guard; it is not the local receive carrier. -/
theorem receive_action_has_the_actual_receiver_carrier
    (bindings : List (Nat × Binding)) (event : Nat) (binding : Binding)
    (atEvent : bindings.find? (fun row => row.1 == event) = some (event, binding))
    (wireDirection : binding.message.sender ≠ binding.message.receiver) :
    action? bindings ⟨event, .receive⟩ = some
      ⟨binding.receiverActor, binding.message.receiver, .receive⟩ := by
  simp [action?, atEvent, wireDirection]

/-- The analogous SEND carrier is the selected binding's sender key. This
does not replace any required ownership or actual receiver checks. -/
theorem send_action_has_the_actual_sender_carrier
    (bindings : List (Nat × Binding)) (event : Nat) (binding : Binding)
    (atEvent : bindings.find? (fun row => row.1 == event) = some (event, binding))
    (wireDirection : binding.message.sender ≠ binding.message.receiver) :
    action? bindings ⟨event, .send⟩ = some
      ⟨binding.senderActor, binding.message.sender, .send⟩ := by
  simp [action?, atEvent, wireDirection]

/-- The existing selected-anchor rule quantifies every full key used by this
actual operation. It cannot be replaced by a test of only the local carrier or
by the entry owner of a different enclosing roll. -/
theorem retained_operation_keeps_every_used_entry_owner
    {source : Source} (plan : SourceOccurrenceCut source)
    (resumed : SourceResumption)
    (present : resumed ∈ plan.unfolding.resumptions 0)
    (event bodyStart first : Nat) (binding : Binding) (anchor : List Nat)
    (active : (event, binding) ∈ plan.path.bindings)
    (inside : event ∈ resumed.body)
    (bodyHead : resumed.body.head? = some bodyStart)
    (anchored : resumed.anchor = some anchor)
    (anchorHead : anchor.head? = some first) :
    ∀ key ∈ (Source.send binding.message).uses,
      sourceOwnerBefore plan.normalized.issuance plan.path.bindings first key =
        sourceOwnerBefore plan.normalized.issuance plan.path.bindings bodyStart key := by
  intro key used
  exact a_resumed_operation_preserves_its_selected_entry_owners plan resumed
    present active inside bodyHead anchored anchorHead used

/-- Original retained progress adds an outgoing-tail requirement after this
actor has committed an entry in its current child. Pure source parallelism
does not remove that requirement. All positions are in the same accepted
expansion and the same selected resumption, not matched by source ordinal. -/
theorem a_committed_current_child_orders_its_outgoing_tail
    {source : Source} (plan : SourceOccurrenceCut source)
    (resumed : SourceResumption)
    (present : resumed ∈ plan.unfolding.resumptions 0)
    (before entered : ActionId) (after actor : Nat)
    (beforeInside : before.event ∈ resumed.body)
    (beforeEarlier : ∀ target ∈ resumed.tail, before.event < target)
    (tail : after ∈ resumed.tail)
    (enteredInside : entered.event ∈ resumed.body)
    (enteredEarlier : ∀ target ∈ resumed.tail, entered.event < target)
    (enteredPresent : .committed entered ∈ sourceVisitPoints plan.path.bindings)
    (enteredActor : occurrenceActor? plan (.committed entered) = some actor)
    (beforeActor : occurrenceActor? plan (.committed before) = some actor)
    (afterActor : occurrenceActor? plan (.accepted after) = some actor)
    (enteredObserved : plan.observed (.committed entered) = true) :
    plan.resumptionDepends plan.observed (.committed before) (.accepted after) = true := by
  have enteredLocal : .committed entered ∈ occurrenceLocalDomain plan actor := by
    exact List.mem_filter.mpr ⟨enteredPresent, decide_eq_true enteredActor⟩
  have sameActorBool : ((some actor : Option Nat) == some actor) = true := by
    change (actor == actor) = true
    exact decide_eq_true (Eq.refl actor)
  simp only [SourceOccurrenceCut.resumptionDepends, afterActor, beforeActor,
    sameActorBool, Bool.true_and]
  apply List.any_eq_true.mpr
  refine ⟨resumed, present, ?_⟩
  change (((resumed.body.contains before.event &&
      resumed.tail.all (fun target => decide (before.event < target))) &&
      resumed.tail.contains after) &&
    (occurrenceLocalDomain plan actor).any (fun point =>
      (match point with
      | .accepted _ => false
      | .committed action => resumed.body.contains action.event &&
          resumed.tail.all (fun target => decide (action.event < target))) &&
        plan.observed point)) = true
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr beforeInside,
      List.all_eq_true.mpr (fun target member => decide_eq_true (beforeEarlier target member))⟩,
      List.contains_iff_mem.mpr tail⟩, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨.committed entered, enteredLocal, ?_⟩
  change ((resumed.body.contains entered.event &&
      resumed.tail.all (fun target => decide (entered.event < target))) &&
      plan.observed (.committed entered)) = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr enteredInside,
      List.all_eq_true.mpr (fun target member => decide_eq_true (enteredEarlier target member))⟩,
      enteredObserved⟩

/-- Applying the original resumption query requires the exact current point.
This covers an outgoing continuation wire as well as a later resource return.
The original source/actor query must produce the dependency above. -/
theorem a_ready_outgoing_tail_observed_its_current_child_point
    {source : Source} (plan : SourceOccurrenceCut source)
    (before : ActionId) (after : Nat)
    (actual : .committed before ∈ sourceVisitPoints plan.path.bindings)
    (depends : plan.resumptionDepends plan.observed
      (.committed before) (.accepted after) = true)
    (ready : plan.resumptionReady (.accepted after) = true) :
    plan.observed (.committed before) = true := by
  have required := List.all_eq_true.mp ready (.committed before) actual
  simpa [depends] using required

/-- The extra retained-progress rule applies to outgoing acceptance. It does
not add that same outgoing dependency to an incoming receipt. Ordinary source
readiness, actual acceptance and all entry-owner checks still remain. -/
theorem an_incoming_receipt_has_no_outgoing_resumption_dependency
    {source : Source} (plan : SourceOccurrenceCut source) (received : ActionId) :
    plan.resumptionReady (.committed received) = true := by
  apply List.all_eq_true.mpr
  intro point _
  cases point <;> simp [SourceOccurrenceCut.resumptionDepends]

/-- A child placed alongside only a continuation wire still precedes the
actual subsequent join. The enclosing source and original normalization must
separately establish that this placement is a permitted retained unfolding. -/
theorem a_child_before_the_join_precedes_the_following_send
    (child continuation : Source) (following : Message) (event : Nat)
    (inside : event < child.eventCount) :
    Source.before (.seq (.par child continuation) (.send following)) event
      (child.eventCount + continuation.eventCount) = true := by
  have beforeJoin : event < child.eventCount + continuation.eventCount := by omega
  simp [Source.before, Source.eventCount, beforeJoin]

/-- Derive the actor-local dependency from the original join and actual
selected actions. A receipt at another actor does not satisfy this premise. -/
theorem a_current_child_receipt_at_the_returning_actor_orders_the_return
    (child continuation : Source) (following : Message)
    (bindings : List (Nat × Binding)) (event actor : Nat)
    (receivedCarrier sendingCarrier : EndpointKey)
    (inside : event < child.eventCount)
    (actualReceive : action? bindings ⟨event, .receive⟩ =
      some ⟨actor, receivedCarrier, .receive⟩)
    (actualSend : action? bindings
      ⟨child.eventCount + continuation.eventCount, .send⟩ =
      some ⟨actor, sendingCarrier, .send⟩) :
    precedes (.seq (.par child continuation) (.send following)) bindings
      ⟨event, .receive⟩
      ⟨child.eventCount + continuation.eventCount, .send⟩ = true := by
  have beforeJoin := Nat.lt_of_lt_of_le inside
    (Nat.le_add_right child.eventCount continuation.eventCount)
  have actors : (actor == actor) = true := decide_eq_true (Eq.refl actor)
  have events : (event == child.eventCount + continuation.eventCount) = false :=
    decide_eq_false (Nat.ne_of_lt beforeJoin)
  unfold precedes
  rw [actualReceive, actualSend]
  change (actor == actor &&
    (if event == child.eventCount + continuation.eventCount
      then Side.receive == Side.send && Side.send == Side.receive
      else Source.before (.seq (.par child continuation) (.send following)) event
        (child.eventCount + continuation.eventCount))) = true
  rw [actors, events]
  exact a_child_before_the_join_precedes_the_following_send
    child continuation following event inside

/-- Readiness of the actual return requires this exact current receipt. The
premise is an edge in the accepted expanded source, not an old positive
source-prefix order that nullable continuation semantics may discharge. -/
theorem an_admitted_return_has_its_current_child_receipt
    {source : Source} (plan : SourceOccurrenceCut source) (receipt returned : Nat)
    (ordered : precedes plan.expanded plan.path.bindings
      ⟨receipt, .receive⟩ ⟨returned, .send⟩ = true)
    (enabled : plan.ready (.accepted returned) = true) :
    plan.observed (.committed ⟨receipt, .receive⟩) = true := by
  obtain ⟨next, step⟩ := a_checked_source_occurrence_has_its_exact_transition
    plan (.accepted returned) enabled
  cases step with
  | advance _ _ ready =>
      exact ready _ (SourcePointEdge.ordered ordered)

/-- An old receipt, an old outer completion or an accepted but undelivered
current reply cannot substitute for the missing current occurrence. -/
theorem a_missing_current_receipt_refuses_the_return
    {source : Source} (plan : SourceOccurrenceCut source) (receipt returned : Nat)
    (ordered : precedes plan.expanded plan.path.bindings
      ⟨receipt, .receive⟩ ⟨returned, .send⟩ = true)
    (missing : plan.observed (.committed ⟨receipt, .receive⟩) = false) :
    plan.ready (.accepted returned) = false := by
  cases ready : plan.ready (.accepted returned) with
  | false => rfl
  | true =>
      have required := an_admitted_return_has_its_current_child_receipt
        plan receipt returned ordered ready
      rw [missing] at required
      contradiction

end Hibana.NullableRetainedOperation
