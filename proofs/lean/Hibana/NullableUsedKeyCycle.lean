import Hibana.NullableRetainedOperation
import Hibana.NullableTransferCut

set_option autoImplicit false

namespace Hibana.NullableUsedKeyCycle
open EndpointDelegation NullableRetainedOperation
open NullableTransferCut

/-!
An explicit necessity cycle at one fixed current-child/current-continuation
cut. This does not construct a SourceOccurrenceCut for the unqualified Trial
SEND, or prove that every source unfolding is impossible. The source adapter
below keeps the original ready/resumptionReady checks. The real affine-value
restoration premise is separate and must come from actual custody and the
complete relevant transfer catalogue, not from a queued transfer's SEND.

All site numbers are positions in one common checked expanded layout. An
adapter must preserve full occurrence identity when choosing those positions;
original source ordinals or old completed-child rows cannot be substituted.
The observation functions in this file are proof interpretations, not new
application flags, credits or resident owner tables.
-/

inductive Need where
  | restored
  | extraAccepted
  | extraReceived
  | replyAccepted
  | replyReceived
  | returned
  deriving DecidableEq, Repr

structure Sites where
  restore : Nat
  extra : Nat
  reply : Nat
  returned : Nat
  deriving DecidableEq, Repr

def site (sites : Sites) : Need → SourcePoint
  | .restored => .committed ⟨sites.restore, .receive⟩
  | .extraAccepted => .accepted sites.extra
  | .extraReceived => .committed ⟨sites.extra, .receive⟩
  | .replyAccepted => .accepted sites.reply
  | .replyReceived => .committed ⟨sites.reply, .receive⟩
  | .returned => .committed ⟨sites.returned, .receive⟩

def previous : Need → Need
  | .restored => .returned
  | .extraAccepted => .restored
  | .extraReceived => .extraAccepted
  | .replyAccepted => .extraReceived
  | .replyReceived => .replyAccepted
  | .returned => .replyReceived

/-- The one new retained-child obligation is active only after that current
child has actually entered at the outgoing actor. No fresh child means no
extra-receipt prerequisite is introduced for an ordinary continuation. -/
def prerequisite (currentChildEntered : Bool) : Need → Option Need
  | .replyAccepted => if currentChildEntered then some .extraReceived else none
  | node => some (previous node)

theorem an_entered_current_child_closes_the_six_point_cycle (node : Need) :
    prerequisite true node = some (previous node) := by
  cases node <;> rfl

abbrev Observed := SourcePoint → Bool

def mark (observed : Observed) (event : SourcePoint) : Observed :=
  fun point => if point = event then true else observed point

def missing (sites : Sites) (observed : Observed) : Prop :=
  ∀ node, observed (site sites node) = false

/-- Only the displayed necessities are asserted. All ordinary, affine and
source-entry checks remain additional obligations in the concrete execution. -/
def permits (sites : Sites) (currentChildEntered : Bool)
    (observed : Observed) (event : SourcePoint) : Prop :=
  ∀ node, event = site sites node →
    match prerequisite currentChildEntered node with
    | none => True
    | some before => observed (site sites before) = true

def respects (sites : Sites) (currentChildEntered : Bool)
    (observed : Observed) : List SourcePoint → Prop
  | [] => True
  | event :: tail => permits sites currentChildEntered observed event ∧
      respects sites currentChildEntered (mark observed event) tail

def afterWord (observed : Observed) : List SourcePoint → Observed
  | [] => observed
  | event :: tail => afterWord (mark observed event) tail

theorem no_missing_cycle_point_can_be_the_first_new_point
    {sites : Sites} {observed : Observed} {event : SourcePoint}
    (empty : missing sites observed)
    (allowed : permits sites true observed event) :
    ∀ node, event ≠ site sites node := by
  intro node same
  have needed := allowed node same
  rw [an_entered_current_child_closes_the_six_point_cycle] at needed
  change observed (site sites (previous node)) = true at needed
  rw [empty (previous node)] at needed
  contradiction

theorem a_permitted_step_preserves_the_missing_current_cycle
    {sites : Sites} {observed : Observed} {event : SourcePoint}
    (empty : missing sites observed)
    (allowed : permits sites true observed event) :
    missing sites (mark observed event) := by
  intro node
  have different := no_missing_cycle_point_can_be_the_first_new_point empty allowed node
  simp [mark, Ne.symm different, empty node]

/-- Unrelated publications, staging, polls and older receipts cannot provide
the first missing current-cycle point. A real transfer SEND is allowed to be
outside this cycle without being treated as its receive. -/
theorem a_finite_original_continuation_cannot_start_the_missing_cycle
    {sites : Sites} {observed : Observed} {word : List SourcePoint}
    (empty : missing sites observed)
    (original : respects sites true observed word) :
    missing sites (afterWord observed word) := by
  induction word generalizing observed with
  | nil => exact empty
  | cons event tail induction =>
      exact induction
        (a_permitted_step_preserves_the_missing_current_cycle empty original.1)
        original.2

theorem a_distinct_old_receipt_does_not_mark_the_current_occurrence
    (observed : Observed) (old current : SourcePoint) (different : current ≠ old) :
    mark observed old current = observed current := by
  simp [mark, different]

/-- The original affine-value interpreter cannot accept another transfer of
the same value while its current transfer is in flight. -/
theorem an_inflight_value_cannot_be_transferred_again
    (bindings : Rows) (resource : EndpointKey) (event restore sender receiver : Nat) :
    acceptTransfer bindings resource event (.inFlight restore sender receiver) = none := by
  cases found : row? bindings event <;> simp [acceptTransfer, found]

theorem an_inflight_receive_names_that_same_transfer
    {bindings : Rows} {resource : EndpointKey} {event restore sender receiver : Nat}
    {after : Location}
    (actual : receiveTransfer bindings resource event (.inFlight restore sender receiver) =
      some after) : event = restore := by
  cases found : row? bindings event with
  | none => simp [receiveTransfer, found] at actual
  | some binding =>
      have fields : (binding.message.payload = .endpoint resource ∧
          restore = event ∧ sender = binding.senderActor ∧ receiver = binding.receiverActor) ∧
          Location.held binding.receiverActor = after := by
        simpa [receiveTransfer, found] using actual
      exact fields.1.2.1.symm

/-- History of one actual full-key affine value. `keep` overapproximates any
step that leaves this value alone, including sender publication and polls;
it grants no permission and cannot create a holder. Every value-changing
step still uses the original acceptTransfer/receiveTransfer function. -/
inductive ValueHistory (bindings : Rows) (resource : EndpointKey) :
    Location → Location → List SourcePoint → Prop where
  | start (location : Location) : ValueHistory bindings resource location location []
  | keep {initial current : Location} {word : List SourcePoint}
      (prior : ValueHistory bindings resource initial current word) (point : SourcePoint) :
      ValueHistory bindings resource initial current (word ++ [point])
  | accepted {initial before after : Location} {word : List SourcePoint} {event : Nat}
      (prior : ValueHistory bindings resource initial before word)
      (actual : acceptTransfer bindings resource event before = some after) :
      ValueHistory bindings resource initial after (word ++ [.accepted event])
  | received {initial before after : Location} {word : List SourcePoint} {event : Nat}
      (prior : ValueHistory bindings resource initial before word)
      (actual : receiveTransfer bindings resource event before = some after) :
      ValueHistory bindings resource initial after (word ++ [.committed ⟨event, .receive⟩])

/-- No future catalogue prediction is needed for this particular cut: the
same value is already in flight in one identified current return. Before
any different location can occur, that transfer's own receive must occur. -/
theorem an_inflight_suffix_either_still_waits_or_contains_its_actual_receive
    {bindings : Rows} {resource : EndpointKey} {initial final : Location}
    {word : List SourcePoint}
    (history : ValueHistory bindings resource initial final word)
    (restore sender receiver : Nat)
    (started : initial = .inFlight restore sender receiver) :
    final = .inFlight restore sender receiver ∨
      .committed ⟨restore, .receive⟩ ∈ word := by
  induction history with
  | start => exact Or.inl started
  | keep prior point induction =>
      rcases induction with same | received
      · exact Or.inl same
      · exact Or.inr (List.mem_append_left _ received)
  | accepted prior actual induction =>
      rcases induction with same | received
      · rw [same, an_inflight_value_cannot_be_transferred_again] at actual
        contradiction
      · exact Or.inr (List.mem_append_left _ received)
  | received prior actual induction =>
      rcases induction with same | received
      · rw [same] at actual
        have sameEvent := an_inflight_receive_names_that_same_transfer actual
        subst_vars
        exact Or.inr (List.mem_append_right _ (by simp))
      · exact Or.inr (List.mem_append_left _ received)

theorem publishing_the_same_value_requires_its_current_restoration_receipt
    {bindings : Rows} {resource : EndpointKey} {final : Location}
    {word : List SourcePoint} {restore sender receiver actor : Nat}
    (history : ValueHistory bindings resource (.inFlight restore sender receiver) final word)
    (carrier : carrierCanPublish final actor = true) :
    .committed ⟨restore, .receive⟩ ∈ word := by
  rcases an_inflight_suffix_either_still_waits_or_contains_its_actual_receive
    history restore sender receiver rfl with same | received
  · simp [same, carrierCanPublish] at carrier
  · exact received

/-- Existing source readiness, including its Accepted→Received boundary. -/
theorem source_readiness_keeps_its_exact_prior
    {source : Source} (plan : SourceOccurrenceCut source)
    (prior event : SourcePoint)
    (edge : SourcePointEdge plan.expanded plan.path.bindings prior event)
    (ready : plan.ready event = true) :
    plan.observed prior = true := by
  obtain ⟨next, step⟩ := a_checked_source_occurrence_has_its_exact_transition plan event ready
  cases step with
  | advance _ _ required => exact required prior edge

structure OriginalRequirements {source : Source}
    (plan : SourceOccurrenceCut source) (sites : Sites) : Prop where
  extraPresent : .committed ⟨sites.extra, .receive⟩ ∈ sourceVisitPoints plan.path.bindings
  extraBeforeReply : plan.resumptionDepends plan.observed
    (.committed ⟨sites.extra, .receive⟩) (.accepted sites.reply) = true
  replyBeforeReturned : precedes plan.expanded plan.path.bindings
    ⟨sites.reply, .receive⟩ ⟨sites.returned, .receive⟩ = true
  returnedBeforeRestored : precedes plan.expanded plan.path.bindings
    ⟨sites.returned, .receive⟩ ⟨sites.restore, .receive⟩ = true

/-- The only non-word premise is explicit. It means that publishing this
current Extra operation on the affine value needs its actual restoration
receipt. It must not be inferred from immutable owner_before, sender Poll,
transport acceptance of the return, or a different invocation's receipt. -/
theorem original_word_and_actual_value_supply_the_six_necessities
    {source : Source} (plan : SourceOccurrenceCut source) (sites : Sites)
    (original : OriginalRequirements plan sites) (event : SourcePoint)
    (ready : plan.ready event = true)
    (retained : plan.resumptionReady event = true)
    (actualValue : event = .accepted sites.extra →
      plan.observed (.committed ⟨sites.restore, .receive⟩) = true) :
    permits sites true plan.observed event := by
  intro node same
  cases node with
  | restored =>
      subst event
      exact source_readiness_keeps_its_exact_prior plan _ _
        (.ordered original.returnedBeforeRestored) ready
  | extraAccepted =>
      exact actualValue same
  | extraReceived =>
      subst event
      exact source_readiness_keeps_its_exact_prior plan _ _ (.deliver sites.extra) ready
  | replyAccepted =>
      subst event
      exact a_ready_outgoing_tail_observed_its_current_child_point plan
        ⟨sites.extra, .receive⟩ sites.reply original.extraPresent original.extraBeforeReply retained
  | replyReceived =>
      subst event
      exact source_readiness_keeps_its_exact_prior plan _ _ (.deliver sites.reply) ready
  | returned =>
      subst event
      exact source_readiness_keeps_its_exact_prior plan _ _
        (.ordered original.replyBeforeReturned) ready

/-- Discharge the value edge using the already in-flight current return.
The capture adapter preserves these exact source points in the one common
layout; no receive is added to an actual TAP by this theorem. -/
theorem original_word_and_the_actual_inflight_suffix_supply_the_cycle
    {source : Source} (plan : SourceOccurrenceCut source) (sites : Sites)
    (original : OriginalRequirements plan sites) (event : SourcePoint)
    (ready : plan.ready event = true)
    (retained : plan.resumptionReady event = true)
    (resource : EndpointKey) (sender receiver actor : Nat)
    (final : Location) (word : List SourcePoint)
    (history : ValueHistory plan.path.bindings resource
      (.inFlight sites.restore sender receiver) final word)
    (captured : ∀ point ∈ word, plan.observed point = true)
    (carrier : event = .accepted sites.extra → carrierCanPublish final actor = true) :
    permits sites true plan.observed event := by
  apply original_word_and_actual_value_supply_the_six_necessities
    plan sites original event ready retained
  intro extra
  exact captured _ (publishing_the_same_value_requires_its_current_restoration_receipt
    history (carrier extra))

/-! Small controls of this reduced dependency statement, not substitutes for
the original source/actual-Endpoint regressions. -/

private def controls : Sites := ⟨3, 0, 1, 2⟩
private def noneObserved : Observed := fun _ => false
private def ordinaryD : List SourcePoint := [
  .accepted 1, .committed ⟨1, .receive⟩,
  .committed ⟨2, .receive⟩, .committed ⟨3, .receive⟩]

theorem without_a_new_current_child_the_reduced_rule_keeps_ordinary_D :
    respects controls false noneObserved ordinaryD := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro node
    cases node <;> dsimp [site, controls, prerequisite, previous, mark, noneObserved] <;> decide

theorem an_entered_new_child_requires_its_own_extra_receipt :
    ¬ respects controls true noneObserved ordinaryD := by
  intro original
  have impossible := original.1 .replyAccepted rfl
  change false = true at impossible
  contradiction

theorem a_real_return_send_is_not_a_restoration_receive :
    respects controls true noneObserved [.accepted 3, .committed ⟨3, .send⟩] ∧
    missing controls (afterWord noneObserved [.accepted 3, .committed ⟨3, .send⟩]) := by
  constructor
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro node
      cases node <;> dsimp [site, controls, prerequisite, previous, mark, noneObserved] <;> decide
  · intro node
    cases node <;> rfl

end Hibana.NullableUsedKeyCycle
