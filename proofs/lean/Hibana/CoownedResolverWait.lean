import Hibana.CoownedControllerAuthority
import Hibana.CoownedControllerHeadIndex
import Hibana.InactiveResolverArm
import Hibana.SparseOperationWake
import Hibana.SourceResourceOrder

/-
Narrow extension of the existing inactive-resolver-arm result. This module
does not add an admitted event. It specifies when an ordinary prepared Wire
send may retain its input and await a different logical source head instead
of finishing Unavailable. All observations below are copies of the existing
source image, actor cut, operation cut, registry key and parked choice.

Production correspondence: the cursor supplies only its exact original-row
inactive-arm result; the kernel checks the source heads, complete selected
arm, current headers/custody, unresolved choice and repeatability. Returning
Pending occurs before send initialization, transport and commit. The actor
waiter traversal is the existing one. Callback effects outside the actor and
external producer fairness are not asserted to be pure or terminating.
-/
namespace Hibana.CoownedResolverWait
open EndpointDelegation CoownedController

def armSource (site : RouteSite) : InactiveResolverArm.Arm → Source
  | .left => site.left
  | .right => site.right

def armStart (site : RouteSite) : InactiveResolverArm.Arm → Nat
  | .left => site.start
  | .right => site.start + site.left.eventCount

def armHeads (site : RouteSite) (arm : InactiveResolverArm.Arm) : List SourceHead :=
  firstHeads (armSource site arm) (armStart site arm)

theorem an_arm_head_is_a_site_head {site : RouteSite} {arm : InactiveResolverArm.Arm}
    {head : SourceHead} (member : head ∈ armHeads site arm) : head ∈ site.heads := by
  cases arm with
  | left => exact List.mem_append.mpr (.inl member)
  | right => exact List.mem_append.mpr (.inr member)

/-- This is the exact scan of all source atoms in the selected interval. A
nested unchosen alternative is conservatively included. -/
def messageExcludes (view : Nat) (message : Message) : Bool :=
  message.sender.role != view && message.receiver.role != view &&
    match message.payload with
    | .wire _ => true
    | .endpoint resource => resource.role != view

def armExcludes (site : RouteSite) (arm : InactiveResolverArm.Arm) (view : Nat) : Bool :=
  ((armSource site arm).messageEntries (armStart site arm)).all fun entry =>
    messageExcludes view entry.2

theorem exclusion_checks_every_sender_receiver_and_payload
    {site : RouteSite} {arm : InactiveResolverArm.Arm} {view event : Nat} {message : Message}
    (checked : armExcludes site arm view = true)
    (member : (event, message) ∈ (armSource site arm).messageEntries (armStart site arm)) :
    message.sender.role ≠ view ∧ message.receiver.role ≠ view ∧
      ∀ resource, message.payload = .endpoint resource → resource.role ≠ view := by
  have fields := List.all_eq_true.mp checked (event, message) member
  simp only [messageExcludes, Bool.and_eq_true, bne_iff_ne] at fields
  refine ⟨fields.1.1, fields.1.2, ?_⟩
  intro resource payload
  simpa only [payload, bne_iff_ne] using fields.2

/-- No execution of the selected source subtree can need the Endpoint held
by the waiting future, whether as sender, receiver or moved payload. This
does not promise that other endpoints or external producers are available. -/
theorem a_selected_workflow_never_needs_the_waiting_view
    {site : RouteSite} {arm : InactiveResolverArm.Arm} {view : Nat}
    {resources : List EndpointKey} {owners : OwnerMap} {path : List Selection}
    {run : Elaboration} {event : Nat} {binding : SymbolicBinding}
    (checked : armExcludes site arm view = true)
    (elaborated : elaborate resources owners path (armSource site arm)
      (armStart site arm) = some run)
    (active : (event, binding) ∈ run.bindings) :
    binding.message.sender.role ≠ view ∧ binding.message.receiver.role ≠ view ∧
      ∀ resource, binding.message.payload = .endpoint resource → resource.role ≠ view := by
  have member : (event, binding.message) ∈ run.messageEntries :=
    List.mem_map.mpr ⟨(event, binding), active, rfl⟩
  exact exclusion_checks_every_sender_receiver_and_payload checked
    ((elaboration_retains_exact_source_message_occurrences elaborated).subset member)

def isWire : Payload → Bool
  | .wire _ => true
  | .endpoint _ => false

def exactHead (site : RouteSite) (selected : InactiveResolverArm.Arm) (event view : Nat) : Bool :=
  (armHeads site selected.opposite).any fun head =>
    head.event == event && head.endpoint.component == 0 && head.endpoint.role == view

def commonOwnerAt (columns : DecodedProgramColumns) (site : RouteSite)
    (before : ActorProgressObservation) : Bool :=
  (commonHeadReference? columns site.heads).any fun reference =>
    columns.selectedActor? before.doneState.selected reference == some before.actor

/-- A second source head needs an issued header at this actor and must not be
held as another pending send's owned payload. It can already have its own
ordinary operation in flight; it is not required to be newly idle. -/
def availableOtherHead (before : ActorProgressObservation) (waiting : Nat)
    (head : SourceHead) : Bool :=
  head.endpoint.component == 0 && head.endpoint.role != waiting &&
    before.viewIssued head.endpoint.role &&
    (observedActorView? before head.endpoint.role).any fun view =>
      decide (view.operation ≠ .sendPayload ∧ view.operation ≠ .poisoned)

def sourceWaitCheck (columns : DecodedProgramColumns) (site : RouteSite)
    (before : ActorProgressObservation) (selected : InactiveResolverArm.Arm)
    (event view : Nat) (payload : Payload) : Bool :=
  isWire payload && exactHead site selected event view && armExcludes site selected view &&
    commonOwnerAt columns site before &&
    (armHeads site selected).any (availableOtherHead before view)

theorem a_source_wait_has_its_exact_unselected_head
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {selected : InactiveResolverArm.Arm} {event view : Nat} {payload : Payload}
    (checked : sourceWaitCheck columns site before selected event view payload = true) :
    (∃ schema, payload = .wire schema) ∧
      (∃ head, head ∈ armHeads site selected.opposite ∧ head.event = event ∧
        head.endpoint.component = 0 ∧ head.endpoint.role = view) ∧
      armExcludes site selected view = true ∧ commonOwnerAt columns site before = true ∧
      ∃ other, other ∈ armHeads site selected ∧ availableOtherHead before view other = true := by
  simp only [sourceWaitCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨wire, own⟩, excluded⟩, owner⟩, other⟩ := checked
  refine ⟨?_, ?_, excluded, owner, List.any_eq_true.mp other⟩
  · cases payload with
    | wire schema => exact ⟨schema, rfl⟩
    | endpoint key => cases wire
  · obtain ⟨head, member, fields⟩ := List.any_eq_true.mp own
    have names : head.event = event ∧ head.endpoint.component = 0 ∧ head.endpoint.role = view := by
      simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using fields
    exact ⟨head, member, names⟩

theorem a_wait_has_a_distinct_current_nonpayload_head
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {selected : InactiveResolverArm.Arm} {event view : Nat} {payload : Payload}
    (checked : sourceWaitCheck columns site before selected event view payload = true) :
    ∃ head header, head ∈ site.heads ∧ head.endpoint.role ≠ view ∧
      observedActorView? before head.endpoint.role = some header ∧
      header.run = before.run ∧ header.nonce % 2 = 1 ∧
      header.operation ≠ .sendPayload ∧ header.operation ≠ .poisoned := by
  obtain ⟨head, member, fields⟩ := (a_source_wait_has_its_exact_unselected_head checked).2.2.2.2
  simp only [availableOtherHead, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at fields
  obtain ⟨header, headerAt, current, issued⟩ := observed_issued_view_has_current_header fields.1.2
  have phase : header.operation ≠ .sendPayload ∧ header.operation ≠ .poisoned := by
    simpa only [headerAt, Option.any_some, decide_eq_true_eq] using fields.2
  exact ⟨head, header, an_arm_head_is_a_site_head member, fields.1.1.2,
    headerAt, current, issued, phase⟩

theorem a_single_view_route_cannot_gain_the_new_wait
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {selected : InactiveResolverArm.Arm} {event view : Nat} {payload : Payload}
    (single : ∀ head ∈ site.heads, head.endpoint.role = view) :
    sourceWaitCheck columns site before selected event view payload = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  obtain ⟨head, _, member, different, _⟩ := a_wait_has_a_distinct_current_nonpayload_head checked
  exact different (single head member)

/-- Exact common source reference plus the existing source/path checker
identifies the actor of every actually selected head. A set of possible
owners cannot supply this equality. -/
theorem the_selected_head_belongs_to_this_actual_actor
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {selected : InactiveResolverArm.Arm} {event view : Nat} {payload : Payload}
    {head : SourceHead} {binding : Binding} {markers : List DecodedScopeMarker}
    {path : NormalizedPath}
    (checked : sourceWaitCheck columns site before selected event view payload = true)
    (member : head ∈ armHeads site selected)
    (pathChecked : columns.sourcePathMatches markers path = true)
    (extension : ∀ scope arm, before.doneState.selected scope = some arm →
      sourcePathArm? markers path scope = some arm)
    (active : (head.event, binding) ∈ path.bindings) :
    binding.senderActor = before.actor := by
  have common := (a_source_wait_has_its_exact_unselected_head checked).2.2.2.1
  have witnessed : ∃ reference, commonHeadReference? columns site.heads = some reference ∧
      columns.selectedActor? before.doneState.selected reference = some before.actor := by
    cases commonAt : commonHeadReference? columns site.heads with
    | none => simp [commonOwnerAt, commonAt] at common
    | some reference =>
      exact ⟨reference, rfl, by simpa only [commonOwnerAt, commonAt,
        Option.any_some, beq_iff_eq] using common⟩
  obtain ⟨reference, commonAt, atActor⟩ := witnessed
  obtain ⟨expectedReceiver, expectedAt⟩ :=
    a_common_head_reference_covers_every_derived_head commonAt head
      (an_arm_head_is_a_site_head member)
  obtain ⟨sender, receiver, bindingAt, senderSound, _⟩ :=
    matching_source_path_binds_partially_known_actors pathChecked extension active
  have samePair : (reference, expectedReceiver) = (sender, receiver) :=
    Option.some.inj (expectedAt.symm.trans bindingAt)
  have sameSender : reference = sender := congrArg Prod.fst samePair
  subst sender
  exact (senderSound before.actor atActor).symm

theorem an_owned_input_cannot_gain_the_new_wait
    (columns : DecodedProgramColumns) (site : RouteSite) (before : ActorProgressObservation)
    (selected : InactiveResolverArm.Arm) (event view : Nat) (resource : EndpointKey) :
    sourceWaitCheck columns site before selected event view (.endpoint resource) = false := by
  simp [sourceWaitCheck, isWire]

/-- The source marker's existing reentry bit, already bound by image/source
validation. No callback-selected arm can create repeatability. -/
def repeatableScope (choreo : Choreo) (scope : Nat) : Bool :=
  (canonicalProgramSource choreo).markers.any fun marker =>
    marker.scope == scope && marker.tag % 4 == 0 && decide (4 ≤ marker.tag)

def scopeWaitCheck (choreo : Choreo) (image : RustDescriptorImage)
    (source : Source) (columns : DecodedProgramColumns) (site : RouteSite)
    (before : ActorProgressObservation) (registered : ResolverImageKey)
    (rendezvous scope resolver : Nat) (parked : Option Nat) : Bool :=
  image.actorOrderCheck choreo && before.valid && before.fault == none && before.actor == image.role &&
    decide (scopeCertificate? choreo image scope resolver = some (source, columns, site)) &&
    registrationMatches registered { rendezvous, program := programImageKey image, resolver } &&
    repeatableScope choreo scope && decide (before.doneState.selected scope = none) && parked == none

theorem a_scope_wait_is_repeatable_uncommitted_and_unparked
    {choreo : Choreo} {image : RustDescriptorImage} {source : Source}
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {registered : ResolverImageKey} {rendezvous scope resolver : Nat} {parked : Option Nat}
    (checked : scopeWaitCheck choreo image source columns site before registered
      rendezvous scope resolver parked = true) :
    image.actorOrderCheck choreo = true ∧ before.valid = true ∧ before.fault = none ∧
      before.actor = image.role ∧
      scopeCertificate? choreo image scope resolver = some (source, columns, site) ∧
      registered = { rendezvous, program := programImageKey image, resolver } ∧
      repeatableScope choreo scope = true ∧ before.doneState.selected scope = none ∧ parked = none := by
  simpa only [scopeWaitCheck, registrationMatches, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, and_assoc] using checked

def borrowWaitCheck (image : RustDescriptorImage) (before : ActorProgressObservation)
    (cut : PublicOperationCut) (localRow event view : Nat) : Bool :=
  cut.matches image && snapshotPrimaryPhasesMatch image before cut &&
    cut.targetPhase? == some .send && !cut.target.otherActive && cut.target.view == view &&
    before.viewIssued view && image.eventView? localRow == some view &&
    image.eventEffIndex? localRow == some event &&
    decide (cut.target.start ≤ event ∧ event < cut.target.stop) &&
    (image.eventLane? localRow).any cut.target.ownedLanes.contains

theorem a_wait_keeps_the_exact_issued_view_and_borrow
    {image : RustDescriptorImage} {before : ActorProgressObservation} {cut : PublicOperationCut}
    {localRow event view : Nat}
    (checked : borrowWaitCheck image before cut localRow event view = true) :
    cut.matches image = true ∧ snapshotPrimaryPhasesMatch image before cut = true ∧
      cut.targetPhase? = some .send ∧ cut.target.otherActive = false ∧ cut.target.view = view ∧
      before.viewIssued view = true ∧ image.eventView? localRow = some view ∧
      image.eventEffIndex? localRow = some event ∧
      (cut.target.start ≤ event ∧ event < cut.target.stop) ∧
      (image.eventLane? localRow).any cut.target.ownedLanes.contains = true := by
  simpa only [borrowWaitCheck, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, and_assoc] using checked

/-- The producer invokes this only for its existing exact opposite-arm
Unavailable case. Success and every other error have an identity mapping. -/
def classify (eligible : Bool) : InactiveResolverArm.Result → Option InactiveResolverArm.Result
  | .error .unavailable => if eligible then none else some (.error .unavailable)
  | result => some result

theorem every_successful_index_is_identical (eligible : Bool) (old : InactiveResolverArm.Result) (index : Nat) :
    classify eligible old = some (.ok index) ↔ old = .ok index := by
  cases old with
  | ok selected => simp [classify]
  | error error => cases error <;> cases eligible <;> simp [classify]

theorem only_the_existing_unavailable_can_become_pending (eligible : Bool) (old : InactiveResolverArm.Result) :
    classify eligible old = none ↔ eligible = true ∧ old = .error .unavailable := by
  cases old with
  | ok selected => simp [classify]
  | error error => cases error <;> cases eligible <;> simp [classify]

theorem ineligible_preserves_the_existing_result (old : InactiveResolverArm.Result) :
    classify false old = some old := by
  cases old with
  | ok selected => rfl
  | error error => cases error <;> rfl

theorem every_other_terminal_error_is_preserved (eligible : Bool) (error : InactiveResolverArm.Error)
    (other : error ≠ .unavailable) : classify eligible (.error error) = some (.error error) := by
  cases error <;> first | contradiction | rfl

theorem explicit_callback_rejection_is_preserved (eligible : Bool) (resolver : Nat) :
    classify eligible (.error (.resolverReject resolver)) = some (.error (.resolverReject resolver)) := rfl

/-- Compose with the existing actual-row/typed-contract classifier. The
three guard arguments denote the checks defined above, not app permissions. -/
def selectedPreview (scopeGuard borrowGuard sourceGuard : Bool)
    (rows : InactiveResolverArm.Rows) (scope : InactiveResolverArm.Scope)
    (selection : InactiveResolverArm.Selection) (original : Nat)
    (contract : InactiveResolverArm.Contract) : Option InactiveResolverArm.Result :=
  classify (scopeGuard && borrowGuard && sourceGuard)
    (InactiveResolverArm.newSelected rows scope selection original contract)

theorem the_actual_row_classifier_gains_no_admitted_index
    (scopeGuard borrowGuard sourceGuard : Bool)
    (rows : InactiveResolverArm.Rows) (scope : InactiveResolverArm.Scope)
    (selection : InactiveResolverArm.Selection) (original index : Nat)
    (contract : InactiveResolverArm.Contract) :
    selectedPreview scopeGuard borrowGuard sourceGuard rows scope selection original contract =
      some (.ok index) ↔
    InactiveResolverArm.oldSelected rows scope selection.arm original contract = .ok index := by
  exact (every_successful_index_is_identical _ _ _).trans
    (InactiveResolverArm.new_success_exact _ _ _ _ _ _)

/-- State after the original input has moved into SendState::Preparing.
Progress, I/O, future identity and typed input are retained as arbitrary values;
this avoids assuming success or replacing an actual pending future. -/
structure Preparing (Input Io : Type) where
  future : Nat
  label : Nat
  schema : Nat
  input : Input
  progress : ActorProgressObservation
  io : Io
  deriving Repr

inductive PreparationResult (Input Io : Type) where
  | waiting (same : Preparing Input Io)
  | failed (error : InactiveResolverArm.Error)
  | admitted (index : Nat) (input : Input)

def prepare (state : Preparing Input Io) : Option InactiveResolverArm.Result → PreparationResult Input Io
  | none => .waiting state
  | some (.error error) => .failed error
  | some (.ok index) => .admitted index state.input

def admittedEffects {Effect : Type} (effects : Nat → Input → List Effect) :
    PreparationResult Input Io → List Effect
  | .admitted index input => effects index input
  | .waiting _ | .failed _ => []

theorem pending_retains_the_same_future_input_and_actual_cut
    (state : Preparing Input Io) : prepare state none = .waiting state := rfl

theorem pending_cannot_initialize_transport_or_commit {Effect : Type}
    (state : Preparing Input Io) (effects : Nat → Input → List Effect) :
    admittedEffects effects (prepare state none) = [] := rfl

theorem a_repoll_has_no_retained_choice_from_the_wait
    (state : Preparing Input Io) (newActualPreview : Option InactiveResolverArm.Result) :
    (match prepare state none with
      | .waiting same => prepare same newActualPreview
      | other => other) = prepare state newActualPreview := rfl

theorem an_allowed_later_poll_uses_the_original_input
    (state : Preparing Input Io) (index : Nat) :
    (match prepare state none with
      | .waiting same => prepare same (some (.ok index))
      | other => other) = .admitted index state.input := rfl

/-- Notification is conditional on the waiter still belonging to its live
slot at the actual dense visit. Reentry, view retirement and arbitrary Waker
callbacks are not replaced by a fairness or eventual-completion premise. -/
theorem other_head_progress_notifies_a_retained_live_waiter
    {samples : List SparseOperationWake.VisitSample}
    {sample : SparseOperationWake.VisitSample} {waiter : Nat}
    (visited : sample ∈ samples) (live : sample.live = true)
    (included : sample.excluded = false) (owned : sample.waiter = some waiter) :
    waiter ∈ SparseOperationWake.notifications samples :=
  SparseOperationWake.every_waiter_live_at_its_visit_is_notified visited live included owned

def exampleMessage (sender receiver label : Nat) (payload : Payload := .wire 1) : Message :=
  { sender := ⟨0, sender⟩, receiver := ⟨0, receiver⟩, label, payload }

def exampleSite : RouteSite := {
  start := 0, resolver := some 77,
  left := .send (exampleMessage 10 6 100),
  right := .send (exampleMessage 65 44 103)
}

theorem independent_wire_heads_have_the_required_source_shape :
    exactHead exampleSite .left 1 65 = true ∧ armExcludes exampleSite .left 65 = true := by decide

theorem a_selected_arm_receiving_the_waiting_view_is_rejected :
    armExcludes { exampleSite with left := .send (exampleMessage 10 65 100) } .left 65 = false := by decide

theorem a_selected_arm_moving_the_waiting_endpoint_is_rejected :
    armExcludes { exampleSite with left := .send (exampleMessage 10 6 100 (.endpoint ⟨0,65⟩)) }
      .left 65 = false := by decide

theorem a_selected_arm_using_the_waiting_view_later_is_rejected :
    armExcludes { exampleSite with left := .seq exampleSite.left exampleSite.right } .left 65 = false := by decide

#print axioms exclusion_checks_every_sender_receiver_and_payload
#print axioms a_selected_workflow_never_needs_the_waiting_view
#print axioms a_source_wait_has_its_exact_unselected_head
#print axioms a_wait_has_a_distinct_current_nonpayload_head
#print axioms a_single_view_route_cannot_gain_the_new_wait
#print axioms the_selected_head_belongs_to_this_actual_actor
#print axioms a_scope_wait_is_repeatable_uncommitted_and_unparked
#print axioms a_wait_keeps_the_exact_issued_view_and_borrow
#print axioms every_successful_index_is_identical
#print axioms only_the_existing_unavailable_can_become_pending
#print axioms the_actual_row_classifier_gains_no_admitted_index
#print axioms pending_cannot_initialize_transport_or_commit
#print axioms other_head_progress_notifies_a_retained_live_waiter

end Hibana.CoownedResolverWait
