import Hibana.CoownedControllerAuthority
import Hibana.InactiveResolverArm

/-!
An explicit, temporary callback refusal adds no admitted operation. Only an
ordinary unadmitted Wire send at an exact currently owned source head can use
it. Old callback rejection remains terminal. This model starts after arbitrary
callback effects and binds the copied image/operation/source observations.
The existing current-live-choice query is an explicit observation boundary;
its completed previous visit is not erased or treated as a current selection.
-/
namespace Hibana.TemporaryResolverUnavailable
open EndpointDelegation CoownedController

abbrev Contract := InactiveResolverArm.Contract
abbrev Error := InactiveResolverArm.Error
abbrev Result := InactiveResolverArm.Result
abbrev Selection := InactiveResolverArm.Selection

def outbound : LocalAction → Bool
  | .send .. | .local .. => true
  | .recv .. => false

def wireSchema? (contract : Contract) : Option Nat :=
  match contract.payload with
  | .wire schema => some schema
  | .endpoint _ => none

/-- Actual descriptor rows and exact borrowed contract, not a caller-supplied
permission. Source occurrence and lane must also lie inside this live borrow. -/
def rowCheck (image : RustDescriptorImage) (cut : PublicOperationCut)
    (row : Nat) (contract : Contract) : Bool :=
  match wireSchema? contract with
  | none => false
  | some schema =>
      cut.target.view == contract.role &&
      image.eventView? row == some contract.role &&
      (image.eventAction? row).any outbound &&
      (image.eventAtom? row).any (fun atom =>
        atom.sender == contract.role && atom.label == contract.label &&
        atom.schema == schema && decide (schema < 4294967296) &&
        decide (cut.target.start ≤ atom.effIndex ∧ atom.effIndex < cut.target.stop)) &&
      (image.eventLane? row).any cut.target.ownedLanes.contains

/-- The same source head index is tied to the actual local row, whole source
site and physical owner expression. A sequential suffix is not a head. -/
def headCheck (source : Source) (columns : DecodedProgramColumns) (site : RouteSite)
    (image : RustDescriptorImage) (before : ActorProgressObservation)
    (row : Nat) (view : Nat) : Bool :=
  site.heads.any (fun head =>
    head.endpoint.component == 0 && head.endpoint.role == view &&
    image.eventEffIndex? row == some head.event) &&
  (sourceHeadReference? source columns site).any (fun reference =>
    columns.selectedActor? before.doneState.selected reference == some before.actor)

/-- These options are copied from the unchanged selected_live_arm_for_scope
and parked_preview_arm_for_scope queries under the same kernel lease. -/
structure ScopeObservation where
  live : Option RouteArm
  parked : Option RouteArm
  deriving Repr, DecidableEq

def scopeCheck (choreo : Choreo) (image : RustDescriptorImage)
    (source : Source) (columns : DecodedProgramColumns) (site : RouteSite)
    (before : ActorProgressObservation) (registered : ResolverImageKey)
    (rendezvous scope resolver : Nat) (observed : ScopeObservation) : Bool :=
  image.actorOrderCheck choreo && before.valid && before.fault == none &&
    before.actor == image.role &&
    decide (scopeCertificate? choreo image scope resolver = some (source, columns, site)) &&
    registrationMatches registered { rendezvous, program := programImageKey image, resolver } &&
    decide (observed.live = none) && decide (observed.parked = none)

def borrowCheck (image : RustDescriptorImage) (before : ActorProgressObservation)
    (cut : PublicOperationCut) : Bool :=
  cut.matches image && snapshotPrimaryPhasesMatch image before cut &&
    cut.targetPhase? == some .send && !cut.target.otherActive &&
    before.viewIssued cut.target.view

def eligible (scopeChecked borrowChecked rowChecked headChecked : Bool) : Bool :=
  scopeChecked && borrowChecked && rowChecked && headChecked

/-- The actual candidate must come from the resident row population. Rust's
immutable declared-send index supplies a subset with this full row predicate;
it cannot supply a row outside the checked image or the current source head. -/
def candidateCheck (source : Source) (columns : DecodedProgramColumns) (site : RouteSite)
    (image : RustDescriptorImage) (before : ActorProgressObservation)
    (cut : PublicOperationCut) (contract : Contract) : Bool :=
  (List.range image.eventCount).any fun row =>
    rowCheck image cut row contract && headCheck source columns site image before row contract.role

def checkedUnavailable (choreo : Choreo) (image : RustDescriptorImage)
    (source : Source) (columns : DecodedProgramColumns) (site : RouteSite)
    (before : ActorProgressObservation) (cut : PublicOperationCut) (registered : ResolverImageKey)
    (rendezvous scope resolver : Nat) (observed : ScopeObservation) (contract : Contract) : Bool :=
  scopeCheck choreo image source columns site before registered rendezvous scope resolver observed &&
    borrowCheck image before cut && candidateCheck source columns site image before cut contract

theorem decoded_qualification_has_an_actual_candidate_and_all_existing_boundaries
    {choreo : Choreo} {image : RustDescriptorImage} {source : Source}
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {cut : PublicOperationCut} {registered : ResolverImageKey} {rendezvous scope resolver : Nat}
    {observed : ScopeObservation} {contract : Contract}
    (accepted : checkedUnavailable choreo image source columns site before cut registered
      rendezvous scope resolver observed contract = true) :
    scopeCheck choreo image source columns site before registered rendezvous scope resolver observed = true ∧
      borrowCheck image before cut = true ∧
      ∃ row, row < image.eventCount ∧ rowCheck image cut row contract = true ∧
        headCheck source columns site image before row contract.role = true := by
  have fields := accepted
  simp only [checkedUnavailable, Bool.and_eq_true] at fields
  obtain ⟨⟨scopeChecked, borrowChecked⟩, candidate⟩ := fields
  obtain ⟨row, member, matched⟩ := List.any_eq_true.mp candidate
  exact ⟨scopeChecked, borrowChecked, row, List.mem_range.mp member,
    (Bool.and_eq_true_iff.mp matched).1, (Bool.and_eq_true_iff.mp matched).2⟩

theorem a_non_send_phase_cannot_gain_temporary_qualification
    (image : RustDescriptorImage) (before : ActorProgressObservation) (cut : PublicOperationCut)
    (other : cut.targetPhase? ≠ some .send) : borrowCheck image before cut = false := by
  simp [borrowCheck, other]

theorem a_retired_target_view_cannot_gain_temporary_qualification
    (image : RustDescriptorImage) (before : ActorProgressObservation) (cut : PublicOperationCut)
    (retired : before.viewIssued cut.target.view = false) : borrowCheck image before cut = false := by
  simp [borrowCheck, retired]

theorem an_overlapping_operation_cannot_gain_temporary_qualification
    (image : RustDescriptorImage) (before : ActorProgressObservation) (cut : PublicOperationCut)
    (other : cut.target.otherActive = true) : borrowCheck image before cut = false := by
  simp [borrowCheck, other]

theorem a_live_selection_or_parked_preview_cannot_gain_temporary_qualification
    (choreo : Choreo) (image : RustDescriptorImage) (source : Source)
    (columns : DecodedProgramColumns) (site : RouteSite) (before : ActorProgressObservation)
    (registered : ResolverImageKey) (rendezvous scope resolver : Nat) (observed : ScopeObservation)
    (selected : observed.live ≠ none ∨ observed.parked ≠ none) :
    scopeCheck choreo image source columns site before registered rendezvous scope resolver observed = false := by
  rcases selected with live | parked
  · simp [scopeCheck, live]
  · simp [scopeCheck, parked]

theorem a_qualified_refusal_requires_all_four_checks
    {s b r h : Bool} (accepted : eligible s b r h = true) :
    s = true ∧ b = true ∧ r = true ∧ h = true := by
  simpa only [eligible, Bool.and_eq_true, and_assoc] using accepted

theorem an_owned_payload_never_passes_the_row_check
    (image : RustDescriptorImage) (cut : PublicOperationCut) (row view label payload : Nat) :
    rowCheck image cut row ⟨view, label, .endpoint payload⟩ = false := rfl

theorem a_checked_row_has_the_exact_wire_contract_and_owned_lane
    {image : RustDescriptorImage} {cut : PublicOperationCut} {row : Nat} {contract : Contract}
    (accepted : rowCheck image cut row contract = true) :
    ∃ schema atom action lane,
      contract.payload = .wire schema ∧ cut.target.view = contract.role ∧
      image.eventView? row = some contract.role ∧ image.eventAction? row = some action ∧
      outbound action = true ∧ image.eventAtom? row = some atom ∧
      atom.sender = contract.role ∧ atom.label = contract.label ∧ atom.schema = schema ∧
      schema < 4294967296 ∧
      (cut.target.start ≤ atom.effIndex ∧ atom.effIndex < cut.target.stop) ∧
      image.eventLane? row = some lane ∧ cut.target.ownedLanes.contains lane = true := by
  cases payloadAt : contract.payload with
  | endpoint resource => simp [rowCheck, wireSchema?, payloadAt] at accepted
  | wire schema =>
      have parts := accepted
      simp only [rowCheck, wireSchema?, payloadAt, Bool.and_eq_true, beq_iff_eq] at parts
      obtain ⟨⟨⟨⟨view, rowView⟩, action⟩, atom⟩, lane⟩ := parts
      cases actionAt : image.eventAction? row with
      | none => simp [actionAt] at action
      | some actualAction =>
          have actionChecked : outbound actualAction = true := by
            simpa only [actionAt, Option.any_some] using action
          cases atomAt : image.eventAtom? row with
          | none => simp [atomAt] at atom
          | some actualAtom =>
              have atomChecked : actualAtom.sender = contract.role ∧
                  actualAtom.label = contract.label ∧ actualAtom.schema = schema ∧
                  schema < 4294967296 ∧
                  (cut.target.start ≤ actualAtom.effIndex ∧ actualAtom.effIndex < cut.target.stop) := by
                simpa only [atomAt, Option.any_some, Bool.and_eq_true, beq_iff_eq,
                  decide_eq_true_eq, and_assoc] using atom
              cases laneAt : image.eventLane? row with
              | none => simp [laneAt] at lane
              | some actualLane =>
                  exact ⟨schema, actualAtom, actualAction, actualLane, rfl, view, rowView,
                    rfl, actionChecked, rfl, atomChecked.1, atomChecked.2.1,
                    atomChecked.2.2.1, atomChecked.2.2.2.1, atomChecked.2.2.2.2,
                    rfl, by simpa only [laneAt, Option.any_some] using lane⟩

theorem a_checked_head_binds_the_exact_row_view_and_actual_owner
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {image : RustDescriptorImage} {before : ActorProgressObservation} {row view : Nat}
    (accepted : headCheck source columns site image before row view = true) :
    (∃ head, head ∈ site.heads ∧ head.endpoint.component = 0 ∧
      head.endpoint.role = view ∧ image.eventEffIndex? row = some head.event) ∧
    ∃ reference, sourceHeadReference? source columns site = some reference ∧
      columns.selectedActor? before.doneState.selected reference = some before.actor := by
  have fields := Bool.and_eq_true_iff.mp accepted
  obtain ⟨head, member, values⟩ := List.any_eq_true.mp fields.1
  have names : head.endpoint.component = 0 ∧ head.endpoint.role = view ∧
      image.eventEffIndex? row = some head.event := by
    simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using values
  refine ⟨⟨head, member, names⟩, ?_⟩
  cases referenceAt : sourceHeadReference? source columns site with
  | none => simp [referenceAt] at fields
  | some reference =>
      exact ⟨reference, rfl, by
        simpa only [referenceAt, Option.any_some, beq_iff_eq] using fields.2⟩

theorem a_checked_scope_preserves_image_registry_and_live_selection_boundaries
    {choreo : Choreo} {image : RustDescriptorImage} {source : Source}
    {columns : DecodedProgramColumns} {site : RouteSite} {before : ActorProgressObservation}
    {registered : ResolverImageKey} {rendezvous scope resolver : Nat} {observed : ScopeObservation}
    (accepted : scopeCheck choreo image source columns site before registered
      rendezvous scope resolver observed = true) :
    image.actorOrderCheck choreo = true ∧ before.valid = true ∧ before.fault = none ∧
      before.actor = image.role ∧
      scopeCertificate? choreo image scope resolver = some (source, columns, site) ∧
      registered = { rendezvous, program := programImageKey image, resolver } ∧
      observed.live = none ∧ observed.parked = none := by
  simpa only [scopeCheck, registrationMatches, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, and_assoc] using accepted

theorem a_checked_borrow_is_an_issued_ordinary_send_with_no_overlapping_operation
    {image : RustDescriptorImage} {before : ActorProgressObservation} {cut : PublicOperationCut}
    (accepted : borrowCheck image before cut = true) :
    cut.matches image = true ∧ snapshotPrimaryPhasesMatch image before cut = true ∧
      cut.targetPhase? = some .send ∧ cut.target.otherActive = false ∧
      before.viewIssued cut.target.view = true := by
  simpa only [borrowCheck, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] using accepted

theorem a_checked_borrow_keeps_the_current_header_and_descriptor_mask
    {image : RustDescriptorImage} {before : ActorProgressObservation} {cut : PublicOperationCut}
    (accepted : borrowCheck image before cut = true) :
    (∃ view, observedActorView? before cut.target.view = some view ∧
      view.run = before.run ∧ view.nonce % 2 = 1) ∧
      cut.target.ownedLanes = image.borrowOwnedLanes cut.target ∧
      cut.maskReferenceMatches image = true := by
  have fields := a_checked_borrow_is_an_issued_ordinary_send_with_no_overlapping_operation accepted
  exact ⟨observed_issued_view_has_current_header fields.2.2.2.2,
    a_checked_operation_cut_uses_the_descriptor_borrow_mask fields.1,
    a_checked_operation_cut_binds_its_cached_lane_reference fields.1⟩

theorem the_checked_source_head_has_this_actor_on_each_compatible_actual_path
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {image : RustDescriptorImage} {before : ActorProgressObservation} {row view : Nat}
    {head : SourceHead} {binding : Binding} {markers : List DecodedScopeMarker} {path : NormalizedPath}
    (accepted : headCheck source columns site image before row view = true)
    (member : head ∈ site.heads)
    (pathChecked : columns.sourcePathMatches markers path = true)
    (extension : ∀ scope arm, before.doneState.selected scope = some arm →
      sourcePathArm? markers path scope = some arm)
    (active : (head.event, binding) ∈ path.bindings) :
    binding.senderActor = before.actor := by
  obtain ⟨_, reference, referenceAt, ownerAt⟩ :=
    a_checked_head_binds_the_exact_row_view_and_actual_owner accepted
  exact a_derived_active_head_has_the_same_actual_source_actor
    referenceAt member pathChecked extension active ownerAt

/-- A current live arm and a completed older roll visit are different. The
completion answer is copied from the existing reentrant-row completion query;
this definition does not prove or replace that query. -/
def liveArm (recorded : Option RouteArm) (completed : RouteArm → Bool) : Option RouteArm :=
  recorded.bind fun arm => if completed arm then none else some arm

theorem an_uncompleted_existing_choice_remains_live
    (arm : RouteArm) (completed : RouteArm → Bool) (notDone : completed arm = false) :
    liveArm (some arm) completed = some arm := by simp [liveArm, notDone]

theorem a_completed_previous_visit_is_not_a_live_selection
    (arm : RouteArm) (completed : RouteArm → Bool) (done : completed arm = true) :
    liveArm (some arm) completed = none := by simp [liveArm, done]

inductive Answer where
  | chosen (selection : Selection)
  | rejected
  | temporarilyUnavailable
  | existingError (error : Error)

/-- Temporary is a separate internal nonselection outcome, not an Error
written into the old last-error Cell. All old errors keep their old order. -/
inductive Preview where
  | chosen (selection : Selection)
  | temporary
  | error (error : Error)

def decode (allowed : Bool) (resolver : Nat) : Answer → Preview
  | .chosen selection => .chosen selection
  | .rejected => .error (.resolverReject resolver)
  | .temporarilyUnavailable =>
      if allowed then .temporary else .error (.resolverReject resolver)
  | .existingError error => .error error

def previewResult (continuation : Selection → Result) : Preview → Result
  | .chosen selection => continuation selection
  | .temporary => .error .unavailable
  | .error error => .error error

theorem callback_success_uses_the_identical_continuation
    (allowed : Bool) (resolver : Nat) (selection : Selection) (continuation : Selection → Result) :
    previewResult continuation (decode allowed resolver (.chosen selection)) = continuation selection := rfl

theorem explicit_old_rejection_is_never_temporary
    (allowed : Bool) (resolver : Nat) (continuation : Selection → Result) :
    previewResult continuation (decode allowed resolver .rejected) = .error (.resolverReject resolver) := rfl

theorem a_qualified_temporary_answer_is_unavailable
    (resolver : Nat) (continuation : Selection → Result) :
    previewResult continuation (decode true resolver .temporarilyUnavailable) = .error .unavailable := rfl

theorem an_ineligible_temporary_answer_keeps_terminal_rejection
    (resolver : Nat) (continuation : Selection → Result) :
    previewResult continuation (decode false resolver .temporarilyUnavailable) =
      .error (.resolverReject resolver) := rfl

theorem no_successful_index_is_added_or_changed
    (allowed : Bool) (resolver index : Nat) (answer : Answer) (continuation : Selection → Result) :
    previewResult continuation (decode allowed resolver answer) = .ok index ↔
      previewResult continuation (decode false resolver answer) = .ok index := by
  cases answer with
  | chosen selection => rfl
  | rejected => rfl
  | existingError error => rfl
  | temporarilyUnavailable => cases allowed <;> simp [decode, previewResult]

structure Errors where
  existing : Option Error := none
  temporary : Bool := false

def collect (state : Errors) : Preview → Errors
  | .chosen _ => state
  | .temporary => { state with temporary := true }
  | .error error => { state with existing := some error }

def finish (state : Errors) (original : Result) : Result :=
  match state.existing with
  | some error => .error error
  | none => if state.temporary then .error .unavailable else original

theorem a_temporary_observation_cannot_replace_any_existing_error
    (state : Errors) (error : Error) (original : Result) (held : state.existing = some error) :
    finish (collect state .temporary) original = .error error := by
  simp [finish, collect, held]

theorem a_later_existing_error_keeps_the_original_last_error_rule
    (state : Errors) (error : Error) (original : Result) :
    finish (collect state (.error error)) original = .error error := rfl

theorem old_error_sequences_have_exactly_the_old_last_error
    (errors : List Error) (state : Errors) :
    (errors.foldl (fun acc error => collect acc (.error error)) state).existing =
      errors.foldl (fun _ error => some error) state.existing := by
  induction errors generalizing state with
  | nil => rfl
  | cons first rest ih => exact ih (collect state (.error first))

theorem old_error_sequences_do_not_add_temporary_state
    (errors : List Error) (state : Errors) :
    (errors.foldl (fun acc error => collect acc (.error error)) state).temporary = state.temporary := by
  induction errors generalizing state with
  | nil => rfl
  | cons first rest ih => exact ih (collect state (.error first))

def oldCollect (state : Option Error) : Preview → Option Error
  | .chosen _ | .temporary => state
  | .error error => some error

theorem old_only_preview_sequences_keep_the_exact_old_result
    (items : List Preview) (state : Errors) (original : Result)
    (clean : state.temporary = false)
    (oldOnly : ∀ item ∈ items, item ≠ .temporary) :
    finish (items.foldl collect state) original =
      match items.foldl oldCollect state.existing with
      | some error => .error error
      | none => original := by
  induction items generalizing state with
  | nil => simp [finish, clean]
  | cons first rest ih =>
      have firstOld := oldOnly first (List.mem_cons_self)
      have restOld : ∀ item ∈ rest, item ≠ .temporary := fun item member =>
        oldOnly item (List.mem_cons_of_mem first member)
      cases first with
      | temporary => exact False.elim (firstOld rfl)
      | chosen selection => exact ih state clean restOld
      | error error => exact ih (collect state (.error error)) clean restOld

def faultFirst (fault : Option Nat) (result : Result) : Result :=
  match fault with
  | some kind => .error (.sessionFault kind)
  | none => result

theorem the_existing_fault_still_wins_over_temporary_or_selected_results
    (kind : Nat) (result : Result) : faultFirst (some kind) result = .error (.sessionFault kind) := rfl

/-- The existing tap has no candidate-row field. It can certify a distinct
nonselection outcome, not the exact row eligibility checked above. -/
def auditByte : Preview → Option Nat
  | .chosen selection => some selection.arm
  | .temporary => some 254
  | .error (.resolverReject _) => some 255
  | .error _ => none

theorem temporary_audit_is_distinct_from_both_arms_and_terminal_reject :
    auditByte .temporary = some 254 ∧ (254 : Nat) ≠ 0 ∧ (254 : Nat) ≠ 1 ∧ (254 : Nat) ≠ 255 := by
  decide

/-- Protocol and I/O below are the cut after callback validation. Arbitrary
callback/audit effects and prior membership sealing are not claimed pure.
Only the ordinary operation's local pending input, waiter and phase finish. -/
structure Preparing (Input Protocol Io : Type) where
  input : Option Input
  protocol : Protocol
  io : Io
  phase : PublicOperationPhase
  waiter : Option Nat
  endpointIdentity : Nat

structure Finished (Protocol Io : Type) where
  protocol : Protocol
  io : Io
  phase : PublicOperationPhase
  waiter : Option Nat
  endpointIdentity : Nat
  result : Result

def finishUnavailable (state : Preparing Input Protocol Io) : Finished Protocol Io := {
  protocol := state.protocol, io := state.io,
  phase := (transitionPublicOperation .send .finishSend).phase,
  waiter := none, endpointIdentity := state.endpointIdentity,
  result := .error .unavailable
}

theorem unavailable_finishes_idle_releases_waiter_and_preserves_the_endpoint
    (state : Preparing Input Protocol Io) :
    (finishUnavailable state).phase = .idle ∧ (finishUnavailable state).waiter = none ∧
      (finishUnavailable state).endpointIdentity = state.endpointIdentity := by
  exact ⟨rfl, rfl, rfl⟩

theorem unavailable_preserves_all_protocol_and_transport_state
    (state : Preparing Input Protocol Io) :
    (finishUnavailable state).protocol = state.protocol ∧
      (finishUnavailable state).io = state.io := ⟨rfl, rfl⟩

def postAdmission (initializeAndCommit : Nat → List Effect) : Result → List Effect
  | .ok index => initializeAndCommit index
  | .error _ => []

theorem no_payload_initialization_or_transport_commit_runs_on_temporary_refusal
    (initializeAndCommit : Nat → List Effect) :
    postAdmission initializeAndCommit (.error .unavailable) = [] := rfl

theorem a_later_actual_answer_uses_the_same_normal_admission
    (allowed : Bool) (resolver index : Nat) (selection : Selection) (continuation : Selection → Result)
    (normal : continuation selection = .ok index) :
    previewResult continuation (decode allowed resolver (.chosen selection)) = .ok index := normal

theorem the_decoded_qualification_gains_no_successful_index
    (choreo : Choreo) (image : RustDescriptorImage) (source : Source)
    (columns : DecodedProgramColumns) (site : RouteSite) (before : ActorProgressObservation)
    (cut : PublicOperationCut) (registered : ResolverImageKey) (rendezvous scope resolver index : Nat)
    (observed : ScopeObservation) (contract : Contract) (answer : Answer)
    (continuation : Selection → Result) :
    previewResult continuation (decode
      (checkedUnavailable choreo image source columns site before cut registered
        rendezvous scope resolver observed contract) resolver answer) = .ok index ↔
      previewResult continuation (decode false resolver answer) = .ok index :=
  no_successful_index_is_added_or_changed _ _ _ _ _

end Hibana.TemporaryResolverUnavailable

#print axioms Hibana.TemporaryResolverUnavailable.decoded_qualification_has_an_actual_candidate_and_all_existing_boundaries
#print axioms Hibana.TemporaryResolverUnavailable.a_non_send_phase_cannot_gain_temporary_qualification
#print axioms Hibana.TemporaryResolverUnavailable.a_retired_target_view_cannot_gain_temporary_qualification
#print axioms Hibana.TemporaryResolverUnavailable.an_overlapping_operation_cannot_gain_temporary_qualification
#print axioms Hibana.TemporaryResolverUnavailable.a_live_selection_or_parked_preview_cannot_gain_temporary_qualification
#print axioms Hibana.TemporaryResolverUnavailable.a_qualified_refusal_requires_all_four_checks
#print axioms Hibana.TemporaryResolverUnavailable.an_owned_payload_never_passes_the_row_check
#print axioms Hibana.TemporaryResolverUnavailable.a_checked_row_has_the_exact_wire_contract_and_owned_lane
#print axioms Hibana.TemporaryResolverUnavailable.a_checked_head_binds_the_exact_row_view_and_actual_owner
#print axioms Hibana.TemporaryResolverUnavailable.a_checked_scope_preserves_image_registry_and_live_selection_boundaries
#print axioms Hibana.TemporaryResolverUnavailable.a_checked_borrow_is_an_issued_ordinary_send_with_no_overlapping_operation
#print axioms Hibana.TemporaryResolverUnavailable.a_checked_borrow_keeps_the_current_header_and_descriptor_mask
#print axioms Hibana.TemporaryResolverUnavailable.the_checked_source_head_has_this_actor_on_each_compatible_actual_path
#print axioms Hibana.TemporaryResolverUnavailable.an_uncompleted_existing_choice_remains_live
#print axioms Hibana.TemporaryResolverUnavailable.a_completed_previous_visit_is_not_a_live_selection
#print axioms Hibana.TemporaryResolverUnavailable.callback_success_uses_the_identical_continuation
#print axioms Hibana.TemporaryResolverUnavailable.explicit_old_rejection_is_never_temporary
#print axioms Hibana.TemporaryResolverUnavailable.a_qualified_temporary_answer_is_unavailable
#print axioms Hibana.TemporaryResolverUnavailable.an_ineligible_temporary_answer_keeps_terminal_rejection
#print axioms Hibana.TemporaryResolverUnavailable.no_successful_index_is_added_or_changed
#print axioms Hibana.TemporaryResolverUnavailable.a_temporary_observation_cannot_replace_any_existing_error
#print axioms Hibana.TemporaryResolverUnavailable.a_later_existing_error_keeps_the_original_last_error_rule
#print axioms Hibana.TemporaryResolverUnavailable.old_error_sequences_have_exactly_the_old_last_error
#print axioms Hibana.TemporaryResolverUnavailable.old_error_sequences_do_not_add_temporary_state
#print axioms Hibana.TemporaryResolverUnavailable.old_only_preview_sequences_keep_the_exact_old_result
#print axioms Hibana.TemporaryResolverUnavailable.the_existing_fault_still_wins_over_temporary_or_selected_results
#print axioms Hibana.TemporaryResolverUnavailable.temporary_audit_is_distinct_from_both_arms_and_terminal_reject
#print axioms Hibana.TemporaryResolverUnavailable.unavailable_finishes_idle_releases_waiter_and_preserves_the_endpoint
#print axioms Hibana.TemporaryResolverUnavailable.unavailable_preserves_all_protocol_and_transport_state
#print axioms Hibana.TemporaryResolverUnavailable.no_payload_initialization_or_transport_commit_runs_on_temporary_refusal
#print axioms Hibana.TemporaryResolverUnavailable.a_later_actual_answer_uses_the_same_normal_admission
#print axioms Hibana.TemporaryResolverUnavailable.the_decoded_qualification_gains_no_successful_index
