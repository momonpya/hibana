import Hibana.CoownedControllerHeads
import Hibana.ActorAuthority
import Hibana.PublicCandidateAdmission
import Hibana.ResourceValueCorrespondence

/-
Source-derived authority proof. The public input predicate below is the
production Lean candidate-query predicate. Exact head authority is tied to
checked actor-reference columns and one current source cut. Public operation
and custody checks remain separate, conjunctive obligations.
-/
namespace Hibana.CoownedController
open EndpointDelegation
/-- The source/path correspondence supplies the actual holder. Static union
membership in an actor image is never used as simultaneous ownership. -/
theorem a_derived_active_head_has_the_same_actual_source_actor
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite} {reference : Nat}
    {markers : List DecodedScopeMarker} {path : NormalizedPath}
    {known : Nat → Option RouteArm} {head : SourceHead} {binding : Binding} {actor : Nat}
    (accepted : sourceHeadReference? source columns site = some reference)
    (headAt : head ∈ site.heads)
    (pathChecked : columns.sourcePathMatches markers path = true)
    (extension : ∀ scope arm, known scope = some arm →
      sourcePathArm? markers path scope = some arm)
    (active : (head.event, binding) ∈ path.bindings)
    (ownerAtCut : columns.selectedActor? known reference = some actor) :
    binding.senderActor = actor := by
  have cert := (accepted_head_certificate_is_a_source_site accepted).2
  obtain ⟨expectedReceiver, expectedAt⟩ :=
    a_common_head_reference_covers_every_derived_head cert head headAt
  obtain ⟨sender, receiver, bindingAt, senderSound, _⟩ :=
    matching_source_path_binds_partially_known_actors pathChecked extension active
  have samePair : (reference, expectedReceiver) = (sender, receiver) :=
    Option.some.inj (expectedAt.symm.trans bindingAt)
  have sameSender : reference = sender := congrArg Prod.fst samePair
  subst sender
  exact (senderSound actor ownerAtCut).symm

def chooseFreshScope (known : Nat → Option RouteArm) (scope : Nat) (arm : RouteArm) :
    Nat → Option RouteArm := fun candidate =>
  if candidate = scope then some arm else known candidate

/-- If authority is known before this callback, choosing either arm cannot
be used circularly to create or change that authority. -/
theorem a_known_head_owner_is_independent_of_the_unresolved_scope
    {columns : DecodedProgramColumns} {known : Nat → Option RouteArm}
    {scope reference actor : Nat} (unknown : known scope = none)
    (ownerBefore : columns.selectedActor? known reference = some actor)
    (arm : RouteArm) :
    columns.selectedActor? (chooseFreshScope known scope arm) reference = some actor := by
  apply known_actor_is_stable_under_choice_extension ?_ ownerBefore
  intro candidate previous selected
  by_cases same : candidate = scope
  · subst candidate
    rw [unknown] at selected
    cases selected
  · simp [chooseFreshScope, same, selected]

/-- A reset is not an information extension. Use the existing source reentry
theorem on the next path and only its retained outside-scope choices. -/
theorem a_reentered_head_uses_the_next_source_path_actor
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite} {reference : Nat}
    {markers : List DecodedScopeMarker} {previous next : NormalizedPath}
    {state : CommitState} {roll : RollInfo} {head : SourceHead} {binding : Binding} {actor : Nat}
    (accepted : sourceHeadReference? source columns site = some reference)
    (headAt : head ∈ site.heads)
    (pathChecked : columns.sourcePathMatches markers next = true)
    (previousAgrees : ∀ scope arm, state.selected scope = some arm →
      sourcePathArm? markers previous scope = some arm)
    (outsideAgrees : ∀ scope, scope ∉ roll.conflicts →
      sourcePathArm? markers previous scope = sourcePathArm? markers next scope)
    (active : (head.event, binding) ∈ next.bindings)
    (ownerAtCut : columns.selectedActor? (resetRoll state roll).selected reference = some actor) :
    binding.senderActor = actor := by
  have cert := (accepted_head_certificate_is_a_source_site accepted).2
  obtain ⟨expectedReceiver, expectedAt⟩ :=
    a_common_head_reference_covers_every_derived_head cert head headAt
  obtain ⟨sender, receiver, bindingAt, senderSound, _⟩ :=
    reentered_source_path_binds_partially_known_actors
      pathChecked previousAgrees outsideAgrees active
  have samePair : (reference, expectedReceiver) = (sender, receiver) :=
    Option.some.inj (expectedAt.symm.trans bindingAt)
  have sameSender : reference = sender := congrArg Prod.fst samePair
  subst sender
  exact (senderSound actor ownerAtCut).symm

structure ProgramImageKey where
  roleCount : Nat
  columns : List Nat
  bytes : List Nat
  deriving Repr, DecidableEq

/-- `same_image` compares the program facts, column header and program bytes.
The role projection is deliberately excluded: coowned views share one image. -/
def programImageKey (image : RustDescriptorImage) : ProgramImageKey := {
  roleCount := image.roleCount, columns := image.programColumnBytes, bytes := image.programBytes
}

/-- Explicitly models the actual registry's image/id/rendezvous key. This is
not a new registry and it adds no logical-role registration component. -/
structure ResolverImageKey where
  rendezvous : Nat
  program : ProgramImageKey
  resolver : Nat
  deriving Repr, DecidableEq

def registrationMatches (registered requested : ResolverImageKey) : Bool :=
  decide (registered = requested)

theorem a_registered_callback_cannot_cross_program_images
    {registered requested : ResolverImageKey}
    (other : registered.program ≠ requested.program) :
    registrationMatches registered requested = false := by
  have different : registered ≠ requested := fun same => other (congrArg ResolverImageKey.program same)
  simp [registrationMatches, different]

/-- The source-derived common owner is evaluated on the current/prepared cut
BEFORE the fresh resolver output. The operation slot and view are the existing
public observations; no shared owner table or application state is added. -/
def invocationCheck (source : Source) (columns : DecodedProgramColumns) (site : RouteSite)
    (choreo : Choreo) (image : RustDescriptorImage)
    (before : ActorProgressObservation) (cut : PublicOperationCut) : Bool :=
  decide (choreo.ownershipSource? = some source) &&
    decide (image.decodeProgramColumns? = some columns) && image.actorOrderCheck choreo &&
    cut.matches image && before.valid && before.actor == image.role &&
    before.viewIssued cut.target.view && cut.permitsFreshCall .beginOffer &&
    site.hasHeadView cut.target.view &&
    match sourceHeadReference? source columns site with
    | none => false
    | some reference => columns.selectedActor? before.doneState.selected reference == some before.actor

theorem an_accepted_invocation_uses_one_source_cut
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (accepted : invocationCheck source columns site choreo image before cut = true) :
    choreo.ownershipSource? = some source ∧ image.decodeProgramColumns? = some columns ∧
      image.actorOrderCheck choreo = true ∧ cut.matches image = true ∧ before.valid = true ∧
      before.actor = image.role ∧ before.viewIssued cut.target.view = true ∧
      cut.permitsFreshCall .beginOffer = true ∧ site.hasHeadView cut.target.view = true ∧
      ∃ reference, sourceHeadReference? source columns site = some reference ∧
        columns.selectedActor? before.doneState.selected reference = some before.actor := by
  unfold invocationCheck at accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at accepted
  obtain ⟨parts, decision⟩ := accepted
  obtain ⟨parts, head⟩ := parts
  obtain ⟨parts, lease⟩ := parts
  obtain ⟨parts, issued⟩ := parts
  obtain ⟨parts, actor⟩ := parts
  obtain ⟨parts, valid⟩ := parts
  obtain ⟨parts, cutChecked⟩ := parts
  obtain ⟨parts, order⟩ := parts
  obtain ⟨sourceAt, columnsAt⟩ := parts
  refine ⟨sourceAt, columnsAt, order, cutChecked, valid, actor, issued, lease, head, ?_⟩
  cases referenceAt : sourceHeadReference? source columns site with
  | none => simp [referenceAt] at decision
  | some reference =>
      exact ⟨reference, rfl, by simpa [referenceAt] using decision⟩

theorem an_accepted_invocation_has_its_current_live_header
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (accepted : invocationCheck source columns site choreo image before cut = true) :
    ∃ view, observedActorView? before cut.target.view = some view ∧
      view.run = before.run ∧ view.nonce % 2 = 1 := by
  have fields := an_accepted_invocation_uses_one_source_cut accepted
  exact observed_issued_view_has_current_header fields.2.2.2.2.2.2.1

theorem a_retired_view_cannot_invoke_the_shared_resolver
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (retired : before.viewIssued cut.target.view = false) :
    invocationCheck source columns site choreo image before cut = false := by
  simp [invocationCheck, retired]

theorem a_non_head_cannot_borrow_another_views_controller_authority
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (absent : site.hasHeadView cut.target.view = false) :
    invocationCheck source columns site choreo image before cut = false := by
  simp [invocationCheck, absent]

theorem a_busy_borrow_cannot_invoke_a_new_controller_call
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (cutChecked : cut.matches image = true) (busy : cut.target.otherActive = true) :
    invocationCheck source columns site choreo image before cut = false := by
  have blocked := a_busy_borrow_cannot_begin_a_fresh_call cutChecked busy .beginOffer
  simp [invocationCheck, blocked]

theorem a_wrong_image_cannot_supply_controller_columns
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (wrong : image.decodeProgramColumns? ≠ some columns) :
    invocationCheck source columns site choreo image before cut = false := by
  simp [invocationCheck, wrong]

theorem an_invocation_preserves_the_existing_borrow_region
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    (accepted : invocationCheck source columns site choreo image before cut = true) :
    cut.target.ownedLanes = image.borrowOwnedLanes cut.target ∧
      cut.maskReferenceMatches image = true := by
  have checked := (an_accepted_invocation_uses_one_source_cut accepted).2.2.2.1
  exact ⟨a_checked_operation_cut_uses_the_descriptor_borrow_mask checked,
    a_checked_operation_cut_binds_its_cached_lane_reference checked⟩

/-- Bind the requested scope and resolver ID to one actual source site AND
the image's exact canonical row. The former logical-only canonical `none`
is not accepted as a certificate of the real byte image. -/
def scopeCertificate? (choreo : Choreo) (image : RustDescriptorImage)
    (scope resolver : Nat) : Option (Source × DecodedProgramColumns × RouteSite) := do
  let source ← choreo.ownershipSource?
  let columns ← image.decodeProgramColumns?
  let site ← sourceRouteSite? choreo scope
  let rows ← image.decodeRouteResolvers?
  if decide (site.resolver = some resolver) &&
      decide (resolveUnique? (rows.filter fun row => row.scope == scope) =
        some (site.compiledResolver scope))
    then pure (source, columns, site) else none

theorem a_scope_certificate_cannot_substitute_another_source_site
    {choreo : Choreo} {image : RustDescriptorImage} {scope resolver : Nat}
    {source : Source} {columns : DecodedProgramColumns} {site : RouteSite}
    (checked : scopeCertificate? choreo image scope resolver = some (source, columns, site)) :
    choreo.ownershipSource? = some source ∧ image.decodeProgramColumns? = some columns ∧
      sourceRouteSite? choreo scope = some site ∧ site.resolver = some resolver ∧
      ∃ rows, image.decodeRouteResolvers? = some rows ∧
        resolveUnique? (rows.filter fun row => row.scope == scope) =
          some (site.compiledResolver scope) := by
  unfold scopeCertificate? at checked
  obtain ⟨actualSource, sourceAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨actualColumns, columnsAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨actualSite, siteAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨rows, rowsAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  split at checked
  next accepted =>
    have same : (actualSource, actualColumns, actualSite) = (source, columns, site) :=
      Option.some.inj checked
    cases same
    have parts : site.resolver = some resolver ∧
        resolveUnique? (rows.filter fun row => row.scope == scope) =
          some (site.compiledResolver scope) := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using accepted
    exact ⟨sourceAt, columnsAt, siteAt, parts.1, rows, rowsAt, parts.2⟩
  next denied => simp at checked

/-- Bind the two observation vocabularies at their common primary slots.
Both values must still be copied from one actual actor/operation cut by the
exporter. This checker cannot authenticate an arbitrary invented observation. -/
def snapshotPrimaryPhasesMatch (image : RustDescriptorImage)
    (before : ActorProgressObservation) (cut : PublicOperationCut) : Bool :=
  before.views.all fun view =>
    let lane := if view.role == image.role && image.firstActiveLane != 65535
      then image.firstActiveLane else 0
    (cut.slots.find? fun slot => slot.key == (view.role, lane)).map (·.phase) ==
      some view.operation

def invokingViewIsNotAnOwnedPayload (before : ActorProgressObservation) (view : Nat) : Bool :=
  match observedActorView? before view with
  | none => false
  | some header => checkSendPayloadBorrow header.operation view none

theorem an_owned_payload_borrow_cannot_start_a_controller_call
    {before : ActorProgressObservation} {view : Nat} {header : ActorViewObservation}
    (found : observedActorView? before view = some header)
    (borrowed : header.operation = .sendPayload) :
    invokingViewIsNotAnOwnedPayload before view = false := by
  simp [invokingViewIsNotAnOwnedPayload, found, borrowed, checkSendPayloadBorrow]

def scopeInvocationCheck (choreo : Choreo) (image : RustDescriptorImage)
    (before : ActorProgressObservation) (cut : PublicOperationCut)
    (registered : ResolverImageKey) (rendezvous scope resolver : Nat) : Bool :=
  registrationMatches registered { rendezvous, program := programImageKey image, resolver } &&
    snapshotPrimaryPhasesMatch image before cut &&
    invokingViewIsNotAnOwnedPayload before cut.target.view &&
    (scopeCertificate? choreo image scope resolver).any fun (source, columns, site) =>
      invocationCheck source columns site choreo image before cut

theorem an_invocation_binds_its_scope_resolver_and_registration_image
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    {registered : ResolverImageKey} {rendezvous scope resolver : Nat}
    (accepted : scopeInvocationCheck choreo image before cut registered rendezvous scope resolver = true) :
    registered = { rendezvous, program := programImageKey image, resolver } ∧
      ∃ source columns site,
        scopeCertificate? choreo image scope resolver = some (source, columns, site) ∧
        invocationCheck source columns site choreo image before cut = true ∧
        sourceRouteSite? choreo scope = some site ∧ site.resolver = some resolver := by
  unfold scopeInvocationCheck at accepted
  have parts := Bool.and_eq_true_iff.mp accepted
  have registration := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts.1).1).1
  refine ⟨of_decide_eq_true registration, ?_⟩
  cases certificateAt : scopeCertificate? choreo image scope resolver with
  | none => simp [certificateAt] at parts
  | some certificate =>
      rcases certificate with ⟨source, columns, site⟩
      have invoked : invocationCheck source columns site choreo image before cut = true := by
        simpa only [certificateAt, Option.any_some] using parts.2
      have cert := a_scope_certificate_cannot_substitute_another_source_site certificateAt
      exact ⟨source, columns, site, rfl, invoked, cert.2.2.1, cert.2.2.2.1⟩

theorem a_checked_controller_cut_preserves_phase_and_payload_borrows
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    {registered : ResolverImageKey} {rendezvous scope resolver : Nat}
    (accepted : scopeInvocationCheck choreo image before cut registered rendezvous scope resolver = true) :
    snapshotPrimaryPhasesMatch image before cut = true ∧
      invokingViewIsNotAnOwnedPayload before cut.target.view = true := by
  unfold scopeInvocationCheck at accepted
  have initial := (Bool.and_eq_true_iff.mp accepted).1
  have parts := Bool.and_eq_true_iff.mp initial
  exact ⟨(Bool.and_eq_true_iff.mp parts.1).2, parts.2⟩

/-- Definitional alias to the active public candidate-query predicate. -/
def coownedQueryInputAgrees := publicQueryInputAgrees

theorem every_fresh_shared_head_checks_the_actual_input
    {arm resolver : Nat} {input : List Nat}
    (accepted : dynamicInputAgrees true none false arm resolver input = true) :
    arm = (if input.contains resolver then 1 else 0) := by
  simpa [dynamicInputAgrees] using accepted

/-- This theorem reaches the actual per-row candidate predicate, rather than
only a helper Boolean. A canonical-controller `none`/other-view value never
exempts an actual shared head from the real result's branch selection. -/
theorem a_public_candidate_at_any_shared_head_checks_its_actual_result
    {choreo : Choreo} {cut : PublicOperationCut}
    {choices : List (List (Nat × Nat))} {before : ActorProgressObservation}
    {row : DecodedActorRow} {input : List Nat} {memberships : List (Nat × Nat)}
    {scope arm id : Nat} {site : RouteSite}
    (accepted : coownedQueryInputAgrees choreo cut choices before row input = true)
    (outgoing : row.actionId.side ≠ .receive)
    (pathAt : canonicalEventRoutePath? (canonicalProgramSource choreo) row.actionId.event =
      some memberships)
    (member : (scope, arm) ∈ memberships)
    (siteAt : sourceRouteSite? choreo scope = some site)
    (dynamic : site.resolver = some id)
    (head : site.hasHeadView cut.target.view = true)
    (unknown : before.doneState.selected scope = none)
    (noPreview : choices.any (fun entries => entries.any (fun entry => entry.1 == scope)) = false) :
    arm = (if input.contains id then 1 else 0) := by
  simp only [coownedQueryInputAgrees, publicQueryInputAgrees, if_neg outgoing, pathAt] at accepted
  have atScope := List.all_eq_true.mp accepted (scope, arm) member
  simp only [siteAt, dynamic, head, unknown, noPreview] at atScope
  exact every_fresh_shared_head_checks_the_actual_input atScope

theorem a_wrong_actual_result_is_rejected_even_for_a_noncanonical_head
    {arm resolver : Nat} {input : List Nat}
    (wrong : arm ≠ (if input.contains resolver then 1 else 0)) :
    dynamicInputAgrees true none false arm resolver input = false := by
  cases result : dynamicInputAgrees true none false arm resolver input with
  | false => rfl
  | true => exact False.elim (wrong (every_fresh_shared_head_checks_the_actual_input result))

theorem retained_preview_does_not_reconsult_a_new_callback_value
    (head : Bool) (selected : Option RouteArm) (arm resolver : Nat) (input : List Nat) :
    dynamicInputAgrees head selected true arm resolver input = true := by
  simp [dynamicInputAgrees]

theorem committed_choice_does_not_reconsult_a_new_callback_value
    (head : Bool) (chosen : RouteArm) (arm resolver : Nat) (input : List Nat) :
    dynamicInputAgrees head (some chosen) false arm resolver input = true := by
  simp [dynamicInputAgrees]

theorem singleton_head_input_contract_agrees_with_the_old_logical_rule
    {controller view : Nat} (selected : Option RouteArm) (held : Bool)
    (arm resolver : Nat) (input : List Nat) :
    dynamicInputAgrees (controller == view) selected held arm resolver input =
      (some controller != some view || selected.isSome || held ||
        arm == (if input.contains resolver then 1 else 0)) := by
  rfl

/-- A shared decision never gives its caller another logical view's action.
This predicate is required after both normal and fallback metadata lookup. -/
def offerRowWithinIssuedView (image : RustDescriptorImage) (cut : PublicOperationCut)
    (row : Nat) : Bool :=
  image.eventView? row == some cut.target.view &&
    match image.eventEffIndex? row, image.eventLane? row with
    | some source, some lane => decide (cut.target.start ≤ source ∧ source < cut.target.stop) &&
        cut.target.ownedLanes.contains lane
    | _, _ => false

theorem a_materialized_offer_keeps_its_logical_view_and_region
    {image : RustDescriptorImage} {cut : PublicOperationCut} {row : Nat}
    (accepted : offerRowWithinIssuedView image cut row = true) :
    image.eventView? row = some cut.target.view ∧
      ∃ source lane, image.eventEffIndex? row = some source ∧ image.eventLane? row = some lane ∧
        cut.target.start ≤ source ∧ source < cut.target.stop ∧ lane ∈ cut.target.ownedLanes := by
  unfold offerRowWithinIssuedView at accepted
  have fields := Bool.and_eq_true_iff.mp accepted
  refine ⟨beq_iff_eq.mp fields.1, ?_⟩
  cases sourceAt : image.eventEffIndex? row with
  | none => simp [sourceAt] at fields
  | some source =>
      cases laneAt : image.eventLane? row with
      | none => simp [sourceAt, laneAt] at fields
      | some lane =>
          have rest : (cut.target.start ≤ source ∧ source < cut.target.stop) ∧
              lane ∈ cut.target.ownedLanes := by
            simpa [sourceAt, laneAt] using fields.2
          exact ⟨source, lane, rfl, rfl, rest.1.1, rest.1.2, rest.2⟩

theorem other_view_fallback_metadata_cannot_be_published
    {image : RustDescriptorImage} {cut : PublicOperationCut} {row view : Nat}
    (belongs : image.eventView? row = some view) (other : view ≠ cut.target.view) :
    offerRowWithinIssuedView image cut row = false := by
  simp [offerRowWithinIssuedView, belongs, other]

/-- Additional shared-controller qualification inside the existing candidate
pipeline. Source readiness, fresh/retained roll preparation, payload custody
and transport admission remain mandatory existing guards of that pipeline. -/
def sharedControllerCandidateCheck (choreo : Choreo) (image : RustDescriptorImage)
    (before : ActorProgressObservation) (cut : PublicOperationCut)
    (registered : ResolverImageKey) (rendezvous scope resolver : Nat)
    (choices : List (List (Nat × Nat))) (row : DecodedActorRow) (input : List Nat) : Bool :=
  scopeInvocationCheck choreo image before cut registered rendezvous scope resolver &&
    coownedQueryInputAgrees choreo cut choices before row input &&
    offerRowWithinIssuedView image cut row.eventId

theorem a_shared_candidate_binds_source_scope_owner_input_and_its_own_view
    {choreo : Choreo} {image : RustDescriptorImage}
    {before : ActorProgressObservation} {cut : PublicOperationCut}
    {registered : ResolverImageKey} {rendezvous scope resolver arm : Nat}
    {choices : List (List (Nat × Nat))} {row : DecodedActorRow} {input : List Nat}
    {memberships : List (Nat × Nat)}
    (accepted : sharedControllerCandidateCheck choreo image before cut registered
      rendezvous scope resolver choices row input = true)
    (outgoing : row.actionId.side ≠ .receive)
    (pathAt : canonicalEventRoutePath? (canonicalProgramSource choreo) row.actionId.event =
      some memberships)
    (member : (scope, arm) ∈ memberships)
    (unknown : before.doneState.selected scope = none)
    (noPreview : choices.any (fun entries => entries.any (fun entry => entry.1 == scope)) = false) :
    registered = { rendezvous, program := programImageKey image, resolver } ∧
      arm = (if input.contains resolver then 1 else 0) ∧
      image.eventView? row.eventId = some cut.target.view ∧
      ∃ source columns site reference,
        scopeCertificate? choreo image scope resolver = some (source, columns, site) ∧
        sourceRouteSite? choreo scope = some site ∧ site.resolver = some resolver ∧
        sourceHeadReference? source columns site = some reference ∧
        columns.selectedActor? before.doneState.selected reference = some before.actor := by
  have parts := Bool.and_eq_true_iff.mp accepted
  have checks := Bool.and_eq_true_iff.mp parts.1
  obtain ⟨registration, source, columns, site, certificate, invoked, siteAt, dynamic⟩ :=
    an_invocation_binds_its_scope_resolver_and_registration_image checks.1
  obtain ⟨_, _, _, _, _, _, _, _, head, reference, referenceAt, ownerAt⟩ :=
    an_accepted_invocation_uses_one_source_cut invoked
  have inputAt := a_public_candidate_at_any_shared_head_checks_its_actual_result
    checks.2 outgoing pathAt member siteAt dynamic head unknown noPreview
  have viewAt := (a_materialized_offer_keeps_its_logical_view_and_region parts.2).1
  exact ⟨registration, inputAt, viewAt, source, columns, site, reference,
    certificate, siteAt, dynamic, referenceAt, ownerAt⟩

/-- Reentry derives its base from the existing source preparation. Neither an
old selection nor a caller-supplied fresh snapshot may be substituted. Real
retained children and completion credits use the existing source function. -/
def preparedControllerCheck (image : RustDescriptorImage) (choreo : Choreo)
    (before : ActorProgressObservation) (cut : PublicOperationCut)
    (registered : ResolverImageKey) (rendezvous scope resolver : Nat)
    (previousPath nextPath rollScope event : Nat) (credits : List Nat)
    (preview : Bool) : Bool :=
  (show Option Bool from do
    let data ← image.decodeActorOrder? choreo
    let previous ← data.normalized.paths[previousPath]?
    let rolls ← choreo.canonicalActorRollRows? image.role
    let (actual, base) ← prepareObservedActorBody? image choreo before
      previousPath nextPath rollScope event credits
    let preserved := sourceIndependentRetainedChildren data previous rolls credits actual event
    pure (sourceRestartEntryHeadersMatch (canonicalProgramSource choreo) image data before actual
      preserved preview &&
      scopeInvocationCheck choreo image base cut registered rendezvous scope resolver)).getD false

theorem a_prepared_shared_invocation_uses_the_source_reset_and_entry_guard
    {image : RustDescriptorImage} {choreo : Choreo}
    {before : ActorProgressObservation} {cut : PublicOperationCut} {registered : ResolverImageKey}
    {rendezvous scope resolver previousPath nextPath rollScope event : Nat}
    {credits : List Nat} {preview : Bool}
    (accepted : preparedControllerCheck image choreo before cut registered rendezvous scope resolver
      previousPath nextPath rollScope event credits preview = true) :
    ∃ data previous rolls actual base,
      image.decodeActorOrder? choreo = some data ∧
      data.normalized.paths[previousPath]? = some previous ∧
      choreo.canonicalActorRollRows? image.role = some rolls ∧
      prepareObservedActorBody? image choreo before previousPath nextPath rollScope event credits =
        some (actual, base) ∧
      sourceRestartEntryHeadersMatch (canonicalProgramSource choreo) image data before actual
        (sourceIndependentRetainedChildren data previous rolls credits actual event) preview = true ∧
      scopeInvocationCheck choreo image base cut registered rendezvous scope resolver = true := by
  unfold preparedControllerCheck at accepted
  have unwrap {value : Option Bool} (ok : value.getD false = true) : value = some true := by
    cases value with
    | none => simp at ok
    | some value => simpa using ok
  have found := unwrap accepted
  obtain ⟨data, dataAt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨previous, previousAt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨rolls, rollsAt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨pair, preparedAt, found⟩ := Option.bind_eq_some_iff.mp found
  rcases pair with ⟨actual, base⟩
  have fields := Bool.and_eq_true_iff.mp (Option.some.inj found)
  exact ⟨data, previous, rolls, actual, base, dataAt, previousAt,
    rollsAt, preparedAt, fields.1, fields.2⟩

/-- Header issuance is not actual value authority. Under the existing checked
resource history a ready row is located in carrier custody OR remains only
an accepted-future witness. This theorem intentionally retains that latter
zero-authority case; the new controller relation never promotes it. -/
theorem a_shared_head_still_requires_the_existing_actual_carrier_history
    {sample : ActorAdmissionObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {data : DecodedActorOrder} {path : NormalizedPath} {row : DecodedActorRow}
    {Frame : Type} {first : (Nat × Nat × Nat × Nat) → Prop}
    {initialValue : Nat × Nat × Nat × Nat}
    {state : EndpointTransfer.Observation (Nat × Nat × Nat × Nat) Frame}
    (checked : sample.check image choreo = true)
    (decoded : image.decodeActorOrder? choreo = some data)
    (selected : data.normalized.paths[sample.pathIndex]? = some path)
    (member : row ∈ data.activeRows path)
    (ready : sourceRowReady data path sample.snapshot row = true)
    (other : (Nat × Nat × Nat × Nat) → Prop)
    (history : ResourceHeaderExecution first (EndpointTransfer.initial initialValue)
      (fun value => observedResourceTag? sample.snapshot row.view = some value ∨ other value) state)
    (initialHeaders : ∀ value, first value ↔ value = initialValue) :
    ∃ view, observedActorView? sample.snapshot row.view = some view ∧
      observedResourceTag? sample.snapshot row.view = some (sample.snapshot.actor, view.header) ∧
      (TransferValueLocated (sample.snapshot.actor, view.header) state ∨
        (sample.snapshot.actor, view.header) ∈ state.acceptedFutures) := by
  exact a_ready_admitted_row_has_its_actual_carrier_custody
    checked decoded selected member ready other history initialHeaders

private def wire (sender receiver label : Nat) : Source := .send {
  sender := { component := 0, role := sender }
  receiver := { component := 0, role := receiver }
  label, payload := .wire 0
}

private def loan (sender receiver resource : Nat) : Source := .send {
  sender := { component := 0, role := sender }
  receiver := { component := 0, role := receiver }
  label := 1, payload := .endpoint { component := 0, role := resource }
}

private def filmInputs : Source :=
  .route (some 1525) (.route none (wire 14 32 60) (wire 73 7 51)) (wire 14 32 62)

private def filmLoans : Source :=
  .seq (loan 11 67 14) (.seq (loan 30 67 73) filmInputs)

private def filmSite : RouteSite := {
  start := 2, resolver := some 1525,
  left := .route none (wire 14 32 60) (wire 73 7 51), right := wire 14 32 62
}

private def filmChoreo : Choreo :=
  .seq (.send 11 67 1 (4294967296 + 14))
    (.seq (.send 30 67 1 (4294967296 + 73))
      (.route (.dynamic 1525) (.route .intrinsic (.send 14 32 60 0) (.send 73 7 51 0))
        (.send 14 32 62 0)))

private def filmColumns : DecodedProgramColumns := {
  atomCount := 5, routeResolverCount := 2, routeParticipantCount := 0,
  scopeMarkerCount := 0, scopeMarkerOffset := 0,
  actorBindings := [(11, 67), (30, 67), (67, 32), (67, 7), (67, 32)],
  actorDecisions := [], initialActors := [(14, 11), (73, 30)]
}

/-- A concrete actual-loan source, not a supplied owner table, places all
three possible input senders at actor67 on each normalized selected path. -/
theorem actual_14_and_73_loans_have_one_source_actor :
    (EndpointDelegation.normalize filmLoans).any (fun normalized =>
      normalized.paths.all fun path =>
        path.bindings.all fun (event, binding) =>
          event < 2 || binding.senderActor == 67) = true := by decide

theorem nested_film_heads_include_both_real_logical_views :
    filmSite ∈ routeSites filmLoans 0 ∧
      filmSite.hasHeadView 14 = true ∧ filmSite.hasHeadView 73 = true ∧
      filmSite.hasHeadView 67 = false ∧ filmSite.hasHeadView 7 = false := by decide

theorem actual_loan_paths_validate_the_common_head_reference :
    (EndpointDelegation.normalize filmLoans).any (fun normalized =>
      normalized.paths.all (filmColumns.sourcePathMatches (canonicalProgramSource filmChoreo).markers)) = true ∧
    sourceHeadReference? filmLoans filmColumns filmSite = some 67 := by decide

theorem mixed_head_metadata_binds_the_shared_source_identity :
    sourceRouteSite? filmChoreo 0 = some filmSite ∧
    ((canonicalProgramSource filmChoreo).resolvers.head?).bind (·.controller) = some 14 ∧
    (compiledResolverAt? filmChoreo 0).bind (·.controller) = some 14 ∧
    scopeHeadView filmChoreo 0 14 = true ∧ scopeHeadView filmChoreo 0 73 = true := by decide

private def exposurePatternInputs : Source :=
  .route (some 1526) (.route none (wire 10 6 77) (wire 65 44 78)) (wire 10 6 77)

private def exposurePatternLoans : Source :=
  .seq (loan 11 67 10) (.seq (loan 11 67 65) exposurePatternInputs)

theorem actual_10_and_65_loans_have_one_source_actor :
    (EndpointDelegation.normalize exposurePatternLoans).any (fun normalized =>
      normalized.paths.all fun path =>
        path.bindings.all fun (event, binding) => event < 2 || binding.senderActor == 67) = true := by decide

private def oppositeColumns : DecodedProgramColumns := {
  atomCount := 2, routeResolverCount := 0, routeParticipantCount := 0,
  scopeMarkerCount := 0, scopeMarkerOffset := 0,
  actorBindings := [(256, 0), (257, 0)],
  actorDecisions := [{ scope := 0, left := 67, right := 6 },
    { scope := 0, left := 6, right := 67 }],
  initialActors := []
}

private def twoHeads : List SourceHead := [
  { event := 0, endpoint := { component := 0, role := 14 } },
  { event := 1, endpoint := { component := 0, role := 73 } }
]

theorem equal_possible_actors_do_not_merge_opposite_owner_functions :
    oppositeColumns.selectedActor? (fun _ => some .left) 256 = some 67 ∧
    oppositeColumns.selectedActor? (fun _ => some .right) 256 = some 6 ∧
    oppositeColumns.selectedActor? (fun _ => some .left) 257 = some 6 ∧
    oppositeColumns.selectedActor? (fun _ => some .right) 257 = some 67 ∧
    commonHeadReference? oppositeColumns twoHeads = none := by decide

theorem split_owner_heads_are_refused :
    commonHeadReference? { oppositeColumns with actorBindings := [(67, 0), (6, 0)] }
      twoHeads = none := by decide

end Hibana.CoownedController
