import Hibana.Authority
import Hibana.PublicCandidateAdmission

/-!
Local query/admission correspondence for an ordinary offer preview. This does
not prove Rust memory refinement or distributed progress. The production patch
copies the already used candidate arm query into final ordinary preparation;
no source, entry, ownership, lane, interest, custody or transport guard changes.

`history` is the existing actor's committed route selection. `preview` is the
answer of its existing read-only preview query at the same immutable cut. It
may use a live selected arm, poll-ready evidence or an actual parked branch.
`requested` is the arm derived from the exact candidate's conflict row.
-/
namespace Hibana.OrdinaryPreviewAdmission

inductive ArmView where
  | committed
  | preview
  deriving DecidableEq

abbrev Choices := Nat → Option RouteArm
abbrev Completion := Nat → RouteArm → Bool
abbrev ArmQuery := Nat → ArmView → Option RouteArm

/-- Exact branch shape of selected_arm_for_reentry_preview_conflict. A
different candidate arm masks history only after that old arm is complete. -/
def reentryFallback (history requested : Option RouteArm)
    (complete : RouteArm → Bool) : Option RouteArm :=
  match history with
  | none => none
  | some selected =>
      if requested.any (fun proposed => decide (proposed ≠ selected)) && complete selected
      then none else some selected

/-- The second query is a thunk, matching Rust's lazy Option::or_else. -/
def previewFirst (answer : Option RouteArm) (fallback : Unit → Option RouteArm) :
    Option RouteArm :=
  match answer with
  | some arm => some arm
  | none => fallback ()

def discoveryQuery (history preview requested : Choices) (complete : Completion) : ArmQuery :=
  fun scope view => match view with
  | .committed => history scope
  | .preview => previewFirst (preview scope)
      (fun _ => reentryFallback (history scope) (requested scope) (complete scope))

/-- The corrected prepare_ordinary_send callback. This is deliberately
separate from discovery so their whole callback equality can be checked. -/
def preparationQuery (history preview requested : Choices) (complete : Completion) : ArmQuery :=
  fun scope view => match view with
  | .committed => history scope
  | .preview => match preview scope with
      | some arm => some arm
      | none => reentryFallback (history scope) (requested scope) (complete scope)

/-- Legacy ordinary materialization used only this incomplete callback. -/
def legacyQuery (history preview : Choices) : ArmQuery :=
  fun scope view => match view with
  | .committed => history scope
  | .preview => preview scope

/-- An ordinary source row passes a no-conflict guard before this callback.
preview_conflict_arm immediately returns None for that exact row. -/
def ordinaryQuery (history preview : Choices) (complete : Completion) : ArmQuery :=
  preparationQuery history preview (fun _ => none) complete

theorem no_candidate_conflict_returns_exact_committed_history
    (history : Option RouteArm) (complete : RouteArm → Bool) :
    reentryFallback history none complete = history := by
  cases history <;> rfl

theorem an_unknown_choice_cannot_be_created_by_the_fallback
    (requested : Option RouteArm) (complete : RouteArm → Bool) :
    reentryFallback none requested complete = none := rfl

theorem a_completed_opposite_reentry_does_not_reuse_the_old_arm
    (old next : RouteArm) (different : old ≠ next) :
    reentryFallback (some old) (some next) (fun _ => true) = none := by
  cases old with
  | left =>
      cases next with
      | left => exact False.elim (different rfl)
      | right => rfl
  | right =>
      cases next with
      | left => rfl
      | right => exact False.elim (different rfl)

theorem an_unfinished_visit_keeps_its_existing_choice
    (old next : RouteArm) :
    reentryFallback (some old) (some next) (fun _ => false) = some old := by
  cases old <;> cases next <;> rfl

theorem a_matching_candidate_keeps_the_committed_arm
    (arm : RouteArm) (complete : RouteArm → Bool) :
    reentryFallback (some arm) (some arm) complete = some arm := by
  cases arm <;> rfl

theorem a_live_preview_never_demands_the_fallback
    (arm : RouteArm) (fallback : Unit → Option RouteArm) :
    previewFirst (some arm) fallback = some arm := rfl

theorem no_live_preview_demands_exactly_the_existing_fallback
    (fallback : Unit → Option RouteArm) :
    previewFirst none fallback = fallback () := rfl

theorem candidate_discovery_and_preparation_use_identical_arm_answers
    (history preview requested : Choices) (complete : Completion) :
    discoveryQuery history preview requested complete =
      preparationQuery history preview requested complete := by
  funext scope view
  cases view with
  | committed => rfl
  | preview =>
      cases preview scope <;> rfl

theorem ordinary_preview_is_live_answer_then_current_history
    (history preview : Choices) (complete : Completion) (scope : Nat) :
    ordinaryQuery history preview complete scope .preview =
      previewFirst (preview scope) (fun _ => history scope) := by
  unfold ordinaryQuery preparationQuery
  cases preview scope with
  | none => exact no_candidate_conflict_returns_exact_committed_history _ _
  | some arm => rfl

theorem ordinary_fallback_does_not_need_a_completion_walk
    (history preview : Choices) (first second : Completion) :
    ordinaryQuery history preview first = ordinaryQuery history preview second := by
  funext scope view
  cases view with
  | committed => rfl
  | preview =>
      rw [ordinary_preview_is_live_answer_then_current_history,
        ordinary_preview_is_live_answer_then_current_history]

theorem ordinary_materialization_does_not_change_committed_queries
    (history preview : Choices) (complete : Completion) (scope : Nat) :
    ordinaryQuery history preview complete scope .committed = history scope := rfl

theorem a_fresh_or_parked_preview_keeps_priority_over_history
    (history preview : Choices) (complete : Completion) (scope : Nat) (arm : RouteArm)
    (live : preview scope = some arm) :
    ordinaryQuery history preview complete scope .preview = some arm := by
  rw [ordinary_preview_is_live_answer_then_current_history, live]
  rfl

theorem withdrawn_unknown_evidence_is_not_resurrected
    (history preview : Choices) (complete : Completion) (scope : Nat)
    (uncommitted : history scope = none) (withdrawn : preview scope = none) :
    ordinaryQuery history preview complete scope .preview = none := by
  rw [ordinary_preview_is_live_answer_then_current_history, withdrawn]
  exact uncommitted

theorem an_acknowledged_original_choice_remains_available_to_an_ordinary_suffix
    (history preview : Choices) (complete : Completion) (scope : Nat) (arm : RouteArm)
    (committed : history scope = some arm) (noLiveEvidence : preview scope = none) :
    ordinaryQuery history preview complete scope .preview = some arm := by
  rw [ordinary_preview_is_live_answer_then_current_history, noLiveEvidence]
  exact committed

theorem all_actor_views_read_the_same_committed_history
    {View : Type} (history : Choices) (preview : View → Choices) (complete : Completion)
    (one two : View) (scope : Nat) :
    ordinaryQuery history (preview one) complete scope .committed =
      ordinaryQuery history (preview two) complete scope .committed := rfl

theorem two_views_without_a_live_preview_recover_the_same_actual_history
    {View : Type} (history : Choices) (preview : View → Choices) (complete : Completion)
    (one two : View) (scope : Nat)
    (oneAbsent : preview one scope = none) (twoAbsent : preview two scope = none) :
    ordinaryQuery history (preview one) complete scope .preview =
      ordinaryQuery history (preview two) complete scope .preview := by
  rw [ordinary_preview_is_live_answer_then_current_history,
    ordinary_preview_is_live_answer_then_current_history, oneAbsent, twoAbsent]

/-- Shape of the unchanged preview_arm_from_scope_slot. Error represents its
invariant stop, not another absent answer that a fallback could override.
`parked` is supplied by the unchanged actual-view/operation scan. -/
def checkedLivePreview (history : Option RouteArm) (complete : RouteArm → Bool)
    (pollReady parked : Option RouteArm) : Except Unit (Option RouteArm) :=
  let selected := history.filter fun arm => !complete arm
  match selected, pollReady with
  | some selected, some ready =>
      if selected = ready then .ok (some selected) else .error ()
  | some selected, none => .ok (some selected)
  | none, some ready => .ok (some ready)
  | none, none => .ok parked

def checkedOrdinaryPreview (history : Option RouteArm) (complete : RouteArm → Bool)
    (pollReady parked : Option RouteArm) : Except Unit (Option RouteArm) :=
  (checkedLivePreview history complete pollReady parked).map
    (fun answer => previewFirst answer (fun _ => reentryFallback history none complete))

theorem a_live_conflict_cannot_be_hidden_by_the_new_fallback :
    checkedOrdinaryPreview (some .left) (fun _ => false) (some .right) none =
      .error () := by rfl

theorem consumed_ready_evidence_without_a_commit_supplies_no_choice :
    checkedOrdinaryPreview none (fun _ => true) none none = .ok none := rfl

theorem a_new_ready_arm_after_completion_keeps_its_exact_choice :
    checkedOrdinaryPreview (some .left) (fun _ => true) (some .right) none =
      .ok (some .right) := rfl

theorem a_real_parked_other_view_keeps_its_exact_choice :
    checkedOrdinaryPreview (some .left) (fun _ => true) none (some .right) =
      .ok (some .right) := rfl

/-- Concrete missing-history counterexample, using the existing source
predicate for an ordinary continuation outside the predecessor's route.
Completion can mask the live preview; it does not erase committed choice. -/
theorem completed_route_history_is_required_by_the_existing_suffix_predicate :
    checkedLivePreview (some .left) (fun _ => true) none none = .ok none ∧
    checkedOrdinaryPreview (some .left) (fun _ => true) none none = .ok (some .left) ∧
    sourcePriorChoicesKnown (fun _ => none) [] [(0, 0)] = false ∧
    sourcePriorChoicesKnown (fun _ => some .left) [] [(0, 0)] = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Total control-flow model of enabled_candidate. Eligibility and entry are
the unchanged functions, not caller-provided evidence that admission passed. -/
def discover {Grant Blocker EntryError : Type}
    (eligibility : ArmQuery → Except Blocker Grant)
    (entry : Grant → Except EntryError Grant) (query : ArmQuery) : Option Grant :=
  match eligibility query with
  | .error _ => none
  | .ok enabled => (entry enabled).toOption

/-- Total ordinary-preparation control flow. Original metadata/interest checks
run first. Every eligibility error, after its existing classification, still
returns no preview. Every entry rejection still returns no preview. -/
def prepare {Grant Blocker EntryError : Type}
    (metadataValid : Bool) (eligibility : ArmQuery → Except Blocker Grant)
    (classify : Blocker → EntryError) (entry : Grant → Except EntryError Grant)
    (query : ArmQuery) : Except Unit (Option Grant) :=
  if metadataValid then
    match (eligibility query).mapError classify with
    | .error _ => .ok none
    | .ok enabled => .ok ((entry enabled).toOption)
  else .error ()

theorem corrected_preparation_rechecks_the_full_discovery_admission
    {Grant Blocker EntryError : Type}
    (eligibility : ArmQuery → Except Blocker Grant)
    (classify : Blocker → EntryError) (entry : Grant → Except EntryError Grant)
    (history preview requested : Choices) (complete : Completion) :
    prepare true eligibility classify entry (preparationQuery history preview requested complete) =
      .ok (discover eligibility entry (discoveryQuery history preview requested complete)) := by
  rw [candidate_discovery_and_preparation_use_identical_arm_answers]
  unfold prepare discover
  cases eligibility (preparationQuery history preview requested complete) <;> rfl

theorem original_metadata_guards_still_reject_before_admission
    {Grant Blocker EntryError : Type}
    (eligibility : ArmQuery → Except Blocker Grant)
    (classify : Blocker → EntryError) (entry : Grant → Except EntryError Grant)
    (query : ArmQuery) :
    prepare false eligibility classify entry query = .error () := rfl

theorem every_existing_eligibility_rejection_still_returns_no_preview
    {Grant Blocker EntryError : Type}
    (eligibility : ArmQuery → Except Blocker Grant)
    (classify : Blocker → EntryError) (entry : Grant → Except EntryError Grant)
    (query : ArmQuery) (reason : Blocker) (rejected : eligibility query = .error reason) :
    prepare true eligibility classify entry query = .ok none := by
  unfold prepare
  rw [rejected]
  rfl

theorem every_existing_entry_custody_rejection_still_returns_no_preview
    {Grant Blocker EntryError : Type}
    (eligibility : ArmQuery → Except Blocker Grant)
    (classify : Blocker → EntryError) (entry : Grant → Except EntryError Grant)
    (query : ArmQuery) (enabled : Grant) (reason : EntryError)
    (eligible : eligibility query = .ok enabled) (rejected : entry enabled = .error reason) :
    prepare true eligibility classify entry query = .ok none := by
  unfold prepare
  rw [eligible]
  change Except.ok ((entry enabled).toOption) = Except.ok none
  rw [rejected]
  rfl

theorem an_admitted_candidate_is_materialized_with_the_same_final_grant
    {Grant Blocker EntryError : Type}
    (eligibility : ArmQuery → Except Blocker Grant)
    (classify : Blocker → EntryError) (entry : Grant → Except EntryError Grant)
    (history preview requested : Choices) (complete : Completion) (grant : Grant)
    (accepted : discover eligibility entry
      (discoveryQuery history preview requested complete) = some grant) :
    prepare true eligibility classify entry
      (preparationQuery history preview requested complete) = .ok (some grant) := by
  rw [corrected_preparation_rechecks_the_full_discovery_admission, accepted]

/-- The unchanged source model still requires current outgoing receipts.
Recovering historical choice is not retained-completion authority. -/
theorem recovering_choice_does_not_replace_current_outgoing_prerequisites
    (source : CanonicalProgramSource) (rolls : List DecodedRollRow)
    (image : RustDescriptorImage) (choreo : Choreo) (retained : List Nat)
    (data : DecodedActorOrder) (path : EndpointDelegation.NormalizedPath)
    (before : ActorProgressObservation) (row : DecodedActorRow)
    (outgoing : row.actionId.side ≠ .receive)
    (ready : (sourceOutgoingPriorChoicesKnown source rolls retained data path before row &&
      sourceCurrentCandidateReady image choreo retained data path before row) = true) :
    sourceRowReady data path before row = true :=
  a_retained_outgoing_choice_still_requires_current_prerequisites
    source rolls image choreo retained data path before row outgoing ready

end Hibana.OrdinaryPreviewAdmission
