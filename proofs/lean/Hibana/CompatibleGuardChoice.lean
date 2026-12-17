import Hibana.ActorChoiceOrigin
import Hibana.OwnedCommit
import Hibana.PublicCandidateAdmission

namespace Hibana.PositiveEntryChoice
open EndpointDelegation

/-- A finite query over the actual source markers. It does not select a
normalization path or assume that any resource remains absent. A successful
body-reset lookup must name one of these markers. No global bound is guessed. -/
def sourceRouteResetFree (source : CanonicalProgramSource) (scope : Nat) : Bool :=
  source.markers.all fun marker =>
    sourceRollResetsRoute? source (marker.scope - 8192) scope != some true

theorem a_complete_source_reset_check_excludes_every_resetting_body
    {source : CanonicalProgramSource} {scope body : Nat}
    (checked : sourceRouteResetFree source scope = true) :
    sourceRollResetsRoute? source body scope ≠ some true := by
  intro resets
  have actual := resets
  unfold sourceRollResetsRoute? at resets
  obtain ⟨index, indexAt, remaining⟩ := Option.bind_eq_some_iff.mp resets
  obtain ⟨marker, markerAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  have selected := List.find?_some indexAt
  simp only [markerAt] at selected
  have scopeAt : marker.scope = 8192 + body :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp selected).1
  have sameBody : marker.scope - 8192 = body := by omega
  have row := List.all_eq_true.mp checked marker (List.mem_of_getElem? markerAt)
  simp [sameBody, actual] at row

private theorem successful_option_mapM_has_every_input
    {α β : Type} {f : α → Option β} {inputs : List α} {outputs : List β} {item : α}
    (mapped : inputs.mapM f = some outputs) (member : item ∈ inputs) :
    ∃ output, f item = some output := by
  induction inputs generalizing outputs with
  | nil => simp at member
  | cons head tail ih =>
    cases headAt : f head with
    | none => simp [headAt] at mapped
    | some output =>
      cases tailAt : tail.mapM f with
      | none => simp [headAt, tailAt] at mapped
      | some rest =>
        rcases List.mem_cons.mp member with same | remaining
        · subst item
          exact ⟨output, headAt⟩
        · exact ih tailAt remaining

theorem a_successful_source_reset_reads_each_existing_choice
    {source : CanonicalProgramSource} {body scope : Nat} {arm : RouteArm}
    {before after : List (Nat × Option RouteArm)}
    (reset : resetObservedChoices? source body before = some after)
    (known : before.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    ∃ clear, sourceRollResetsRoute? source body scope = some clear := by
  have member := List.mem_of_find?_eq_some known
  obtain ⟨output, read⟩ := successful_option_mapM_has_every_input reset member
  change (do
    let clear ← sourceRollResetsRoute? source body scope
    pure (scope, if clear then none else some arm)) = some output at read
  obtain ⟨clear, readAt, _⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨clear, readAt⟩

theorem a_checked_owned_commit_publishes_its_exact_source_occurrence
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session : Nat} {facts : OwnedCommitFacts}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts) :
    publishedObservedChoices? (canonicalProgramSource choreo) facts.effIndex
      sample.before.choices = some sample.after.choices := by
  have sourceAt := decoded_owned_commit_retains_its_source_facts decoded
  have wireAt := decoded_owned_source_facts_bind_wire_columns sourceAt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, publication⟩ :=
    accepted_actor_commit_matches_source_progress (Bool.and_eq_true_iff.mp checked).1
  simpa only [wireAt.1, Option.bind_some, OwnedCommitFacts.sourceFacts] using publication

theorem an_actual_owned_guard_teaches_its_existing_local_choice
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session scope : Nat} {facts : OwnedCommitFacts}
    {arm : RouteArm} {memberships : List (Nat × Nat)} {previous : Option RouteArm}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (pathAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      facts.effIndex = some memberships)
    (member : memberships.find? (fun row => row.1 == scope) =
      some (scope, encodeRouteArm arm))
    (slot : sample.before.choices.find? (fun row => row.1 == scope) =
      some (scope, previous)) :
    sample.after.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  exact a_source_occurrence_publishes_its_observed_local_choice pathAt member slot
    (a_checked_owned_commit_publishes_its_exact_source_occurrence checked decoded)

/-- Every intermediate path and body visit remains whatever the same actual
measured history recorded. The finite immutable check, not a fixed path or a
caller-supplied no-acquisition suffix, supplies the unreset condition. -/
theorem a_source_reset_free_choice_has_an_unreset_measured_history
    {image : RustDescriptorImage} {choreo : Choreo} {session scope : Nat} {arm : RouteArm}
    {first last : ActorProgressObservation × Nat} {cleared : List Nat} {commits : Nat}
    (resetFree : sourceRouteResetFree (canonicalProgramSource choreo) scope = true)
    (history : ActorMeasuredHistory image choreo session first last cleared commits)
    (known : first.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    ActorChoiceUnresetHistory image choreo session scope first last := by
  induction history with
  | refl => exact .refl
  | @tail middle last earlier more count added earlierHistory step ih =>
    have middleKnows := an_unreset_source_choice_survives_its_measured_suffix ih known
    cases step with
    | quiet checked => exact .quiet ih checked
    | commit checked written => exact .commit ih checked written
    | @reentry sample wire before after roll operation checked prepared =>
      obtain ⟨base, baseAt, beforeAt, _, afterAt⟩ :=
        prepared_body_reentry_is_derived_before_commit prepared
      have reset := a_prepared_body_has_its_source_choice_reset baseAt
      obtain ⟨clear, clearAt⟩ := a_successful_source_reset_reads_each_existing_choice
        reset middleKnows
      have outside : sourceRollResetsRoute? (canonicalProgramSource choreo)
          sample.scope scope = some false := by
        cases clear with
        | false => exact clearAt
        | true =>
          exact False.elim
            (a_complete_source_reset_check_excludes_every_resetting_body resetFree clearAt)
      exact .fresh ih checked prepared outside

theorem a_source_reset_free_choice_survives_the_same_actual_history
    {image : RustDescriptorImage} {choreo : Choreo} {session scope : Nat} {arm : RouteArm}
    {first last : ActorProgressObservation × Nat} {cleared : List Nat} {commits : Nat}
    (resetFree : sourceRouteResetFree (canonicalProgramSource choreo) scope = true)
    (history : ActorMeasuredHistory image choreo session first last cleared commits)
    (known : first.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    last.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  exact an_unreset_source_choice_survives_its_measured_suffix
    (a_source_reset_free_choice_has_an_unreset_measured_history resetFree history known) known

/-- The same physical actor cannot commit an owned operation in the other
source arm after this real guard. It may choose different normalized paths in
the intervening history; successful publication must still respect the actual
unreset choice. The theorem is deliberately stronger than a receive-only case.
The caller must additionally prove the route-only reset/image boundary before
using this result to replace any complete-catalog done-bit check. -/
theorem an_incompatible_owned_operation_cannot_follow_the_actual_guard
    {image : RustDescriptorImage} {choreo : Choreo} {session scope : Nat}
    {guard attempted : ActorCommitObservation} {guardWire attemptedWire : OwnedWireObservation}
    {guardFacts attemptedFacts : OwnedCommitFacts} {guardArm attemptedArm : RouteArm}
    {guardPath attemptedPath : List (Nat × Nat)} {previous : Option RouteArm}
    {firstCount lastCount commits : Nat} {cleared : List Nat}
    (guardChecked : guard.ownedCheck image choreo guardWire session = true)
    (guardDecoded : guard.ownedFacts? image choreo = some guardFacts)
    (guardAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      guardFacts.effIndex = some guardPath)
    (guardMember : guardPath.find? (fun row => row.1 == scope) =
      some (scope, encodeRouteArm guardArm))
    (guardSlot : guard.before.choices.find? (fun row => row.1 == scope) =
      some (scope, previous))
    (resetFree : sourceRouteResetFree (canonicalProgramSource choreo) scope = true)
    (history : ActorMeasuredHistory image choreo session
      (guard.after, firstCount) (attempted.before, lastCount) cleared commits)
    (attemptedDecoded : attempted.ownedFacts? image choreo = some attemptedFacts)
    (attemptedAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      attemptedFacts.effIndex = some attemptedPath)
    (attemptedMember : attemptedPath.find? (fun row => row.1 == scope) =
      some (scope, encodeRouteArm attemptedArm))
    (opposite : guardArm ≠ attemptedArm) :
    attempted.ownedCheck image choreo attemptedWire session = false := by
  have learned := an_actual_owned_guard_teaches_its_existing_local_choice
    guardChecked guardDecoded guardAt guardMember guardSlot
  have retained := a_source_reset_free_choice_survives_the_same_actual_history
    resetFree history learned
  cases accepted : attempted.ownedCheck image choreo attemptedWire session with
  | false => rfl
  | true =>
    have publication := a_checked_owned_commit_publishes_its_exact_source_occurrence
      accepted attemptedDecoded
    have old := a_source_publication_preserves_existing_choice publication retained
    have next := an_actual_owned_guard_teaches_its_existing_local_choice
      accepted attemptedDecoded attemptedAt attemptedMember retained
    have same := Option.some.inj (old.symm.trans next)
    have equal : guardArm = attemptedArm := Option.some.inj (congrArg Prod.snd same)
    exact False.elim (opposite equal)

end Hibana.PositiveEntryChoice
