import Hibana.CompatibleGuardImage
import Hibana.NonrepeatingGuardChoice
import Hibana.ActualGuardScope

namespace Hibana.PositiveEntryChoice
open EndpointDelegation

/-- A guard outside every source body cannot lose its enclosing choice via a
measured body reset. Actual route-only resets are checked against the complete
immutable parent catalog, including inactive arms. Both updates belong to the
same history; no normalized path is frozen across it. -/
theorem the_actual_nonrepeating_guard_survives_every_checked_choice_update
    {image : RustDescriptorImage} {choreo : Choreo}
    {session scope guard first stop : Nat} {arm : RouteArm}
    {initial final : ActorProgressObservation × Nat}
    (nonrepeating : sourceEventNonrepeating (canonicalProgramSource choreo) guard = true)
    (bounds : routeBounds? (canonicalProgramSource choreo).markers scope = some (first, stop))
    (inside : first ≤ guard ∧ guard < stop)
    (imageChecked : imageChoiceResetFree image scope = true)
    (history : CheckedChoiceHistory image choreo session initial final)
    (known : initial.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    final.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  induction history with
  | refl => exact known
  | measured prior actual ih =>
    exact an_unreset_source_choice_survives_its_measured_suffix
      (the_actual_nonrepeating_guard_protects_choice_through_every_body_history
        nonrepeating bounds inside actual ih) ih
  | body prior actual ih =>
    exact a_nonrepeating_guard_choice_survives_the_actual_prepared_base
      nonrepeating bounds inside actual ih
  | route prior actual ih =>
    exact an_actual_route_only_reset_preserves_the_checked_outer_choice imageChecked actual ih

/-- A real owned guard's exact accepted source occurrence excludes a later
owned operation in an incompatible arm of the same nonresetting route.

The source-event and image-slot checks are over immutable decoded inputs. The
only evolving premises are checked actual operations and their copied choice
updates. Resource absence, an invented owner and a future-acquisition ban are
not assumptions. This stronger operation theorem includes owned receives.

Using it in runtime catalog filtering additionally requires the Rust update
refinement described by CheckedChoiceHistory; this theorem alone is not a new
runtime admission path or a complete distributed ownership theorem. -/
theorem an_incompatible_owned_operation_cannot_follow_the_nonrepeating_guard
    {image : RustDescriptorImage} {choreo : Choreo}
    {session scope slot first stop firstCount lastCount : Nat}
    {guard attempted : ActorCommitObservation}
    {guardWire attemptedWire : OwnedWireObservation}
    {guardFacts attemptedFacts : OwnedCommitFacts}
    {guardArm attemptedArm : RouteArm}
    {guardPath attemptedPath : List (Nat × Nat)}
    (guardChecked : guard.ownedCheck image choreo guardWire session = true)
    (guardDecoded : guard.ownedFacts? image choreo = some guardFacts)
    (guardAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      guardFacts.effIndex = some guardPath)
    (guardMember : guardPath.find? (fun row => row.1 == scope) =
      some (scope, encodeRouteArm guardArm))
    (slotBounded : slot < image.routeScopeCount)
    (scopeAt : image.decodeRouteScope? slot = some scope)
    (nonrepeating : sourceEventNonrepeating (canonicalProgramSource choreo)
      guardFacts.effIndex = true)
    (bounds : routeBounds? (canonicalProgramSource choreo).markers scope = some (first, stop))
    (inside : first ≤ guardFacts.effIndex ∧ guardFacts.effIndex < stop)
    (imageChecked : imageChoiceResetFree image scope = true)
    (history : CheckedChoiceHistory image choreo session
      (guard.after, firstCount) (attempted.before, lastCount))
    (attemptedDecoded : attempted.ownedFacts? image choreo = some attemptedFacts)
    (attemptedAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      attemptedFacts.effIndex = some attemptedPath)
    (attemptedMember : attemptedPath.find? (fun row => row.1 == scope) =
      some (scope, encodeRouteArm attemptedArm))
    (opposite : guardArm ≠ attemptedArm) :
    attempted.ownedCheck image choreo attemptedWire session = false := by
  have learned := an_owned_guard_commits_its_real_declared_choice
    guardChecked guardDecoded guardAt guardMember slotBounded scopeAt
  have retained := the_actual_nonrepeating_guard_survives_every_checked_choice_update
    nonrepeating bounds inside imageChecked history learned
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
