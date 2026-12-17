import Hibana.CompatibleGuardChoice

namespace Hibana.PositiveEntryChoice
open EndpointDelegation

/-- Extract the metadata check already required by a real checked commit.
This does not add an initial-state or choice-slot assumption. -/
theorem a_checked_actual_commit_has_its_declared_metadata
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {sample : ActorCommitObservation}
    (decoded : image.decodeActorOrder? choreo = some data)
    (checked : sample.check image choreo = true) :
    sample.before.metadataMatches image data.rows = true := by
  have checked := (Bool.and_eq_true_iff.mp checked).1
  have rest := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2
  cases pathAt : data.normalized.paths[sample.pathIndex]? with
  | none => simp [decoded, pathAt] at rest
  | some path =>
    cases rowAt : data.rows[sample.event]? with
    | none => simp [decoded, pathAt, rowAt] at rest
    | some row =>
      simp only [decoded, pathAt, rowAt, Bool.and_eq_true] at rest
      exact rest.1.1.1.1.1.1.1

/-- A real image slot must appear in the copied choice bytes of a matching
observation. The prior arm is read from those bytes; it is not supplied by a
caller or inferred from only one normalized path. -/
theorem checked_metadata_contains_every_actual_route_slot
    {image : RustDescriptorImage} {rows : List DecodedActorRow}
    {snapshot : ActorProgressObservation} {scope slot : Nat}
    (metadata : snapshot.metadataMatches image rows = true)
    (bounded : slot < image.routeScopeCount)
    (scopeAt : image.decodeRouteScope? slot = some scope) :
    ∃ previous, snapshot.choices.find? (fun row => row.1 == scope) = some (scope, previous) := by
  simp only [ActorProgressObservation.metadataMatches, Bool.and_eq_true, and_assoc] at metadata
  have slots := metadata.2.1
  simp only [ActorProgressObservation.choicesMatch, Bool.and_eq_true, and_assoc] at slots
  have allocated := List.all_eq_true.mp slots.2.2 slot (List.mem_range.mpr bounded)
  rw [scopeAt] at allocated
  obtain ⟨actual, present, matched⟩ := List.any_eq_true.mp allocated
  cases found : snapshot.choices.find? (fun row => row.1 == scope) with
  | none =>
    have absent := List.find?_eq_none.mp found actual present
    rw [matched] at absent
    exact False.elim (absent rfl)
  | some result =>
    have key : result.1 = scope := beq_iff_eq.mp
      (List.find?_some (p := fun row : Nat × Option RouteArm => row.1 == scope) found)
    exact ⟨result.2, congrArg some (Prod.ext key rfl)⟩

/-- Decode the actual owned commit and the actual descriptor slot together.
No artificial owner, missing-acquisition suffix, or mutable authority bit is
introduced by this proof. -/
theorem an_owned_guard_commits_its_real_declared_choice
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {wire : OwnedWireObservation} {session scope slot : Nat} {facts : OwnedCommitFacts}
    {arm : RouteArm} {memberships : List (Nat × Nat)}
    (checked : sample.ownedCheck image choreo wire session = true)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (pathAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      facts.effIndex = some memberships)
    (member : memberships.find? (fun row => row.1 == scope) =
      some (scope, encodeRouteArm arm))
    (bounded : slot < image.routeScopeCount)
    (scopeAt : image.decodeRouteScope? slot = some scope) :
    sample.after.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  obtain ⟨data, path, row, entry, dataAt, _, _, _, _, _, _, _⟩ :=
    decoded_owned_facts_retain_the_source_row_and_view decoded
  have metadata := a_checked_actual_commit_has_its_declared_metadata dataAt
    (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨previous, existing⟩ := checked_metadata_contains_every_actual_route_slot
    metadata bounded scopeAt
  exact an_actual_owned_guard_teaches_its_existing_local_choice
    checked decoded pathAt member existing

end Hibana.PositiveEntryChoice
