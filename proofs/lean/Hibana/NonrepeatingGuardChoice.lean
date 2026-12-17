import Hibana.CompatibleGuardChoice

namespace Hibana.PositiveEntryChoice
open EndpointDelegation

/-- The decoder supplies the actual body scope domain used by measured reentry. -/
theorem a_decoded_body_scope_is_in_the_production_domain
    {image : RustDescriptorImage} {slot : Nat} {roll : DecodedRollRow}
    (decoded : image.decodeRollRow? slot = some roll) : roll.scope < 8192 := by
  unfold RustDescriptorImage.decodeRollRow? at decoded
  split at decoded
  next validSlot =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at decoded
    obtain ⟨scope, scopeAt, remaining⟩ := Option.bind_eq_some_iff.mp decoded
    split at remaining
    next validScope =>
      obtain ⟨raw, rawAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      obtain ⟨range, rangeAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      rcases range with ⟨start, length⟩
      obtain ⟨retirement, retirementAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      split at remaining
      next validRetirement =>
        split at remaining
        next nonempty =>
          cases Option.some.inj remaining
          exact validScope
        next empty => simp at remaining
      next invalidRetirement => simp at remaining
    next invalidScope => simp at remaining
  next invalidSlot => simp at decoded

theorem a_prepared_actual_body_has_a_bounded_source_scope
    {image : RustDescriptorImage} {choreo : Choreo} {before base : ActorProgressObservation}
    {previousPath nextPath scope event : Nat} {roll : DecodedRollRow}
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath scope event = some (roll, base)) : scope < 8192 := by
  obtain ⟨data, previous, next, rows, choices, _, _, _, rowsAt, member, scopeAt, _⟩ :=
    prepared_actor_body_source_facts prepared
  obtain ⟨slot, _, decoded⟩ := successful_option_mapM_has_input rowsAt roll member
  rw [← scopeAt]
  exact a_decoded_body_scope_is_in_the_production_domain decoded

/-- A real guard outside every source roll is inside no body capable of
resetting its enclosing route. No fixed normalization path is assumed. -/
theorem a_nonrepeating_guard_excludes_reset_of_its_enclosing_route
    {source : CanonicalProgramSource} {guard scope body first stop : Nat}
    (nonrepeating : sourceEventNonrepeating source guard = true)
    (bounds : routeBounds? source.markers scope = some (first, stop))
    (inside : first ≤ guard ∧ guard < stop)
    (bounded : body < 8192) :
    sourceRollResetsRoute? source body scope ≠ some true := by
  intro resets
  unfold sourceRollResetsRoute? at resets
  obtain ⟨index, indexAt, remaining⟩ := Option.bind_eq_some_iff.mp resets
  obtain ⟨marker, markerAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  have selected := List.find?_some indexAt
  simp only [markerAt] at selected
  have selectedParts := Bool.and_eq_true_iff.mp selected
  have markerScope : marker.scope = 8192 + body := beq_iff_eq.mp selectedParts.1
  have markerTag : marker.tag % 4 = 0 := beq_iff_eq.mp selectedParts.2
  have markerKind : marker.scope / 8192 = 1 := by omega
  have contains : marker.offset ≤ first ∧
      stop ≤ scopeSegmentEnd source.markers index source.atoms.length marker := by
    simpa only [bounds, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] using remaining
  have lower : marker.offset ≤ guard := Nat.le_trans contains.1 inside.1
  have upper : guard < scopeSegmentEnd source.markers index source.atoms.length marker :=
    Nat.lt_of_lt_of_le inside.2 contains.2
  have hit : (List.range source.markers.length).any (fun i =>
      match source.markers[i]? with
      | none => false
      | some m => m.scope / 8192 == 1 && m.tag % 4 == 0 &&
          m.offset ≤ guard && guard < scopeSegmentEnd source.markers i source.atoms.length m) = true := by
    apply List.any_eq_true.mpr
    exact ⟨index, List.mem_of_find?_eq_some indexAt,
      by
        simp only [markerAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨⟨markerKind, markerTag⟩, lower⟩, upper⟩⟩
  have avoided := (Bool.and_eq_true_iff.mp nonrepeating).2
  change (!(List.range source.markers.length).any (fun i =>
    match source.markers[i]? with
    | none => false
    | some m => m.scope / 8192 == 1 && m.tag % 4 == 0 &&
        m.offset ≤ guard && guard < scopeSegmentEnd source.markers i source.atoms.length m)) = true at avoided
  rw [hit] at avoided
  cases avoided

/-- The actual prepared base, before the next operation commits, preserves
this choice too. This covers the atomic reset preparation boundary directly. -/
theorem a_nonrepeating_guard_choice_survives_the_actual_prepared_base
    {image : RustDescriptorImage} {choreo : Choreo}
    {scope guard first stop previousPath nextPath body event : Nat}
    {arm : RouteArm} {before after : ActorProgressObservation} {roll : DecodedRollRow}
    (nonrepeating : sourceEventNonrepeating (canonicalProgramSource choreo) guard = true)
    (bounds : routeBounds? (canonicalProgramSource choreo).markers scope = some (first, stop))
    (inside : first ≤ guard ∧ guard < stop)
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath body event = some (roll, after))
    (known : before.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    after.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  have bounded := a_prepared_actual_body_has_a_bounded_source_scope prepared
  have reset := a_prepared_body_has_its_source_choice_reset prepared
  obtain ⟨clear, clearAt⟩ := a_successful_source_reset_reads_each_existing_choice reset known
  cases clear with
  | false => exact a_source_choice_reset_preserves_outside_knowledge reset clearAt known
  | true =>
    exact False.elim (a_nonrepeating_guard_excludes_reset_of_its_enclosing_route
      nonrepeating bounds inside bounded clearAt)

theorem the_actual_nonrepeating_guard_protects_choice_through_every_body_history
    {image : RustDescriptorImage} {choreo : Choreo} {session scope guard first stop : Nat}
    {arm : RouteArm} {initial final : ActorProgressObservation × Nat}
    {cleared : List Nat} {commits : Nat}
    (nonrepeating : sourceEventNonrepeating (canonicalProgramSource choreo) guard = true)
    (bounds : routeBounds? (canonicalProgramSource choreo).markers scope = some (first, stop))
    (inside : first ≤ guard ∧ guard < stop)
    (history : ActorMeasuredHistory image choreo session initial final cleared commits)
    (known : initial.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    ActorChoiceUnresetHistory image choreo session scope initial final := by
  induction history with
  | refl => exact .refl
  | @tail middle final earlier more count added earlierHistory step ih =>
    have middleKnows := an_unreset_source_choice_survives_its_measured_suffix ih known
    cases step with
    | quiet checked => exact .quiet ih checked
    | commit checked written => exact .commit ih checked written
    | @reentry sample wire before after roll operation checked prepared =>
      obtain ⟨base, baseAt, beforeAt, _, afterAt⟩ :=
        prepared_body_reentry_is_derived_before_commit prepared
      have bounded := a_prepared_actual_body_has_a_bounded_source_scope baseAt
      have reset := a_prepared_body_has_its_source_choice_reset baseAt
      obtain ⟨clear, clearAt⟩ := a_successful_source_reset_reads_each_existing_choice reset middleKnows
      have outside : sourceRollResetsRoute? (canonicalProgramSource choreo) sample.scope scope = some false := by
        cases clear with
        | false => exact clearAt
        | true =>
          exact False.elim (a_nonrepeating_guard_excludes_reset_of_its_enclosing_route
            nonrepeating bounds inside bounded clearAt)
      exact .fresh ih checked prepared outside

end Hibana.PositiveEntryChoice
