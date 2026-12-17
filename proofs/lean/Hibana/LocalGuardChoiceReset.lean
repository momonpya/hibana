import Hibana.CompatibleGuardHistory

namespace Hibana.PositiveEntryChoice
open EndpointDelegation

/-- Read every actual local roll range and compare it with the actual local
route hull using the existing descriptor query. An empty route is not an
exclusion certificate. This does not infer local containment from the source
guard's nonrepetition or remove inactive rolls from the population. -/
def localBodyChoiceResetFree (image : RustDescriptorImage) (slot : Nat) : Bool :=
  match image.decodeRollRows?, image.decodeRouteArmEvents? slot 0,
      image.decodeRouteArmEvents? slot 1 with
  | some rows, some left, some right =>
      !(left ++ right).isEmpty &&
        rows.all fun roll => image.rollResetsRoute? roll slot == some false
  | _, _, _ => false

theorem a_complete_local_range_check_excludes_every_actual_body_reset
    {image : RustDescriptorImage} {slot : Nat}
    {rows : List DecodedRollRow} {roll : DecodedRollRow}
    (checked : localBodyChoiceResetFree image slot = true)
    (rowsAt : image.decodeRollRows? = some rows)
    (member : roll ∈ rows) : image.rollResetsRoute? roll slot = some false := by
  unfold localBodyChoiceResetFree at checked
  cases leftAt : image.decodeRouteArmEvents? slot 0 with
  | none => simp only [rowsAt, leftAt, Bool.false_eq_true] at checked
  | some left =>
    cases rightAt : image.decodeRouteArmEvents? slot 1 with
    | none => simp only [rowsAt, leftAt, rightAt, Bool.false_eq_true] at checked
    | some right =>
      simp only [rowsAt, leftAt, rightAt, Bool.and_eq_true] at checked
      exact beq_iff_eq.mp (List.all_eq_true.mp checked.2 roll member)

theorem a_local_range_certificate_requires_a_real_nonempty_route
    {image : RustDescriptorImage} {slot : Nat}
    (checked : localBodyChoiceResetFree image slot = true) :
    ∃ left right, image.decodeRouteArmEvents? slot 0 = some left ∧
      image.decodeRouteArmEvents? slot 1 = some right ∧ (left ++ right).isEmpty = false := by
  unfold localBodyChoiceResetFree at checked
  cases rowsAt : image.decodeRollRows? with
  | none => simp only [rowsAt, Bool.false_eq_true] at checked
  | some rows =>
    cases leftAt : image.decodeRouteArmEvents? slot 0 with
    | none => simp only [rowsAt, leftAt, Bool.false_eq_true] at checked
    | some left =>
      cases rightAt : image.decodeRouteArmEvents? slot 1 with
      | none => simp only [rowsAt, leftAt, rightAt, Bool.false_eq_true] at checked
      | some right =>
        simp only [rowsAt, leftAt, rightAt, Bool.and_eq_true] at checked
        refine ⟨left, right, rfl, rfl, ?_⟩
        cases empty : (left ++ right).isEmpty with
        | false => rfl
        | true =>
          simp only [empty, Bool.not_true, Bool.false_eq_true] at checked
          exact False.elim checked.1

/-- The existing actor-roll check binds the actual local reset answer to the
same source scope. The bridge uses the checked image equality, rather than
assuming global and local intervals coincide. -/
theorem the_existing_roll_checker_binds_each_actual_local_reset_to_its_source
    {image : RustDescriptorImage} {choreo : Choreo} {slot scope : Nat}
    {rows : List DecodedRollRow} {roll : DecodedRollRow}
    (checked : image.actorRollCheck choreo = true)
    (rowsAt : image.decodeRollRows? = some rows)
    (member : roll ∈ rows)
    (bounded : slot < image.routeScopeCount)
    (scopeAt : image.decodeRouteScope? slot = some scope)
    (actual : image.rollResetsRoute? roll slot = some false) :
    sourceRollResetsRoute? (canonicalProgramSource choreo) roll.scope scope = some false := by
  unfold RustDescriptorImage.actorRollCheck at checked
  have resetCheck := (Bool.and_eq_true_iff.mp checked).2
  cases expectedAt : choreo.canonicalActorRollRows? image.role with
  | none => simp only [expectedAt, rowsAt, Bool.false_eq_true] at resetCheck
  | some expected =>
    simp only [expectedAt, rowsAt, Bool.and_eq_true] at resetCheck
    have each := List.all_eq_true.mp resetCheck.2 roll member
    have query := List.all_eq_true.mp each slot (List.mem_range.mpr bounded)
    simpa only [scopeAt, actual, beq_iff_eq] using query

theorem a_local_range_certificate_protects_the_actual_prepared_source_choice
    {image : RustDescriptorImage} {choreo : Choreo} {before after : ActorProgressObservation}
    {previousPath nextPath body event slot scope : Nat} {roll : DecodedRollRow}
    (checked : localBodyChoiceResetFree image slot = true)
    (bounded : slot < image.routeScopeCount)
    (scopeAt : image.decodeRouteScope? slot = some scope)
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath body event = some (roll, after)) :
    sourceRollResetsRoute? (canonicalProgramSource choreo) body scope = some false := by
  obtain ⟨data, previous, next, rows, choices, _, _, _, rowsAt, member,
      bodyAt, _, _, _, rollChecked, _⟩ := prepared_actor_body_source_facts prepared
  have actual := a_complete_local_range_check_excludes_every_actual_body_reset
    checked rowsAt member
  have sameSource := the_existing_roll_checker_binds_each_actual_local_reset_to_its_source
    rollChecked rowsAt member bounded scopeAt actual
  simpa only [bodyAt] using sameSource

theorem a_local_range_certificate_keeps_choice_at_the_actual_prepared_base
    {image : RustDescriptorImage} {choreo : Choreo} {before after : ActorProgressObservation}
    {previousPath nextPath body event slot scope : Nat} {roll : DecodedRollRow} {arm : RouteArm}
    (checked : localBodyChoiceResetFree image slot = true)
    (bounded : slot < image.routeScopeCount)
    (scopeAt : image.decodeRouteScope? slot = some scope)
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath body event = some (roll, after))
    (known : before.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    after.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  have sourceReset := a_prepared_body_has_its_source_choice_reset prepared
  have outside := a_local_range_certificate_protects_the_actual_prepared_source_choice
    checked bounded scopeAt prepared
  exact a_source_choice_reset_preserves_outside_knowledge sourceReset outside known

end Hibana.PositiveEntryChoice
