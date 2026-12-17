import Hibana.CompatibleGuardChoice

namespace Hibana.PositiveEntryChoice

/-- Read the actual route reentry bit, keeping malformed or absent rows out.
This uses the descriptor decoder already used by the implementation proofs. -/
def imageRouteReentry? (image : RustDescriptorImage) (slot : Nat) : Option ReentryMode := do
  if slot < image.routeScopeCount then pure () else none
  let raw ← readU16LE? image.roleBytes
    (image.roleRouteScopeConflictOffset + slot * productionRoleConflictStride)
  decodeRouteConflictReentry? raw

/-- The bounded immutable parent query corresponding to
EventCursor::route_scope_conflict_arm_for_scope. Exhausting the image-derived
bound is an error here, not evidence that a target is unrelated. -/
def imageParentArm? (image : RustDescriptorImage) (target : Nat) :
    Nat → Nat → Option (Option Nat)
  | 0, _ => none
  | remaining + 1, child => do
    let parent ← image.routeParentMembership? child
    match parent with
    | none => pure none
    | some (scope, arm) =>
      if scope = target then pure (some arm)
      else imageParentArm? image target remaining scope

def routeResetCanAffect? (image : RustDescriptorImage) (restarting target : Nat) :
    Option Bool :=
  if restarting = target then some true
  else (imageParentArm? image restarting (image.routeScopeCount + 1) target).map Option.isSome

/-- Every actual reentrant slot is inspected, including currently unselected
arms. The target and every ancestor must be single-pass. This is immutable
image validation, not a mutable choice or permission column. -/
def imageChoiceResetFree (image : RustDescriptorImage) (target : Nat) : Bool :=
  (List.range image.routeScopeCount).all fun slot =>
    match imageRouteReentry? image slot, image.decodeRouteScope? slot with
    | some .singlePass, some _ => true
    | some .rolled, some restarting => routeResetCanAffect? image restarting target == some false
    | _, _ => false

theorem a_complete_image_check_excludes_every_reentrant_choice_ancestor
    {image : RustDescriptorImage} {target slot restarting : Nat}
    (checked : imageChoiceResetFree image target = true)
    (bounded : slot < image.routeScopeCount)
    (repeated : imageRouteReentry? image slot = some .rolled)
    (scopeAt : image.decodeRouteScope? slot = some restarting) :
    restarting ≠ target ∧
      imageParentArm? image restarting (image.routeScopeCount + 1) target = some none := by
  have row := List.all_eq_true.mp checked slot (List.mem_range.mpr bounded)
  have unaffected : routeResetCanAffect? image restarting target = some false :=
    by simpa only [repeated, scopeAt, beq_iff_eq] using row
  unfold routeResetCanAffect? at unaffected
  split at unaffected
  next same => simp at unaffected
  next different =>
    cases parentAt : imageParentArm? image restarting (image.routeScopeCount + 1) target with
    | none => simp [parentAt] at unaffected
    | some parent =>
      cases parent with
      | none => exact ⟨different, rfl⟩
      | some arm => simp [parentAt] at unaffected

/-- A copied choice-row delta for the production route-only reset: replace
its own old arm, clear descendants in that old arm, retain every other row.
The existing runtime acts on sparse lane references; this erased query states
only their visible choice result and grants no admission. -/
def observedRouteChoiceResetRow? (image : RustDescriptorImage)
    (restarting : Nat) (oldArm newArm : RouteArm) (row : Nat × Option RouteArm) :
    Option (Nat × Option RouteArm) :=
  if row.1 = restarting then
    some (row.1, if row.2 = some oldArm then some newArm else row.2)
  else do
    let parent ← imageParentArm? image restarting (image.routeScopeCount + 1) row.1
    pure (row.1, if parent = some (encodeRouteArm oldArm) then none else row.2)

def observedRouteChoiceReset? (image : RustDescriptorImage) (slot : Nat)
    (oldArm newArm : RouteArm) (before : List (Nat × Option RouteArm)) :
    Option (List (Nat × Option RouteArm)) := do
  let mode ← imageRouteReentry? image slot
  if mode != .rolled then none else do
    let restarting ← image.decodeRouteScope? slot
    before.mapM (observedRouteChoiceResetRow? image restarting oldArm newArm)

private theorem a_route_choice_reset_row_preserves_its_key
    {image : RustDescriptorImage} {restarting : Nat} {oldArm newArm : RouteArm}
    {row result : Nat × Option RouteArm}
    (updated : observedRouteChoiceResetRow? image restarting oldArm newArm row = some result) :
    result.1 = row.1 := by
  unfold observedRouteChoiceResetRow? at updated
  split at updated
  · exact (congrArg Prod.fst (Option.some.inj updated)).symm
  · obtain ⟨parent, _, written⟩ := Option.bind_eq_some_iff.mp updated
    exact (congrArg Prod.fst (Option.some.inj written)).symm

private theorem successful_choice_mapM_preserves_the_first_key
    {f : (Nat × Option RouteArm) → Option (Nat × Option RouteArm)}
    {before after : List (Nat × Option RouteArm)} {scope : Nat} {entry : Nat × Option RouteArm}
    (keepsKey : ∀ input output, f input = some output → output.1 = input.1)
    (mapped : before.mapM f = some after)
    (found : before.find? (fun row => row.1 == scope) = some entry) :
    ∃ result, f entry = some result ∧
      after.find? (fun row => row.1 == scope) = some result := by
  induction before generalizing after with
  | nil => simp at found
  | cons head tail ih =>
    cases headAt : f head with
    | none => simp [headAt] at mapped
    | some output =>
      cases tailAt : tail.mapM f with
      | none => simp [headAt, tailAt] at mapped
      | some rest =>
        have same : output :: rest = after := Option.some.inj (by simpa [headAt, tailAt] using mapped)
        subst after
        have key := keepsKey head output headAt
        cases sameScope : head.1 == scope with
        | true =>
          have entrySame : head = entry := by
            simpa only [List.find?_cons, sameScope, if_true, Option.some.injEq] using found
          subst entry
          exact ⟨output, headAt, by simp only [List.find?_cons, key, sameScope]⟩
        | false =>
          have remains : tail.find? (fun row => row.1 == scope) = some entry := by
            simpa only [List.find?_cons, sameScope, Bool.false_eq_true, if_false] using found
          obtain ⟨result, atEntry, inRest⟩ := ih tailAt remains
          exact ⟨result, atEntry, by simp only [List.find?_cons, key, sameScope, inRest]⟩

theorem an_actual_route_only_reset_preserves_the_checked_outer_choice
    {image : RustDescriptorImage} {scope slot : Nat} {arm oldArm newArm : RouteArm}
    {before after : List (Nat × Option RouteArm)}
    (checked : imageChoiceResetFree image scope = true)
    (updated : observedRouteChoiceReset? image slot oldArm newArm before = some after)
    (known : before.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    after.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  unfold observedRouteChoiceReset? at updated
  obtain ⟨mode, modeAt, remaining⟩ := Option.bind_eq_some_iff.mp updated
  cases mode with
  | singlePass =>
    have excluded : (ReentryMode.singlePass != ReentryMode.rolled) = true := by decide
    simp only [excluded, if_true, reduceCtorEq] at remaining
  | rolled =>
    have accepted : (ReentryMode.rolled != ReentryMode.rolled) = false := by decide
    simp only [accepted, Bool.false_eq_true, if_false] at remaining
    obtain ⟨restarting, scopeAt, mapped⟩ := Option.bind_eq_some_iff.mp remaining
    have bounded : slot < image.routeScopeCount := by
      unfold imageRouteReentry? at modeAt
      split at modeAt
      next allowed => exact allowed
      next rejected => simp at modeAt
    obtain ⟨different, parentAt⟩ :=
      a_complete_image_check_excludes_every_reentrant_choice_ancestor checked bounded modeAt scopeAt
    obtain ⟨result, rowAt, found⟩ := successful_choice_mapM_preserves_the_first_key
      (fun _ _ => a_route_choice_reset_row_preserves_its_key) mapped known
    have same : result = (scope, some arm) := by
      simpa [observedRouteChoiceResetRow?, Ne.symm different, parentAt] using rowAt.symm
    simpa only [same] using found

/-- A proof-only composition of existing measured actor histories and copied
route-reset choice deltas. Route resets have a concrete checked image slot and
exact resulting choice bytes, unlike an unconstrained 'preserve choice'
assumption. The relation does not constrain resources or assume their future
absence. A Rust refinement still has to account for every such physical delta. -/
inductive CheckedChoiceHistory (image : RustDescriptorImage) (choreo : Choreo) (session : Nat) :
    ActorProgressObservation × Nat → ActorProgressObservation × Nat → Prop where
  | refl {state} : CheckedChoiceHistory image choreo session state state
  | measured {first before after : ActorProgressObservation × Nat}
      {cleared : List Nat} {commits : Nat}
      (prior : CheckedChoiceHistory image choreo session first before)
      (actual : ActorMeasuredHistory image choreo session before after cleared commits) :
      CheckedChoiceHistory image choreo session first after
  | body {first before after : ActorProgressObservation × Nat}
      {previousPath nextPath scope event : Nat} {roll : DecodedRollRow}
      (prior : CheckedChoiceHistory image choreo session first before)
      (actual : prepareObservedActorBody? image choreo before.1
        previousPath nextPath scope event = some (roll, after.1)) :
      CheckedChoiceHistory image choreo session first after
  | route {first before after : ActorProgressObservation × Nat}
      {slot : Nat} {oldArm newArm : RouteArm}
      (prior : CheckedChoiceHistory image choreo session first before)
      (actual : observedRouteChoiceReset? image slot oldArm newArm before.1.choices =
        some after.1.choices) :
      CheckedChoiceHistory image choreo session first after

theorem both_complete_reset_checks_preserve_choice_through_the_same_history
    {image : RustDescriptorImage} {choreo : Choreo} {session scope : Nat} {arm : RouteArm}
    {first last : ActorProgressObservation × Nat}
    (sourceChecked : sourceRouteResetFree (canonicalProgramSource choreo) scope = true)
    (imageChecked : imageChoiceResetFree image scope = true)
    (history : CheckedChoiceHistory image choreo session first last)
    (known : first.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    last.1.choices.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  induction history with
  | refl => exact known
  | measured prior actual ih =>
    exact a_source_reset_free_choice_survives_the_same_actual_history sourceChecked actual ih
  | body prior actual ih =>
    have reset := a_prepared_body_has_its_source_choice_reset actual
    obtain ⟨clear, clearAt⟩ := a_successful_source_reset_reads_each_existing_choice reset ih
    cases clear with
    | false => exact a_source_choice_reset_preserves_outside_knowledge reset clearAt ih
    | true => exact False.elim (a_complete_source_reset_check_excludes_every_resetting_body sourceChecked clearAt)
  | route prior actual ih =>
    exact an_actual_route_only_reset_preserves_the_checked_outer_choice imageChecked actual ih

end Hibana.PositiveEntryChoice
