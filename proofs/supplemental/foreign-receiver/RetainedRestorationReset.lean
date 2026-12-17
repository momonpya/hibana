import SourceRestorationGroups

/-! The existing source-word modules use the default empty credit list.
This module checks the actual retained-child reset directly. A current partial
group is either left untouched, including its branch knowledge, or prevents a
reset that would clear it. The proof never assumes that a static row number
identifies the same dynamic occurrence.
-/

namespace Hibana.RetainedRestorationReset
open EndpointDelegation

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

def contains (roll : DecodedRollRow) (event : Nat) : Bool :=
  roll.eventStart ≤ event && event < roll.eventStart + roll.eventLength

def continuingChildren (data : DecodedActorOrder) (previous : NormalizedPath)
    (before : ActorProgressObservation) (preserved : List DecodedRollRow) : List Nat :=
  preserved.filterMap fun child =>
    if (data.activeRows previous).any (fun row =>
        contains child row.eventId && !before.doneState.done row.eventId)
    then some child.scope else none

theorem a_preserved_child_comes_from_the_exact_decoded_rolls
    {data : DecodedActorOrder} {path : NormalizedPath} {rolls : List DecodedRollRow}
    {credits : List Nat} {parent child : DecodedRollRow} {entry : Nat}
    (member : child ∈ sourceIndependentRetainedChildren data path rolls credits parent entry) :
    child ∈ rolls := by
  unfold sourceIndependentRetainedChildren at member
  split at member
  · simp at member
  · exact (List.mem_filter.mp member).1

/-- This is extraction from the real nonempty-credit preparation function,
not a new admission condition or a premise about the desired output bits. -/
theorem a_prepared_retained_reset_has_its_exact_source_checks
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before base : ActorProgressObservation} {previousPath nextPath scope event : Nat}
    {credits : List Nat} {roll : DecodedRollRow}
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath scope event credits = some (roll, base)) :
    ∃ previous choices,
      group.data.normalized.paths[previousPath]? = some previous ∧
      roll ∈ group.rolls ∧ roll.scope = scope ∧
      let preserved := sourceIndependentRetainedChildren group.data previous group.rolls credits roll event
      let continuing := continuingChildren group.data previous before preserved
      base = resetObservedActor before roll choices preserved ∧
      resetObservedChoices? (canonicalProgramSource choreo) scope before.choices preserved continuing =
        some choices ∧
      observedChoicesAgree (canonicalProgramSource choreo) previous before = true ∧
      sourceActorBodyComplete (canonicalProgramSource choreo) group.data previous before roll preserved = true := by
  unfold prepareObservedActorBody? at prepared
  obtain ⟨query, queryAt, prepared⟩ := Option.bind_eq_some_iff.mp prepared
  unfold observedActorBodyQueries? at queryAt
  obtain ⟨data, dataAt, queryAt⟩ := Option.bind_eq_some_iff.mp queryAt
  obtain ⟨rows, rowsAt, queryAt⟩ := Option.bind_eq_some_iff.mp queryAt
  have sameData := Option.some.inj (dataAt.symm.trans group.decoded)
  subst data
  have sameRows := Option.some.inj (rowsAt.symm.trans group.decodedRolls)
  subst rows
  dsimp only at queryAt
  split at queryAt
  next qualified =>
    cases Option.some.inj queryAt
    dsimp only at prepared
    obtain ⟨previous, previousAt, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨next, nextAt, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨chosen, chosenAt, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨choices, choicesAt, allowed⟩ := Option.bind_eq_some_iff.mp prepared
    split at allowed
    next checked =>
      cases Option.some.inj allowed
      have filtered : roll ∈ group.rolls.filter (fun row => row.scope == scope) := by
        rw [resolveUnique?_eq_some_iff.mp chosenAt]
        exact List.mem_singleton_self _
      have member := List.mem_filter.mp filtered
      simp only [Bool.and_eq_true, and_assoc] at checked
      obtain ⟨_, _, previousAgrees, _, complete, _⟩ := checked
      exact ⟨previous, choices, previousAt, member.1, beq_iff_eq.mp member.2,
        rfl, choicesAt, previousAgrees, complete⟩
    next rejected => simp at allowed
  next rejected => simp at queryAt

theorem actual_retained_reset_completion_is_exact
    (before : ActorProgressObservation) (roll : DecodedRollRow)
    (choices : List (Nat × Option RouteArm)) (preserved : List DecodedRollRow)
    (event : Nat) :
    (resetObservedActor before roll choices preserved).doneState.done event =
      if preserved.any (fun child => contains child event) then before.doneState.done event
      else if contains roll event then false else before.doneState.done event := by
  simp only [resetObservedActor, ActorProgressObservation.doneState,
    ActorProgressObservation.progress, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add, contains]
  cases before.steps[event]? <;> simp

theorem uniform_groups_are_retained_as_whole_groups
    {image : RustDescriptorImage} {choreo : Choreo} (group : SourceOrderGroup image choreo)
    {preserved : List DecodedRollRow} {event : Nat}
    (included : ∀ child ∈ preserved, child ∈ group.rolls) (member : event ∈ group.rows) :
    preserved.any (fun child => contains child event) =
      preserved.any (fun child => contains child (group.rows.head group.nonempty)) := by
  revert included
  induction preserved with
  | nil => intro _; rfl
  | cons child rest ih =>
      intro included
      have membership := group.uniformReset child
        (included child List.mem_cons_self) event member
      have equivalent : (contains child event = true ↔
          contains child (group.rows.head group.nonempty) = true) := by
        simpa only [contains, Bool.and_eq_true, decide_eq_true_eq,
          event_range_membership] using membership
      have same : contains child event =
          contains child (group.rows.head group.nonempty) := by
        cases left : contains child event <;>
          cases right : contains child (group.rows.head group.nonempty) <;> simp_all
      simp only [List.any_cons, same,
        ih (fun row inside => included row (List.mem_cons_of_mem child inside))]

/-- A finite source condition used by the present narrow certificate. It
allows arbitrarily many visits of the one containing body and arbitrary
independent children of that body. It does not treat a source ordinal as an
execution occurrence. The six actual A groups in source120 satisfy it: their
only containing roll is the common-input roll22. -/
def oneContainingScope {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) : Prop :=
  ∀ left ∈ group.rolls, ∀ right ∈ group.rolls,
    group.rows.head group.nonempty ∈ eventRange left.eventStart left.eventLength →
    group.rows.head group.nonempty ∈ eventRange right.eventStart right.eventLength →
    left.scope = right.scope

def oneContainingScopeCheck {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) : Bool :=
  group.rolls.all fun left => group.rolls.all fun right =>
    if contains left (group.rows.head group.nonempty) &&
        contains right (group.rows.head group.nonempty) then left.scope == right.scope
    else true

theorem the_finite_single_scope_check_supplies_the_reset_condition
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    (checked : oneContainingScopeCheck group = true) : oneContainingScope group := by
  intro left leftMember right rightMember leftInside rightInside
  have leftContains : contains left (group.rows.head group.nonempty) = true := by
    simpa only [contains, Bool.and_eq_true, decide_eq_true_eq, event_range_membership]
      using leftInside
  have rightContains : contains right (group.rows.head group.nonempty) = true := by
    simpa only [contains, Bool.and_eq_true, decide_eq_true_eq, event_range_membership]
      using rightInside
  have one := List.all_eq_true.mp (List.all_eq_true.mp checked left leftMember) right rightMember
  simpa only [leftContains, rightContains, Bool.and_self, if_true, beq_iff_eq] using one

theorem a_preserved_child_has_a_different_source_scope
    {data : DecodedActorOrder} {path : NormalizedPath} {rolls : List DecodedRollRow}
    {credits : List Nat} {parent child : DecodedRollRow} {entry : Nat}
    (member : child ∈ sourceIndependentRetainedChildren data path rolls credits parent entry) :
    child.scope ≠ parent.scope := by
  unfold sourceIndependentRetainedChildren at member
  split at member
  · simp at member
  · have checked := (List.mem_filter.mp member).2
    simp only [Bool.and_eq_true, and_assoc] at checked
    simpa only [bne_iff_ne] using checked.2.1

theorem a_single_scope_group_is_never_hidden_in_a_retained_child
    {image : RustDescriptorImage} {choreo : Choreo} (group : SourceOrderGroup image choreo)
    {path : NormalizedPath} {credits : List Nat} {parent : DecodedRollRow}
    {entry event : Nat}
    (single : oneContainingScope group) (parentMember : parent ∈ group.rolls)
    (inside : group.rows.head group.nonempty ∈ eventRange parent.eventStart parent.eventLength)
    (eventMember : event ∈ group.rows) :
    (sourceIndependentRetainedChildren group.data path group.rolls credits parent entry).any
      (fun child => contains child event) = false := by
  apply Bool.eq_false_iff.mpr
  intro retained
  obtain ⟨child, childMember, containsEvent⟩ := List.any_eq_true.mp retained
  have decoded := a_preserved_child_comes_from_the_exact_decoded_rolls childMember
  have childContains : event ∈ eventRange child.eventStart child.eventLength := by
    simpa only [contains, Bool.and_eq_true, decide_eq_true_eq, event_range_membership]
      using containsEvent
  have headContains := (group.uniformReset child decoded event eventMember).1 childContains
  exact a_preserved_child_has_a_different_source_scope childMember
    (single child decoded parent parentMember headContains inside)

-- This exact private helper is copied from canonical15 ActorChoicePublication.
private theorem successful_mapM_preserves_first_key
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

private theorem a_retained_choice_reset_keeps_its_scope
    {source : CanonicalProgramSource} {body : Nat}
    {preserved : List DecodedRollRow} {continuing : List Nat}
    {input output : Nat × Option RouteArm}
    (reset : (do let clear ← sourceRollResetsRoute? source body input.1
                 pure (input.1, if preserved.any (fun child =>
                   sourceRollResetsRoute? source child.scope input.1 == some true ||
                     (continuing.contains child.scope && sourceChildRetainsRoute source child input.1))
                   then input.2 else if clear then none else input.2)) = some output) :
    output.1 = input.1 := by
  obtain ⟨clear, _, valueAt⟩ := Option.bind_eq_some_iff.mp reset
  exact (congrArg Prod.fst (Option.some.inj valueAt)).symm

theorem an_actual_retained_reset_preserves_outside_choice_knowledge
    {source : CanonicalProgramSource} {body scope : Nat} {arm : RouteArm}
    {before after : List (Nat × Option RouteArm)}
    {preserved : List DecodedRollRow} {continuing : List Nat}
    (reset : resetObservedChoices? source body before preserved continuing = some after)
    (outside : sourceRollResetsRoute? source body scope = some false)
    (known : before.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    after.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  obtain ⟨result, valueAt, found⟩ := successful_mapM_preserves_first_key
    (fun _ _ => a_retained_choice_reset_keeps_its_scope) reset known
  have same : result = (scope, some arm) := by
    simpa [outside] using valueAt.symm
  simpa only [same] using found

private theorem a_known_group_selects_its_actual_previous_path
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {snapshot : ActorProgressObservation} {path : NormalizedPath}
    (known : group.Known snapshot)
    (agrees : observedChoicesAgree (canonicalProgramSource choreo) path snapshot = true) :
    group.choices.all (fun entry =>
      sourcePathArm? (canonicalProgramSource choreo).markers path entry.1 == some entry.2) = true := by
  apply List.all_eq_true.mpr
  intro entry member
  exact List.all_eq_true.mp agrees (entry.1, some entry.2)
    (List.mem_of_find?_eq_some (known entry member))

/-- Actual preparation with an arbitrary retained-credit list either keeps
the group's existing initialSegment and knowledge, or clears a genuinely empty or
complete group. In particular an unfinished A handoff cannot disappear when
an independent P child remains live. The premise is the real preparation
result; there is no assumed safe reset or epoch correspondence. -/
theorem an_actual_retained_reset_preserves_a_source_group_boundary
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before base : ActorProgressObservation} {previousPath nextPath scope event position : Nat}
    {credits : List Nat} {roll : DecodedRollRow}
    (single : oneContainingScope group)
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath scope event credits = some (roll, base))
    (initialSegment : sourceFramePrefix group.rows before position)
    (known : 0 < position → group.Known before) :
    (sourceFramePrefix group.rows base position ∧ (0 < position → group.Known base)) ∨
    ((position = 0 ∨ position = group.rows.length) ∧ sourceFramePrefix group.rows base 0) := by
  obtain ⟨previous, choices, previousAt, rollMember, scopeAt,
    baseAt, choicesAt, agrees, complete⟩ :=
    a_prepared_retained_reset_has_its_exact_source_checks (group := group) prepared
  let preserved := sourceIndependentRetainedChildren group.data previous group.rolls credits roll event
  by_cases inside : group.rows.head group.nonempty ∈ eventRange roll.eventStart roll.eventLength
  · have unpreserved : ∀ target ∈ group.rows,
        preserved.any (fun child => contains child target) = false := by
      intro target member
      exact a_single_scope_group_is_never_hidden_in_a_retained_child group single rollMember inside member
    right
    have ends : position = 0 ∨ position = group.rows.length := by
      by_cases empty : position = 0
      · exact .inl empty
      right
      have active := group.active previous (List.mem_of_getElem? previousAt)
        (a_known_group_selects_its_actual_previous_path (known (by omega)) agrees)
      have allDone : ∀ target ∈ group.rows, before.doneState.done target = true := by
        intro target member
        obtain ⟨row, rowAt, eventAt⟩ := List.any_eq_true.mp (active target member)
        have done := List.all_eq_true.mp (Bool.and_eq_true_iff.mp complete).1 row rowAt
        have insideTarget := (group.uniformReset roll rollMember target member).2 inside
        have range := (event_range_membership _ _ _).mp insideTarget
        have same : row.eventId = target := beq_iff_eq.mp eventAt
        have noChild := unpreserved target member
        change preserved.any (fun child => child.eventStart ≤ target &&
          target < child.eventStart + child.eventLength) = false at noChild
        dsimp only [preserved] at noChild
        simpa only [same, range.1, range.2, decide_true, Bool.true_and,
          if_true, noChild, Bool.false_or] using done
      by_cases equal : position = group.rows.length
      · exact equal
      have bound : position < group.rows.length := by have := initialSegment.1; omega
      have atRow : group.rows[position]? = some group.rows[position] :=
        List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
      have done := allDone _ (List.mem_of_getElem? atRow)
      have impossible := (initialSegment.2 _ _ atRow).1 done
      omega
    refine ⟨ends, ⟨by omega, ?_⟩⟩
    intro index target targetAt
    have member := List.mem_of_getElem? targetAt
    have range := (group.uniformReset roll rollMember target member).2 inside
    have contained : contains roll target = true := by
      simpa only [contains, Bool.and_eq_true, decide_eq_true_eq, event_range_membership] using range
    rw [baseAt, actual_retained_reset_completion_is_exact, unpreserved target member, contained]
    simp
  · left
    refine ⟨⟨initialSegment.1, ?_⟩, ?_⟩
    · intro index target targetAt
      have outside : target ∉ eventRange roll.eventStart roll.eventLength :=
        fun within => inside ((group.uniformReset roll rollMember target
          (List.mem_of_getElem? targetAt)).1 within)
      have notContained : contains roll target = false := by
        apply Bool.eq_false_iff.mpr
        intro contained
        exact outside (by simpa only [contains, Bool.and_eq_true,
          decide_eq_true_eq, event_range_membership] using contained)
      rw [baseAt, actual_retained_reset_completion_is_exact, notContained]
      cases preserved.any (fun child => contains child target) <;>
        simpa using initialSegment.2 index target targetAt
    · intro positive entry entryMember
      have outside := group.outsideChoices roll rollMember inside entry entryMember
      rw [scopeAt] at outside
      have retained := an_actual_retained_reset_preserves_outside_choice_knowledge
        choicesAt outside (known positive entry entryMember)
      simpa only [baseAt, resetObservedActor] using retained

end Hibana.RetainedRestorationReset
