import RetainedAdmissionWord
import PairedRestorationProgress

/-! A partial group can span nested containing rolls. A preserved child
keeps every group bit by uniform membership; an unfinished group row makes
that actual child continue. A finite route check then preserves the existing
Known choices. Without such a child, previous-body completion forbids
clearing a positive partial group. No visit ordinal or reset oracle is used.

This is a partial-prefix theorem only. A finished retained child may lose
ancestor choice knowledge; no stronger finished-group invariant is asserted.
-/

namespace Hibana.PartialRetainedGroup
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

def retainedChoicesCovered {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) : Bool :=
  group.rolls.all fun child =>
    if contains child (group.rows.head group.nonempty) then
      group.choices.all fun choice =>
        sourceChildRetainsRoute (canonicalProgramSource choreo) child choice.1
    else true

private theorem successful_mapM_preserves_first_key
    {f : (Nat × Option RouteArm) → Option (Nat × Option RouteArm)}
    {before after : List (Nat × Option RouteArm)} {scope : Nat} {entry : Nat × Option RouteArm}
    (keepsKey : ∀ input output, f input = some output → output.1 = input.1)
    (mapped : before.mapM f = some after)
    (found : before.find? (fun row => row.1 == scope) = some entry) :
    ∃ result, f entry = some result ∧ after.find? (fun row => row.1 == scope) = some result := by
  induction before generalizing after with
  | nil => simp at found
  | cons head tail ih =>
      cases headAt : f head with
      | none => simp [headAt] at mapped
      | some output =>
          cases tailAt : tail.mapM f with
          | none => simp [headAt, tailAt] at mapped
          | some rest =>
              have same : output :: rest = after :=
                Option.some.inj (by simpa [headAt, tailAt] using mapped)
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

theorem a_real_continuing_child_preserves_its_covered_known_choice
    {source : CanonicalProgramSource} {body scope : Nat} {arm : RouteArm}
    {before after : List (Nat × Option RouteArm)}
    {preserved : List DecodedRollRow} {continuing : List Nat} {child : DecodedRollRow}
    (reset : resetObservedChoices? source body before preserved continuing = some after)
    (member : child ∈ preserved) (continues : child.scope ∈ continuing)
    (covers : sourceChildRetainsRoute source child scope = true)
    (known : before.find? (fun row => row.1 == scope) = some (scope, some arm)) :
    after.find? (fun row => row.1 == scope) = some (scope, some arm) := by
  have preservedChoice : preserved.any (fun candidate =>
      sourceRollResetsRoute? source candidate.scope scope == some true ||
        (continuing.contains candidate.scope && sourceChildRetainsRoute source candidate scope)) = true :=
    List.any_eq_true.mpr ⟨child, member, by simp [continues, covers]⟩
  obtain ⟨result, valueAt, found⟩ := successful_mapM_preserves_first_key
    (fun _ _ => a_retained_choice_reset_keeps_its_scope) reset known
  obtain ⟨clear, clearAt, written⟩ := Option.bind_eq_some_iff.mp valueAt
  have same : result = (scope, some arm) := by
    simpa only [preservedChoice, if_true, Option.pure_def, Option.some.injEq] using written.symm
  simpa only [same] using found

private theorem a_known_group_selects_the_actual_path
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

theorem an_unfinished_retained_group_makes_its_preserved_child_continue
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before : ActorProgressObservation} {previous : NormalizedPath}
    {preserved : List DecodedRollRow} {child : DecodedRollRow} {position : Nat}
    (selected : previous ∈ group.data.normalized.paths)
    (agrees : observedChoicesAgree (canonicalProgramSource choreo) previous before = true)
    (included : ∀ candidate ∈ preserved, candidate ∈ group.rolls)
    (member : child ∈ preserved)
    (containsHead : contains child (group.rows.head group.nonempty) = true)
    (initialSegment : sourceFramePrefix group.rows before position)
    (unfinished : position < group.rows.length) (known : group.Known before) :
    child.scope ∈ continuingChildren group.data previous before preserved := by
  let event := group.rows[position]
  have eventAt : group.rows[position]? = some event :=
    List.getElem?_eq_some_iff.mpr ⟨unfinished, rfl⟩
  have eventMember := List.mem_of_getElem? eventAt
  have active := group.active previous selected (a_known_group_selects_the_actual_path known agrees)
  obtain ⟨row, rowMember, rowSame⟩ := List.any_eq_true.mp (active event eventMember)
  have same : row.eventId = event := beq_iff_eq.mp rowSame
  have pending : before.doneState.done event = false := by
    cases value : before.doneState.done event with
    | false => rfl
    | true => have impossible := (initialSegment.2 position event eventAt).1 value; omega
  have headInside : group.rows.head group.nonempty ∈ eventRange child.eventStart child.eventLength := by
    simpa only [contains, Bool.and_eq_true, decide_eq_true_eq, event_range_membership] using containsHead
  have eventInside := (group.uniformReset child (included child member) event eventMember).2 headInside
  have containsEvent : contains child event = true := by
    simpa only [contains, Bool.and_eq_true, decide_eq_true_eq, event_range_membership] using eventInside
  have continues : (group.data.activeRows previous).any (fun candidate =>
      contains child candidate.eventId && !before.doneState.done candidate.eventId) = true :=
    List.any_eq_true.mpr ⟨row, rowMember, by simp only [same, containsEvent, pending, Bool.not_false, Bool.and_self]⟩
  exact List.mem_filterMap.mpr ⟨child, member, by simp only [continues, if_true]⟩

/-- No single-containing-scope premise is used. Every nested kept child and
its actual continuing status come from prepareObservedActorBody? itself. -/
theorem an_actual_retained_reset_cannot_erase_a_known_unfinished_group
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before base : ActorProgressObservation} {previousPath nextPath scope event position : Nat}
    {credits : List Nat} {roll : DecodedRollRow}
    (covers : retainedChoicesCovered group = true)
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath scope event credits = some (roll, base))
    (initialSegment : sourceFramePrefix group.rows before position)
    (unfinished : position < group.rows.length)
    (known : group.Known before) :
    sourceFramePrefix group.rows base position ∧ group.Known base := by
  obtain ⟨previous, choices, previousAt, rollMember, scopeAt,
    baseAt, choicesAt, agrees, complete⟩ :=
    a_prepared_retained_reset_has_its_exact_source_checks (group := group) prepared
  let preserved := sourceIndependentRetainedChildren group.data previous group.rolls credits roll event
  have included : ∀ child ∈ preserved, child ∈ group.rolls :=
    fun _ member => a_preserved_child_comes_from_the_exact_decoded_rolls member
  by_cases retained : preserved.any (fun child => contains child (group.rows.head group.nonempty)) = true
  · obtain ⟨child, childMember, containsHead⟩ := List.any_eq_true.mp retained
    have continues := an_unfinished_retained_group_makes_its_preserved_child_continue
      (List.mem_of_getElem? previousAt) agrees included childMember containsHead initialSegment unfinished known
    refine ⟨⟨initialSegment.1, ?_⟩, ?_⟩
    · intro index target targetAt
      have same := uniform_groups_are_retained_as_whole_groups group included (List.mem_of_getElem? targetAt)
      rw [baseAt, actual_retained_reset_completion_is_exact, same, retained]
      simpa only [if_true] using initialSegment.2 index target targetAt
    · intro choice choiceMember
      have childCoverage := List.all_eq_true.mp covers child (included child childMember)
      have allChoices : group.choices.all (fun choice =>
          sourceChildRetainsRoute (canonicalProgramSource choreo) child choice.1) = true := by
        simpa only [containsHead, if_true] using childCoverage
      have keep := a_real_continuing_child_preserves_its_covered_known_choice choicesAt
        childMember continues (List.all_eq_true.mp allChoices choice choiceMember) (known choice choiceMember)
      simpa only [baseAt, resetObservedActor] using keep
  · have noChild : preserved.any (fun child => contains child (group.rows.head group.nonempty)) = false :=
      Bool.eq_false_iff.mpr retained
    by_cases inside : group.rows.head group.nonempty ∈ eventRange roll.eventStart roll.eventLength
    · apply False.elim
      let target := group.rows[position]
      have targetAt : group.rows[position]? = some target :=
        List.getElem?_eq_some_iff.mpr ⟨unfinished, rfl⟩
      have member := List.mem_of_getElem? targetAt
      have active := group.active previous (List.mem_of_getElem? previousAt)
        (a_known_group_selects_the_actual_path known agrees)
      obtain ⟨row, rowAt, eventAt⟩ := List.any_eq_true.mp (active target member)
      have done := List.all_eq_true.mp (Bool.and_eq_true_iff.mp complete).1 row rowAt
      have insideTarget := (group.uniformReset roll rollMember target member).2 inside
      have range := (event_range_membership _ _ _).mp insideTarget
      have same : row.eventId = target := beq_iff_eq.mp eventAt
      have noTarget := (uniform_groups_are_retained_as_whole_groups group included member).trans noChild
      change preserved.any (fun child => child.eventStart ≤ target &&
        target < child.eventStart + child.eventLength) = false at noTarget
      dsimp only [preserved] at noTarget
      have targetDone : before.doneState.done target = true := by
        simpa only [same, range.1, range.2, decide_true, Bool.true_and,
          if_true, noTarget, Bool.false_or] using done
      have impossible := (initialSegment.2 position target targetAt).1 targetDone
      omega
    · refine ⟨⟨initialSegment.1, ?_⟩, ?_⟩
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
      · intro choice choiceMember
        have outside := group.outsideChoices roll rollMember inside choice choiceMember
        rw [scopeAt] at outside
        have kept := an_actual_retained_reset_preserves_outside_choice_knowledge
          choicesAt outside (known choice choiceMember)
        simpa only [baseAt, resetObservedActor] using kept

end Hibana.PartialRetainedGroup
