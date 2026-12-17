import PartialRetainedGroup
import RetainedHandoffCounts


/-! The completed group boundary for arbitrary nested retained children.
Only a positive unfinished prefix carries Known as an invariant. A finished
child may lose ancestor choices exactly as in the actual implementation.
Uniform source membership makes each actual reset keep every group bit or
clear every group bit. The latter is impossible for a positive unfinished
group by PartialRetainedGroup. No single-containing-scope condition is used.
-/

namespace Hibana.NestedRetainedReset
open EndpointDelegation RetainedRestorationReset PartialRetainedGroup

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

def PartialKnown {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) (snapshot : ActorProgressObservation)
    (position : Nat) : Prop :=
  0 < position → position < group.rows.length → group.Known snapshot

theorem an_actual_nested_reset_keeps_or_completes_the_group_boundary
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before base : ActorProgressObservation} {previousPath nextPath scope event position : Nat}
    {credits : List Nat} {roll : DecodedRollRow}
    (covers : retainedChoicesCovered group = true)
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath scope event credits = some (roll, base))
    (initialSegment : sourceFramePrefix group.rows before position)
    (known : PartialKnown group before position) :
    (sourceFramePrefix group.rows base position ∧ PartialKnown group base position) ∨
      ((position = 0 ∨ position = group.rows.length) ∧ sourceFramePrefix group.rows base 0) := by
  obtain ⟨previous, choices, previousAt, rollMember, scopeAt,
    baseAt, choicesAt, agrees, complete⟩ :=
    a_prepared_retained_reset_has_its_exact_source_checks (group := group) prepared
  let preserved := sourceIndependentRetainedChildren group.data previous group.rolls credits roll event
  have included : ∀ child ∈ preserved, child ∈ group.rolls :=
    fun _ member => a_preserved_child_comes_from_the_exact_decoded_rolls member
  have uniform (target : Nat) (member : target ∈ group.rows) :
      contains roll target = contains roll (group.rows.head group.nonempty) := by
    have paired := group.uniformReset roll rollMember target member
    have equivalent : (contains roll target = true ↔
        contains roll (group.rows.head group.nonempty) = true) := by
      simpa only [contains, Bool.and_eq_true, decide_eq_true_eq,
        event_range_membership] using paired
    cases left : contains roll target <;>
      cases right : contains roll (group.rows.head group.nonempty) <;> simp_all
  have bits (target : Nat) (member : target ∈ group.rows) :
      base.doneState.done target =
        if preserved.any (fun child => contains child (group.rows.head group.nonempty)) then
          before.doneState.done target
        else if contains roll (group.rows.head group.nonempty) then false
        else before.doneState.done target := by
    rw [baseAt, actual_retained_reset_completion_is_exact,
      uniform_groups_are_retained_as_whole_groups group included member, uniform target member]
  have keep (unchanged : ∀ target ∈ group.rows,
      base.doneState.done target = before.doneState.done target) :
      sourceFramePrefix group.rows base position ∧ PartialKnown group base position := by
    refine ⟨⟨initialSegment.1, ?_⟩, ?_⟩
    · intro index target targetAt
      rw [unchanged target (List.mem_of_getElem? targetAt)]
      exact initialSegment.2 index target targetAt
    · intro positive unfinished
      exact (an_actual_retained_reset_cannot_erase_a_known_unfinished_group
        covers prepared initialSegment unfinished (known positive unfinished)).2
  by_cases retained : preserved.any (fun child => contains child (group.rows.head group.nonempty)) = true
  · exact .inl (keep (fun target member => by simpa only [retained, if_true] using bits target member))
  have noRetained : preserved.any (fun child => contains child (group.rows.head group.nonempty)) = false :=
    Bool.eq_false_iff.mpr retained
  by_cases inside : contains roll (group.rows.head group.nonempty) = true
  · have cleared : ∀ target ∈ group.rows, base.doneState.done target = false := by
      intro target member
      simpa only [noRetained, Bool.false_eq_true, if_false, inside, if_true] using bits target member
    have boundary : position = 0 ∨ position = group.rows.length := by
      by_cases empty : position = 0
      · exact .inl empty
      by_cases full : position = group.rows.length
      · exact .inr full
      have positive : 0 < position := by omega
      have unfinished : position < group.rows.length := by have bound := initialSegment.1; omega
      have kept := an_actual_retained_reset_cannot_erase_a_known_unfinished_group
        covers prepared initialSegment unfinished (known positive unfinished)
      have zeroBound : 0 < group.rows.length := by omega
      let target := group.rows[0]
      have targetAt : group.rows[0]? = some target :=
        List.getElem?_eq_some_iff.mpr ⟨zeroBound, rfl⟩
      have done := (kept.1.2 0 _ targetAt).2 positive
      rw [cleared _ (List.mem_of_getElem? targetAt)] at done
      cases done
    refine .inr ⟨boundary, ⟨by omega, ?_⟩⟩
    intro index target targetAt
    rw [cleared target (List.mem_of_getElem? targetAt)]
    simp
  · have outside : contains roll (group.rows.head group.nonempty) = false := Bool.eq_false_iff.mpr inside
    exact .inl (keep (fun target member => by
      simpa only [noRetained, outside, Bool.false_eq_true, if_false] using bits target member))

end Hibana.NestedRetainedReset


/-! The same retained CheckedCommit and History types now support nested
containing rolls through PartialKnown. Only a positive unfinished prefix must
keep source knowledge. The actual reset can clear only a complete or empty
group; a finished retained child is not required to preserve ancestor choices.
The checked-commit helpers are copied from the previously audited word02.
This supplies a source word, not physical custody or a new admission rule.
-/

namespace Hibana.NestedSourceWord
open EndpointDelegation RetainedRestorationReset PartialRetainedGroup NestedRetainedReset RetainedSourceWord

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_checked_frame_commit_was_unfinished
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    (checked : sample.check image choreo = true) :
    sample.before.doneState.done sample.event = false := by
  have checked := (Bool.and_eq_true_iff.mp checked).1
  have rest := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2
  cases dataAt : image.decodeActorOrder? choreo with
  | none => simp [dataAt] at rest
  | some data =>
    cases pathAt : data.normalized.paths[sample.pathIndex]? with
    | none => simp [dataAt, pathAt] at rest
    | some path =>
      cases rowAt : data.rows[sample.event]? with
      | none => simp [dataAt, pathAt, rowAt] at rest
      | some row =>
        simp only [dataAt, pathAt, rowAt, Bool.and_eq_true] at rest
        have unfinished := rest.2.2.1.1
        change sample.before.progress[sample.event]?.getD false = false
        rw [beq_iff_eq.mp unfinished]
        rfl

private theorem a_known_class_selects_its_source_path
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {snapshot : ActorProgressObservation} {path : NormalizedPath}
    (known : group.Known snapshot)
    (agrees : observedChoicesAgree (canonicalProgramSource choreo) path snapshot = true) :
    group.choices.all (fun entry => sourcePathArm? (canonicalProgramSource choreo).markers path entry.1 == some entry.2) = true := by
  apply List.all_eq_true.mpr
  intro entry member
  have atChoice := known entry member
  have present := List.mem_of_find?_eq_some atChoice
  have agreements := List.all_eq_true.mp agrees (entry.1, some entry.2) present
  exact agreements

private theorem a_checked_commit_retains_class_knowledge
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session : Nat}
    (checked : record.check image choreo session = true)
    (known : group.Known record.step.before) : group.Known record.step.after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, publication⟩ :=
    accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
  obtain ⟨eff, _, published⟩ := Option.bind_eq_some_iff.mp publication
  intro entry member
  exact a_source_publication_preserves_existing_choice published (known entry member)

private theorem a_checked_commit_consumes_the_next_class_row
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session position : Nat}
    (checked : record.check image choreo session = true)
    (initialSegment : sourceFramePrefix group.rows record.step.before position)
    (member : record.step.event ∈ group.rows) :
    group.rows[position]? = some record.step.event ∧
      sourceFramePrefix group.rows record.step.after (position + 1) := by
  obtain ⟨_, data, path, row, binding, decoded, pathAt, rowAt, rowSame, _, active,
      _, parents, completed, _, unchanged, _⟩ :=
    accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
  have same := Option.some.inj (decoded.symm.trans group.decoded)
  subst data
  obtain ⟨index, eventAt⟩ := List.mem_iff_getElem?.mp member
  have bound := (List.getElem?_eq_some_iff.mp eventAt).1
  have pending := a_checked_frame_commit_was_unfinished (checked_record_is_a_checked_commit checked)
  have later : position ≤ index := by
    have excluded : ¬ index < position := by
      intro before
      have done := (initialSegment.2 index record.step.event eventAt).2 before
      rw [pending] at done
      cases done
    omega
  have earlier : index ≤ position := by
    by_cases within : index ≤ position
    · exact within
    apply False.elim
    have positionBound : position < group.rows.length := by omega
    let before := group.rows[position]
    have beforeAt : group.rows[position]? = some before :=
      List.getElem?_eq_some_iff.mpr ⟨positionBound, rfl⟩
    have required := group.ordered path (List.mem_of_getElem? pathAt)
      (before, position) (List.mk_mem_zipIdx_iff_getElem?.mpr beforeAt)
      (record.step.event, index) (List.mk_mem_zipIdx_iff_getElem?.mpr eventAt)
      (List.any_eq_true.mpr ⟨row, active, beq_iff_eq.mpr rowSame⟩) (by omega)
    have done := List.all_eq_true.mp parents before required
    have impossible := (initialSegment.2 position before beforeAt).1 done
    omega
  have positionAt : index = position := by omega
  subst index
  refine ⟨eventAt, by omega, ?_⟩
  intro other event atOther
  by_cases same : event = record.step.event
  · have indexSame : other = position := by
      have distinct : group.rows.Nodup := group.distinct
      have atSame : group.rows[other]? = some record.step.event := by
        simpa only [same] using atOther
      exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp atOther).1 distinct).mp
        (atSame.trans eventAt.symm)
    subst other
    simpa only [same] using (show record.step.after.doneState.done record.step.event = true ↔ position < position + 1 from
      ⟨fun _ => by omega, fun _ => completed⟩)
  · have rowDifferent : other ≠ position := by intro equal; subst other; exact same (Option.some.inj (atOther.symm.trans eventAt))
    rw [unchanged event same]
    exact (initialSegment.2 other event atOther).trans
      ⟨fun less => by omega, fun less => by omega⟩

private theorem a_checked_commit_has_its_class_metadata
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

private theorem a_class_choice_has_its_observed_local_slot
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {snapshot : ActorProgressObservation} {entry : Nat × RouteArm}
    (metadata : snapshot.metadataMatches image group.data.rows = true)
    (member : entry ∈ group.choices) :
    ∃ previous, snapshot.choices.find? (fun row => row.1 == entry.1) = some (entry.1, previous) := by
  simp only [ActorProgressObservation.metadataMatches, Bool.and_eq_true, and_assoc] at metadata
  have slots := metadata.2.1
  simp only [ActorProgressObservation.choicesMatch, Bool.and_eq_true, and_assoc] at slots
  obtain ⟨slot, bound, scopeAt⟩ := List.any_eq_true.mp (group.slots entry member)
  have allocated := List.all_eq_true.mp slots.2.2 slot bound
  simp only [beq_iff_eq] at scopeAt
  rw [scopeAt] at allocated
  obtain ⟨actual, present, matched⟩ := List.any_eq_true.mp allocated
  cases found : snapshot.choices.find? (fun row => row.1 == entry.1) with
  | none =>
    have absent := List.find?_eq_none.mp found actual present
    rw [matched] at absent
    exact False.elim (absent rfl)
  | some result =>
    have key : result.1 = entry.1 := beq_iff_eq.mp
      (List.find?_some (p := fun row : Nat × Option RouteArm => row.1 == entry.1) found)
    exact ⟨result.2, congrArg some (Prod.ext key rfl)⟩

private theorem a_class_commit_publishes_its_source_knowledge
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session : Nat}
    (checked : record.check image choreo session = true)
    (member : record.step.event ∈ group.rows) : group.Known record.step.after := by
  have primitive := checked_record_is_a_checked_commit checked
  have metadata := a_checked_commit_has_its_class_metadata group.decoded primitive
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, publication⟩ :=
    accepted_actor_commit_matches_source_progress primitive
  obtain ⟨eff, effAt, published⟩ := Option.bind_eq_some_iff.mp publication
  have pathAt : canonicalEventRoutePath? (canonicalProgramSource choreo) eff =
      some (group.choices.map fun entry => (entry.1, encodeRouteArm entry.2)) := by
    simpa only [effAt, Option.bind_some] using group.paths record.step.event member
  intro entry inClass
  obtain ⟨previous, atSlot⟩ := a_class_choice_has_its_observed_local_slot metadata inClass
  exact a_source_occurrence_publishes_its_observed_local_choice
    pathAt (group.choiceMembers entry inClass) atSlot published

private theorem a_checked_class_commit_extends_its_word
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session position cycles count : Nat}
    (checked : record.check image choreo session = true)
    (initialSegment : sourceFramePrefix group.rows record.step.before position)
    (known : PartialKnown group record.step.before position)
    (balance : count = cycles * group.rows.length + position) :
    ∃ nextCycles nextPosition,
      sourceFramePrefix group.rows record.step.after nextPosition ∧
      (PartialKnown group record.step.after nextPosition) ∧
      count + (if record.step.event ∈ group.rows then 1 else 0) =
        nextCycles * group.rows.length + nextPosition ∧
      (record.step.event ∈ group.rows →
        group.rows[count % group.rows.length]? =
          some record.step.event) := by
  by_cases member : record.step.event ∈ group.rows
  · obtain ⟨atNext, nextSegment⟩ := a_checked_commit_consumes_the_next_class_row checked initialSegment member
    have bound := (List.getElem?_eq_some_iff.mp atNext).1
    have residue : count % group.rows.length = position := by
      simp only [balance, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
        Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt bound]
    refine ⟨cycles, position + 1, nextSegment,
      fun _ _ => a_class_commit_publishes_its_source_knowledge checked member, ?_, ?_⟩
    · simp only [if_pos member]; omega
    · intro _; simpa only [residue] using atNext
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, unchanged, _⟩ :=
      accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
    refine ⟨cycles, position, ⟨initialSegment.1, ?_⟩,
      fun positive unfinished => a_checked_commit_retains_class_knowledge checked (known positive unfinished), ?_, ?_⟩
    · intro index event atEvent
      have different : event ≠ record.step.event := by
        intro same
        exact member (same ▸ List.mem_of_getElem? atEvent)
      rw [unchanged event different]
      exact initialSegment.2 index event atEvent
    · simpa only [if_neg member, Nat.add_zero] using balance
    · exact fun impossible => False.elim (member impossible)


theorem an_actual_nested_commit_extends_its_source_word
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before after : ActorProgressObservation} {record : ActorCommitRecord}
    {session position cycles count : Nat}
    (covers : retainedChoicesCovered group = true)
    (committed : CheckedCommit image choreo session before after record)
    (initialSegment : sourceFramePrefix group.rows before position)
    (known : PartialKnown group before position)
    (balance : count = cycles * group.rows.length + position) :
    ∃ nextCycles nextPosition,
      sourceFramePrefix group.rows after nextPosition ∧
      (PartialKnown group after nextPosition) ∧
      count + (if record.step.event ∈ group.rows then 1 else 0) =
        nextCycles * group.rows.length + nextPosition ∧
      (record.step.event ∈ group.rows →
        group.rows[count % group.rows.length]? = some record.step.event) := by
  cases committed with
  | current checked =>
      exact a_checked_class_commit_extends_its_word checked initialSegment known balance
  | fresh prepared sameBase checked =>
      rcases an_actual_nested_reset_keeps_or_completes_the_group_boundary
        covers prepared initialSegment known with kept | reset
      · exact a_checked_class_commit_extends_its_word checked
          (by simpa only [sameBase] using kept.1)
          (by simpa only [sameBase] using kept.2) balance
      · have operationPrefix : sourceFramePrefix group.rows record.step.before 0 := by
          simpa only [sameBase] using reset.2
        have operationKnown : PartialKnown group record.step.before 0 := by intro impossible; omega
        rcases reset.1 with empty | full
        · have startBalance : count = cycles * group.rows.length + 0 := by
            simpa only [empty] using balance
          exact a_checked_class_commit_extends_its_word checked operationPrefix operationKnown startBalance
        · have startBalance : count = (cycles + 1) * group.rows.length + 0 := by
            simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero, full] using balance
          exact a_checked_class_commit_extends_its_word checked operationPrefix operationKnown startBalance

private def WordCut {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) (snapshot : ActorProgressObservation) (word : List Nat) : Prop :=
  ∃ cycles position,
    sourceFramePrefix group.rows snapshot position ∧
    (PartialKnown group snapshot position) ∧
    word.length = cycles * group.rows.length + position ∧
    sourceFrameWord group.rows word

private theorem a_retained_commit_extends_the_exact_word_cut
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before after : ActorProgressObservation} {record : ActorCommitRecord}
    {session : Nat} {word : List Nat}
    (covers : retainedChoicesCovered group = true)
    (committed : CheckedCommit image choreo session before after record)
    (cut : WordCut group before word) :
    WordCut group after (word ++ if record.step.event ∈ group.rows then [record.step.event] else []) := by
  obtain ⟨cycles, position, initialSegment, known, balance, ordered⟩ := cut
  obtain ⟨nextCycles, nextPosition, nextPrefix, nextKnown, nextBalance, nextLetter⟩ :=
    an_actual_nested_commit_extends_its_source_word covers committed initialSegment known balance
  refine ⟨nextCycles, nextPosition, nextPrefix, nextKnown, ?_, ?_⟩
  · by_cases member : record.step.event ∈ group.rows
    · simpa only [List.length_append, if_pos member, List.length_singleton] using nextBalance
    · simpa only [List.length_append, if_neg member, List.length_nil] using nextBalance
  · by_cases member : record.step.event ∈ group.rows
    · simpa only [if_pos member] using
        a_source_word_extends_by_its_next_actual_letter ordered (nextLetter member)
    · simpa only [if_neg member, List.append_nil] using ordered

/-- A newly selected group starts with an empty initialSegment. Once any of its actual
rows commits, that commit publishes the source choice knowledge. Retained
reentry cannot erase a positive partial initialSegment. Arbitrarily many outside
commits, header-only changes, skipped arms and complete outer visits remain
allowed by this induction. -/
theorem an_actual_nested_history_has_its_exact_source_word_and_prefix
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first last : ActorProgressObservation} {records : List ActorCommitRecord}
    (covers : retainedChoicesCovered group = true)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false) :
    sourceFrameWord group.rows (groupWord group.rows records) ∧
      ∃ cycles position,
        sourceFramePrefix group.rows last position ∧
        (PartialKnown group last position) ∧
        (groupWord group.rows records).length = cycles * group.rows.length + position := by
  have lift : ∀ {start finish : ActorProgressObservation} {commits : List ActorCommitRecord},
      History image choreo session start finish commits →
      WordCut group start [] → WordCut group finish (groupWord group.rows commits) := by
    intro start finish commits run
    induction run with
    | refl => intro cut; exact cut
    | quiet history progress choices ih =>
        intro cut
        obtain ⟨cycles, position, initialSegment, known, balance, ordered⟩ := ih cut
        refine ⟨cycles, position, ⟨initialSegment.1, ?_⟩, ?_, balance, ordered⟩
        · intro index event eventAt
          rw [progress]
          exact initialSegment.2 index event eventAt
        · intro positive unfinished entry member
          simpa only [SourceOrderGroup.Known, choices] using known positive unfinished entry member
    | @commit middle last records record history committed ih =>
        intro cut
        have next := a_retained_commit_extends_the_exact_word_cut covers committed (ih cut)
        by_cases member : record.step.event ∈ group.rows <;>
          simpa [groupWord, List.filterMap_append, member] using next
  have initialCut : WordCut group first [] := by
    refine ⟨0, 0, ⟨by omega, ?_⟩, ?_, by simp, ?_⟩
    · intro index event eventAt
      rw [initial event (List.mem_of_getElem? eventAt)]
      simp
    · intro impossible; omega
    · intro index event absent; simp at absent
  obtain ⟨cycles, position, initialSegment, known, balance, ordered⟩ := lift history initialCut
  exact ⟨ordered, cycles, position, initialSegment, known, balance⟩

end Hibana.NestedSourceWord


/-! Prepare the next actual source letter with arbitrary retained-child
credits. This uses actual source readiness before I/O, not a successful
post-operation snapshot and not an assumed available affine value. -/

namespace Hibana.NestedAdmissionWord
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open PartialRetainedGroup NestedRetainedReset NestedSourceWord

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_ready_source_row_is_the_next_class_row
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {event position : Nat} {snapshot : ActorProgressObservation} {data : DecodedActorOrder}
    {path : NormalizedPath} {row : DecodedActorRow}
    (decoded : image.decodeActorOrder? choreo = some data)
    (pathMember : path ∈ data.normalized.paths) (rowAt : data.rows[event]? = some row)
    (active : row ∈ data.activeRows path) (ready : sourceRowReady data path snapshot row = true)
    (initialSegment : sourceFramePrefix group.rows snapshot position)
    (member : event ∈ group.rows) :
    group.rows[position]? = some event := by
  have rowSame := decoded_actor_row_lookup_preserves_its_index (decoded_actor_order_fields decoded).2.2.2.2.1 rowAt
  have sameData := Option.some.inj (decoded.symm.trans group.decoded)
  subst data
  have readyParts := Bool.and_eq_true_iff.mp ready
  have unfinished : snapshot.doneState.done event = false := by
    simpa only [sourceRowReady, rowSame, Bool.not_eq_true'] using readyParts.1
  have parents : (group.data.sourcePredecessors path event).all snapshot.doneState.done = true := by
    simpa only [rowSame] using readyParts.2
  obtain ⟨index, eventAt⟩ := List.mem_iff_getElem?.mp member
  have later : position ≤ index := by
    have excluded : ¬ index < position := by
      intro before
      have done := (initialSegment.2 index event eventAt).2 before
      rw [unfinished] at done
      cases done
    omega
  have earlier : index ≤ position := by
    by_cases within : index ≤ position
    · exact within
    apply False.elim
    have bound := (List.getElem?_eq_some_iff.mp eventAt).1
    have positionBound : position < group.rows.length := by omega
    let previous := group.rows[position]
    have previousAt : group.rows[position]? = some previous :=
      List.getElem?_eq_some_iff.mpr ⟨positionBound, rfl⟩
    have required := group.ordered path pathMember
      (previous, position) (List.mk_mem_zipIdx_iff_getElem?.mpr previousAt)
      (event, index) (List.mk_mem_zipIdx_iff_getElem?.mpr eventAt)
      (List.any_eq_true.mpr ⟨row, active, beq_iff_eq.mpr rowSame⟩) (by omega)
    have done := List.all_eq_true.mp parents previous required
    have impossible := (initialSegment.2 position previous previousAt).1 done
    omega
  have same : index = position := by omega
  simpa only [same] using eventAt


theorem an_actual_nested_candidate_has_its_next_source_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session pathIndex event : Nat} {first last base : ActorProgressObservation}
    {records : List ActorCommitRecord} {data : DecodedActorOrder}
    {path : NormalizedPath} {row : DecodedActorRow}
    (covers : retainedChoicesCovered group = true)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (decoded : image.decodeActorOrder? choreo = some data)
    (pathAt : data.normalized.paths[pathIndex]? = some path)
    (rowAt : data.rows[event]? = some row)
    (active : row ∈ data.activeRows path) (ready : sourceRowReady data path base row = true)
    (origin : PreparedBase image choreo last base) (member : event ∈ group.rows) :
    sourceFrameWord group.rows (groupWord group.rows records ++ [event]) ∧
      group.rows[(groupWord group.rows records).length % group.rows.length]? = some event := by
  obtain ⟨ordered, cycles, position, initialSegment, known, balance⟩ :=
    an_actual_nested_history_has_its_exact_source_word_and_prefix covers history initial
  have qualify : ∀ {rounds point},
      sourceFramePrefix group.rows base point →
      (groupWord group.rows records).length = rounds * group.rows.length + point →
      group.rows[(groupWord group.rows records).length % group.rows.length]? = some event := by
    intro rounds point initialPart equation
    have next := a_ready_source_row_is_the_next_class_row decoded (List.mem_of_getElem? pathAt)
      rowAt active ready initialPart member
    have bound := (List.getElem?_eq_some_iff.mp next).1
    have residue : (groupWord group.rows records).length % group.rows.length = point := by
      simp only [equation, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
        Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt bound]
    simpa only [residue] using next
  have next : group.rows[(groupWord group.rows records).length % group.rows.length]? = some event := by
    cases origin with
    | current => exact qualify initialSegment balance
    | fresh prepared =>
      rcases an_actual_nested_reset_keeps_or_completes_the_group_boundary
        covers prepared initialSegment known with kept | reset
      · exact qualify kept.1 balance
      · rcases reset.1 with empty | full
        · apply qualify reset.2 (rounds := cycles)
          simpa only [empty] using balance
        · apply qualify reset.2 (rounds := cycles + 1)
          simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero, full] using balance
  exact ⟨a_source_word_extends_by_its_next_actual_letter ordered next, next⟩

theorem a_checked_nested_send_is_the_next_actual_group_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first last : ActorProgressObservation} {records : List ActorCommitRecord}
    {sample : SourceSendAdmission}
    (covers : retainedChoicesCovered group = true)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (sameImage : sample.image = image)
    (checked : sample.check choreo session = true)
    (origin : PreparedBase image choreo last sample.base)
    (member : sample.event ∈ group.rows) :
    group.rows[(groupWord group.rows records).length % group.rows.length]? = some sample.event := by
  obtain ⟨data, path, row, _, decoded, pathAt, rowAt, _, active, _, ready, _⟩ :=
    checked_source_send_has_its_ready_source_row checked
  rw [sameImage] at decoded
  exact (an_actual_nested_candidate_has_its_next_source_letter covers history initial
    decoded pathAt rowAt active ready origin member).2

end Hibana.NestedAdmissionWord


/-! Joint erased source/call observations with actual retained-credit
preparation. The call projection uses the existing SourceCallHistory and its
per-call matching; unrelated operations of the same actor are not serialized.
Actual physical transfer/receipt measurement is a later correspondence.
-/

namespace Hibana.NestedCallHistory
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open PartialRetainedGroup NestedRetainedReset NestedSourceWord NestedAdmissionWord RetainedCallHistory

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_source_identity_has_its_actual_row_columns
    {image : RustDescriptorImage} {choreo : Choreo} {pathIndex event eff : Nat}
    {binding : Binding} {side : Side}
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, side)) :
    event < image.eventCount ∧ image.eventEffIndex? event = some eff ∧ image.sourceRowSide? event = some side := by
  unfold sourceOperationIdentity? at identity
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at identity
  obtain ⟨data, decoded, path, pathAt, row, rowAt, entry, entryAt, actual, effectAt, same⟩ := identity
  have effectSame := congrArg Prod.fst same
  have sideSame := congrArg (fun triple : Nat × Binding × Side => triple.2.2) same
  have rowsAt := (decoded_actor_order_fields decoded).2.2.2.2.1
  have ownIndex := decoded_actor_row_lookup_preserves_its_index rowsAt rowAt
  obtain ⟨_, action, actionAt, sideAt⟩ := decoded_actor_rows_bind_operation_identity rowsAt (List.mem_of_getElem? rowAt)
  have eventBound : event < image.eventCount := by
    unfold RustDescriptorImage.eventEffIndex? at effectAt
    split at effectAt
    · assumption
    · contradiction
  refine ⟨eventBound, ?_, ?_⟩
  · exact effectAt.trans (congrArg some effectSame)
  · simp only [RustDescriptorImage.sourceRowSide?, ← ownIndex, actionAt, Option.map_some]
    exact congrArg some (sideAt.symm.trans sideSame)

private theorem a_retained_publication_uses_its_actual_row
    {entry : SourceAcceptance} {record : ActorCommitRecord} {choreo : Choreo} {session : Nat}
    (distinct : entry.sample.image.sourceRowIdentityCheck = true)
    (paired : retainedSendPublicationCheck entry record choreo session = true) :
    entry.sample.event = record.step.event := by
  obtain ⟨_, _, _, eff, binding, sent, committed, _⟩ :=
    a_retained_publication_preserves_its_source_and_wire paired
  have left := a_source_identity_has_its_actual_row_columns sent
  have right := a_source_identity_has_its_actual_row_columns committed
  have checked := List.all_eq_true.mp
    (List.all_eq_true.mp distinct entry.sample.event (List.mem_range.mpr left.1))
    record.step.event (List.mem_range.mpr right.1)
  have sameKey : entry.sample.image.eventEffIndex? entry.sample.event =
      entry.sample.image.eventEffIndex? record.step.event ∧
      entry.sample.image.sourceRowSide? entry.sample.event =
      entry.sample.image.sourceRowSide? record.step.event :=
    ⟨left.2.1.trans right.2.1.symm, left.2.2.trans right.2.2.symm⟩
  simpa only [if_pos sameKey, beq_iff_eq] using checked

private theorem a_removed_pending_row_has_no_remaining_alias
    {left right : List SourceAcceptance} {entry other : SourceAcceptance}
    (distinct : ((left ++ entry :: right).map SourceAcceptance.callRow).Nodup)
    (present : other ∈ left ++ right) (same : other.callRow = entry.callRow) : False := by
  have parts := List.nodup_append.mp
    (show (left.map SourceAcceptance.callRow ++ entry.callRow :: right.map SourceAcceptance.callRow).Nodup by
      simpa only [List.map_append, List.map_cons] using distinct)
  rcases List.mem_append.mp present with earlier | later
  · exact parts.2.2 other.callRow (List.mem_map.mpr ⟨other, earlier, rfl⟩)
      entry.callRow (by simp) same
  · have member : other.callRow ∈ right.map SourceAcceptance.callRow := List.mem_map.mpr ⟨other, later, rfl⟩
    rw [same] at member
    exact (List.nodup_cons.mp parts.2.1).1 member


/-- The unchanged generic Calls relation supplies the actual pending call's
image; this helper does not add a nested-roll premise to the call model. -/
private theorem a_pending_call_has_its_actual_image
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    {entry : SourceAcceptance} (member : entry ∈ pending) : entry.sample.image = image := by
  have partition := a_source_call_history_partitions_its_acceptances
    (the_same_call_chronology_has_exact_acceptance_publication_matching history)
  have accepted : entry ∈ entries := partition.mem_iff.mpr (List.mem_append.mpr (.inr member))
  exact (the_same_history_preserves_all_actual_accepted_checks history entry accepted).1

private theorem a_pending_call_has_its_actual_send_side
    {image : RustDescriptorImage} {choreo : Choreo} {session : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (history : Calls image choreo session first last records calls entries published pending)
    {entry : SourceAcceptance} (member : entry ∈ pending) :
    image.sourceRowSide? entry.sample.event = some .send := by
  have partition := a_source_call_history_partitions_its_acceptances
    (the_same_call_chronology_has_exact_acceptance_publication_matching history)
  have accepted : entry ∈ entries := partition.mem_iff.mpr (List.mem_append.mpr (.inr member))
  have facts := the_same_history_preserves_all_actual_accepted_checks history entry accepted
  obtain ⟨_, _, identity, _⟩ := checked_source_send_has_its_bound_wire_columns facts.2
  have columns := a_source_identity_has_its_actual_row_columns identity
  simpa only [facts.1] using columns.2.2

private theorem the_next_real_commit_keeps_the_group_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first current after : ActorProgressObservation}
    {records calls entries published pending} {record : ActorCommitRecord}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first current records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (committed : CheckedCommit image choreo session current after record)
    (member : record.step.event ∈ group.rows) :
    group.rows[(groupWord group.rows records).length % group.rows.length]? = some record.step.event := by
  obtain ⟨_, cycles, position, initialSegment, known, balance⟩ :=
    an_actual_nested_history_has_its_exact_source_word_and_prefix covers
      (the_call_chronology_has_its_actual_retained_source_history history) initial
  obtain ⟨_, _, _, _, _, next⟩ :=
    an_actual_nested_commit_extends_its_source_word covers committed initialSegment known balance
  exact next member

/-- An accepted but unpublished group send remains exactly the next source
letter. A different publication, receive or local operation cannot pass it.
Independent operations outside this group remain allowed. This conclusion is
derived from readiness, actual checked commits, and the existing unique-call
slot contract; it is not a premise of the chronology. -/
theorem actual_pending_calls_keep_their_source_letter_with_nested_children
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first last : ActorProgressObservation}
    {records calls entries published pending}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true) :
    pendingNext group.rows records pending := by
  induction history with
  | refl => simp [pendingNext]
  | quiet history progress choices ih => exact ih
  | @accept current records calls entries published pending accepted history imageAt checked origin fresh slotFree ih =>
      intro entry member inside
      rcases List.mem_append.mp member with old | new
      · exact ih entry old inside
      · have same := List.mem_singleton.mp new
        subst entry
        exact a_checked_nested_send_is_the_next_actual_group_letter covers
          (the_call_chronology_has_its_actual_retained_source_history history) initial
          imageAt checked origin inside
  | @publish current after records calls entries published left right accepted record history paired committed ih =>
      have keeps : pendingNext group.rows records (left ++ right) := by
        intro entry member
        exact ih entry (((List.sublist_cons_self accepted right).append_left left).subset member)
      by_cases inGroup : record.step.event ∈ group.rows
      · intro entry member inside
        have next := the_next_real_commit_keeps_the_group_letter covers history initial committed inGroup
        have sameEvent := Option.some.inj ((keeps entry member inside).symm.trans next)
        have acceptedMember : accepted ∈ left ++ accepted :: right := by simp
        have entryMember : entry ∈ left ++ accepted :: right :=
          ((List.sublist_cons_self accepted right).append_left left).subset member
        have acceptedImage := a_pending_call_has_its_actual_image history acceptedMember
        have entryImage := a_pending_call_has_its_actual_image history entryMember
        have rowMatch := a_retained_publication_uses_its_actual_row
          (by simpa only [acceptedImage] using distinct) paired
        have sameCall : entry.callRow = accepted.callRow := by
          apply Prod.ext
          · change entry.sample.image.role = accepted.sample.image.role
            rw [entryImage, acceptedImage]
          · exact sameEvent.trans rowMatch.symm
        have unique := a_source_call_history_has_unique_outstanding_rows
          (the_same_call_chronology_has_exact_acceptance_publication_matching history)
        exact False.elim (a_removed_pending_row_has_no_remaining_alias unique member sameCall)
      · simpa [pendingNext, groupWord, List.filterMap_append, inGroup] using keeps
  | @nonsend current after records calls entries published pending record side history committed sideAt nonSend ih =>
      by_cases inGroup : record.step.event ∈ group.rows
      · intro entry member inside
        have next := the_next_real_commit_keeps_the_group_letter covers history initial committed inGroup
        have sameEvent := Option.some.inj ((ih entry member inside).symm.trans next)
        have sending := a_pending_call_has_its_actual_send_side history member
        rw [sameEvent] at sending
        exact False.elim (nonSend (Option.some.inj (sideAt.symm.trans sending)))
      · simpa [pendingNext, groupWord, List.filterMap_append, inGroup] using ih

end Hibana.NestedCallHistory


/-! The existing exact actual acceptance/publication counts, now using the
nested retained word. Pending original sends are still counted at acceptance.
Only the source-word premise changes; physical custody remains a separate
measured execution and full raw-row catalogue obligation. -/

namespace Hibana.NestedHandoffCounts
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open RetainedCallHistory RetainedHandoffCounts RestorationCycleWords
open PartialRetainedGroup NestedSourceWord NestedAdmissionWord NestedCallHistory

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_pending_group_row_is_an_admissible_next_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session event : Nat} {first last : ActorProgressObservation}
    {records calls entries published pending}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true) (member : event ∈ group.rows)
    (positive : 0 < (acceptedRows pending).count event) :
    sourceFrameWord group.rows (groupWord group.rows records ++ [event]) := by
  have present : event ∈ acceptedRows pending := List.count_pos_iff.mp positive
  obtain ⟨entry, inPending, same⟩ := List.mem_map.mp present
  have next := actual_pending_calls_keep_their_source_letter_with_nested_children
    covers history initial distinct entry inPending (by simpa only [same] using member)
  have ordered := (an_actual_nested_history_has_its_exact_source_word_and_prefix
    covers (the_call_chronology_has_its_actual_retained_source_history history) initial).1
  exact a_source_word_extends_by_its_next_actual_letter ordered (by simpa only [same] using next)

/-- Acceptances of a later group row never outnumber actual commits of an
 earlier row, even while the later row's original sender Future is retained. -/
theorem a_later_nested_group_send_acceptance_is_after_the_earlier_actual_row
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session earlier later earlierIndex laterIndex : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (earlierAt : group.rows[earlierIndex]? = some earlier)
    (laterAt : group.rows[laterIndex]? = some later)
    (before : earlierIndex < laterIndex)
    (sending : image.sourceRowSide? later = some .send) :
    (acceptedRows entries).count later ≤ (commitRows records).count earlier := by
  have earlierMember := List.mem_of_getElem? earlierAt
  have laterMember := List.mem_of_getElem? laterAt
  have ordered := (an_actual_nested_history_has_its_exact_source_word_and_prefix
    covers (the_call_chronology_has_its_actual_retained_source_history history) initial).1
  have committed := (ordered_source_word_phase_counts_differ_by_at_most_one
    group.distinct ordered earlierAt laterAt before).1
  have earlierCount := an_ordered_group_counts_all_its_own_real_commits records earlierMember
  have laterCount := an_ordered_group_counts_all_its_own_real_commits records laterMember
  have publishedCount := every_send_row_commit_is_a_matched_actual_publication history sending
  have acceptanceCount := actual_acceptances_are_exactly_publications_and_pending_calls (event := later) history distinct
  have onePending := an_actual_row_has_at_most_one_pending_acceptance (event := later) history
  by_cases absent : (acceptedRows pending).count later = 0
  · rw [acceptanceCount, absent, Nat.add_zero, ← publishedCount]
    simpa only [earlierCount, laterCount] using committed
  · have positive : 0 < (acceptedRows pending).count later := by omega
    have appended := a_pending_group_row_is_an_admissible_next_letter
      covers history initial distinct laterMember positive
    have bound := (ordered_source_word_phase_counts_differ_by_at_most_one
      group.distinct appended earlierAt laterAt before).1
    have different : later ≠ earlier := by
      intro same
      have indices := (List.getElem?_inj (List.getElem?_eq_some_iff.mp laterAt).1 group.distinct).mp
        ((laterAt.trans (congrArg some same)).trans earlierAt.symm)
      omega
    have strict : (commitRows records).count later + 1 ≤ (commitRows records).count earlier := by
      simpa [different, earlierCount, laterCount] using bound
    rw [acceptanceCount, ← publishedCount]
    omega

/-- This is the R balance required by physical custody. It counts actual R
receipts and actual accepted R returns, never merely sender publications. -/
theorem an_actual_nested_four_row_excursion_has_nonnegative_R_balance
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session receivedR receivedG returnedG returnedR : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (sending : image.sourceRowSide? returnedR = some .send) :
    (acceptedRows entries).count returnedR ≤ (commitRows records).count receivedR := by
  exact a_later_nested_group_send_acceptance_is_after_the_earlier_actual_row covers history initial distinct
    (earlierIndex := 0) (laterIndex := 3) (by simp [rows]) (by simp [rows]) (by decide) sending

/-- The accepted R return is after the preceding G return publication. That
publication has its own real acceptance in the same call history. -/
theorem every_actual_nested_R_return_is_after_an_actual_G_return_acceptance
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session receivedR receivedG returnedG returnedR : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (sendingG : image.sourceRowSide? returnedG = some .send)
    (sendingR : image.sourceRowSide? returnedR = some .send) :
    (acceptedRows entries).count returnedR ≤ (acceptedRows entries).count returnedG := by
  have ordered := a_later_nested_group_send_acceptance_is_after_the_earlier_actual_row
    covers history initial distinct (earlier := returnedG) (later := returnedR)
    (earlierIndex := 2) (laterIndex := 3)
    (by simp [rows]) (by simp [rows]) (by decide) sendingR
  have publications := every_send_row_commit_is_a_matched_actual_publication history sendingG
  have acceptances := actual_acceptances_are_exactly_publications_and_pending_calls
    (event := returnedG) history distinct
  omega

/-- If this group's real G receipt has not been matched by a real G return,
its R receipt is likewise unmatched. Complete raw R classification then turns
this strict source balance into the existing physical custody conclusion. -/
theorem an_outstanding_actual_nested_G_receipt_has_an_outstanding_actual_R_receipt
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session receivedR receivedG returnedG returnedR : Nat}
    {first last : ActorProgressObservation} {records calls entries published pending}
    (covers : retainedChoicesCovered group = true)
    (history : Calls image choreo session first last records calls entries published pending)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (distinct : image.sourceRowIdentityCheck = true)
    (rows : group.rows = [receivedR, receivedG, returnedG, returnedR])
    (sendingG : image.sourceRowSide? returnedG = some .send)
    (sendingR : image.sourceRowSide? returnedR = some .send)
    (outstanding : (acceptedRows entries).count returnedG < (commitRows records).count receivedG) :
    (acceptedRows entries).count returnedR < (commitRows records).count receivedR := by
  have ordered := (an_actual_nested_history_has_its_exact_source_word_and_prefix
    covers (the_call_chronology_has_its_actual_retained_source_history history) initial).1
  have initialOrder := (ordered_source_word_phase_counts_differ_by_at_most_one
    group.distinct ordered (leftIndex := 0) (rightIndex := 1)
    (left := receivedR) (right := receivedG) (by simp [rows]) (by simp [rows]) (by decide)).1
  have receivedRCount := an_ordered_group_counts_all_its_own_real_commits records
    (rows := group.rows) (event := receivedR) (by simp [rows])
  have receivedGCount := an_ordered_group_counts_all_its_own_real_commits records
    (rows := group.rows) (event := receivedG) (by simp [rows])
  have returns := every_actual_nested_R_return_is_after_an_actual_G_return_acceptance
    covers history initial distinct rows sendingG sendingR
  rw [receivedRCount, receivedGCount] at initialOrder
  omega

end Hibana.NestedHandoffCounts
