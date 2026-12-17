import RetainedRestorationReset

/-! The source-word induction with actual nonempty retained-child credits.
The copied checked-commit lemmas below are unchanged from the canonical15
SourceFrameWord module. Only the reset case uses the separately proved exact
retained preparation. This is an erased history of observed source commits,
not a runtime counter or a replacement admission rule. Acceptance/physical
custody correspondence remains a separate obligation.
-/

namespace Hibana.RetainedSourceWord
open EndpointDelegation RetainedRestorationReset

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
    (known : 0 < position → group.Known record.step.before)
    (balance : count = cycles * group.rows.length + position) :
    ∃ nextCycles nextPosition,
      sourceFramePrefix group.rows record.step.after nextPosition ∧
      (0 < nextPosition → group.Known record.step.after) ∧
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
      fun _ => a_class_commit_publishes_its_source_knowledge checked member, ?_, ?_⟩
    · simp only [if_pos member]; omega
    · intro _; simpa only [residue] using atNext
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, unchanged, _⟩ :=
      accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
    refine ⟨cycles, position, ⟨initialSegment.1, ?_⟩,
      fun positive => a_checked_commit_retains_class_knowledge checked (known positive), ?_, ?_⟩
    · intro index event atEvent
      have different : event ≠ record.step.event := by
        intro same
        exact member (same ▸ List.mem_of_getElem? atEvent)
      rw [unchanged event different]
      exact initialSegment.2 index event atEvent
    · simpa only [if_neg member, Nat.add_zero] using balance
    · exact fun impossible => False.elim (member impossible)


/-- An overapproximation of real source commits. In the fresh case the base
comes from the actual preparation with its actual retained credits. Existing
header/borrow checks may impose further restrictions, never additional source
commits. There is no assumed property of the resulting group word. -/
inductive CheckedCommit (image : RustDescriptorImage) (choreo : Choreo) (session : Nat) :
    ActorProgressObservation → ActorProgressObservation → ActorCommitRecord → Prop where
  | current {record : ActorCommitRecord}
      (checked : record.check image choreo session = true) :
      CheckedCommit image choreo session record.step.before record.step.after record
  | fresh {before base : ActorProgressObservation} {previousPath nextPath scope event : Nat}
      {credits : List Nat} {roll : DecodedRollRow} {record : ActorCommitRecord}
      (prepared : prepareObservedActorBody? image choreo before
        previousPath nextPath scope event credits = some (roll, base))
      (sameBase : record.step.before = base)
      (checked : record.check image choreo session = true) :
      CheckedCommit image choreo session before record.step.after record

theorem an_actual_retained_commit_extends_its_source_word
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before after : ActorProgressObservation} {record : ActorCommitRecord}
    {session position cycles count : Nat}
    (single : oneContainingScope group)
    (committed : CheckedCommit image choreo session before after record)
    (initialSegment : sourceFramePrefix group.rows before position)
    (known : 0 < position → group.Known before)
    (balance : count = cycles * group.rows.length + position) :
    ∃ nextCycles nextPosition,
      sourceFramePrefix group.rows after nextPosition ∧
      (0 < nextPosition → group.Known after) ∧
      count + (if record.step.event ∈ group.rows then 1 else 0) =
        nextCycles * group.rows.length + nextPosition ∧
      (record.step.event ∈ group.rows →
        group.rows[count % group.rows.length]? = some record.step.event) := by
  cases committed with
  | current checked =>
      exact a_checked_class_commit_extends_its_word checked initialSegment known balance
  | fresh prepared sameBase checked =>
      rcases an_actual_retained_reset_preserves_a_source_group_boundary
        single prepared initialSegment known with kept | reset
      · exact a_checked_class_commit_extends_its_word checked
          (by simpa only [sameBase] using kept.1)
          (by simpa only [sameBase] using kept.2) balance
      · have operationPrefix : sourceFramePrefix group.rows record.step.before 0 := by
          simpa only [sameBase] using reset.2
        have operationKnown : 0 < 0 → group.Known record.step.before := by omega
        rcases reset.1 with empty | full
        · have startBalance : count = cycles * group.rows.length + 0 := by
            simpa only [empty] using balance
          exact a_checked_class_commit_extends_its_word checked operationPrefix operationKnown startBalance
        · have startBalance : count = (cycles + 1) * group.rows.length + 0 := by
            simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero, full] using balance
          exact a_checked_class_commit_extends_its_word checked operationPrefix operationKnown startBalance

inductive History (image : RustDescriptorImage) (choreo : Choreo) (session : Nat) :
    ActorProgressObservation → ActorProgressObservation → List ActorCommitRecord → Prop where
  | refl (state) : History image choreo session state state []
  | quiet {first middle last : ActorProgressObservation} {records : List ActorCommitRecord}
      (history : History image choreo session first middle records)
      (progress : ∀ event, last.doneState.done event = middle.doneState.done event)
      (choices : last.choices = middle.choices) :
      History image choreo session first last records
  | commit {first middle last : ActorProgressObservation} {records : List ActorCommitRecord}
      {record : ActorCommitRecord}
      (history : History image choreo session first middle records)
      (committed : CheckedCommit image choreo session middle last record) :
      History image choreo session first last (records ++ [record])

def groupWord (rows : List Nat) (records : List ActorCommitRecord) : List Nat :=
  records.filterMap fun record => if record.step.event ∈ rows then some record.step.event else none

private def WordCut {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) (snapshot : ActorProgressObservation) (word : List Nat) : Prop :=
  ∃ cycles position,
    sourceFramePrefix group.rows snapshot position ∧
    (0 < position → group.Known snapshot) ∧
    word.length = cycles * group.rows.length + position ∧
    sourceFrameWord group.rows word

private theorem a_retained_commit_extends_the_exact_word_cut
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before after : ActorProgressObservation} {record : ActorCommitRecord}
    {session : Nat} {word : List Nat}
    (single : oneContainingScope group)
    (committed : CheckedCommit image choreo session before after record)
    (cut : WordCut group before word) :
    WordCut group after (word ++ if record.step.event ∈ group.rows then [record.step.event] else []) := by
  obtain ⟨cycles, position, initialSegment, known, balance, ordered⟩ := cut
  obtain ⟨nextCycles, nextPosition, nextPrefix, nextKnown, nextBalance, nextLetter⟩ :=
    an_actual_retained_commit_extends_its_source_word single committed initialSegment known balance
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
theorem an_actual_retained_history_has_its_exact_source_word_and_prefix
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first last : ActorProgressObservation} {records : List ActorCommitRecord}
    (single : oneContainingScope group)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false) :
    sourceFrameWord group.rows (groupWord group.rows records) ∧
      ∃ cycles position,
        sourceFramePrefix group.rows last position ∧
        (0 < position → group.Known last) ∧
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
        · intro positive entry member
          simpa only [SourceOrderGroup.Known, choices] using known positive entry member
    | @commit middle last records record history committed ih =>
        intro cut
        have next := a_retained_commit_extends_the_exact_word_cut single committed (ih cut)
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

end Hibana.RetainedSourceWord
