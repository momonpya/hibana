import PartialRetainedGroup

/-! A committed real loan cannot be forgotten before its actual return.
This handles nested/elastic source groups through actual retained preparation,
not by identifying a static row with a visit. An accepted R departure either
requires that real return as a source predecessor or is in an incompatible
source arm. Both alternatives are finite source facts. Existing choice and
current completion checks rule out the departure while the loan is pending.
-/

namespace Hibana.PendingRestorationLoan
open EndpointDelegation RetainedRestorationReset RetainedSourceWord RetainedAdmissionWord
open PartialRetainedGroup

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_checked_commit_was_unfinished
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

private theorem a_checked_commit_preserves_existing_group_knowledge
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session : Nat}
    (checked : record.check image choreo session = true)
    (known : group.Known record.step.before) : group.Known record.step.after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, publication⟩ :=
    accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
  obtain ⟨eff, _, published⟩ := Option.bind_eq_some_iff.mp publication
  intro entry member
  exact a_source_publication_preserves_existing_choice published (known entry member)

theorem a_checked_nonreturn_commit_keeps_the_current_loan_pending
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session loan returned : Nat}
    (rows : group.rows = [loan, returned])
    (checked : record.check image choreo session = true)
    (initialSegment : sourceFramePrefix group.rows record.step.before 1)
    (known : group.Known record.step.before) (notReturn : record.step.event ≠ returned) :
    sourceFramePrefix group.rows record.step.after 1 ∧ group.Known record.step.after := by
  have loanDone : record.step.before.doneState.done loan = true :=
    (initialSegment.2 0 loan (by simp [rows])).2 (by decide)
  have notLoan : record.step.event ≠ loan := by
    intro same
    have pending := a_checked_commit_was_unfinished (checked_record_is_a_checked_commit checked)
    rw [same, loanDone] at pending
    contradiction
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, unchanged, _⟩ :=
    accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
  refine ⟨⟨initialSegment.1, ?_⟩, a_checked_commit_preserves_existing_group_knowledge checked known⟩
  intro index target targetAt
  have member := List.mem_of_getElem? targetAt
  have two : target = loan ∨ target = returned := by simpa [rows] using member
  have different : target ≠ record.step.event := by
    rcases two with rfl | rfl
    · exact Ne.symm notLoan
    · exact Ne.symm notReturn
  rw [unchanged target different]
  exact initialSegment.2 index target targetAt

theorem an_actual_retained_nonreturn_commit_keeps_the_current_loan_pending
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before after : ActorProgressObservation} {record : ActorCommitRecord} {session loan returned : Nat}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (committed : CheckedCommit image choreo session before after record)
    (initialSegment : sourceFramePrefix group.rows before 1)
    (known : group.Known before) (notReturn : record.step.event ≠ returned) :
    sourceFramePrefix group.rows after 1 ∧ group.Known after := by
  cases committed with
  | current checked =>
      exact a_checked_nonreturn_commit_keeps_the_current_loan_pending
        rows checked initialSegment known notReturn
  | fresh prepared sameBase checked =>
      have retained := an_actual_retained_reset_cannot_erase_a_known_unfinished_group
        covers prepared initialSegment (by simp [rows]) known
      exact a_checked_nonreturn_commit_keeps_the_current_loan_pending rows checked
        (by simpa only [sameBase] using retained.1)
        (by simpa only [sameBase] using retained.2) notReturn

theorem an_actual_history_without_the_return_keeps_the_current_loan_pending
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {first last : ActorProgressObservation} {records : List ActorCommitRecord} {session loan returned : Nat}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (history : History image choreo session first last records)
    (initialSegment : sourceFramePrefix group.rows first 1) (known : group.Known first)
    (noReturn : ∀ record ∈ records, record.step.event ≠ returned) :
    sourceFramePrefix group.rows last 1 ∧ group.Known last := by
  revert noReturn
  induction history with
  | refl => intro _; exact ⟨initialSegment, known⟩
  | quiet history progress choices ih =>
      intro noReturn
      have kept := ih noReturn
      refine ⟨⟨kept.1.1, ?_⟩, ?_⟩
      · intro index event eventAt
        rw [progress]
        exact kept.1.2 index event eventAt
      · simpa only [SourceOrderGroup.Known, choices] using kept.2
  | @commit middle last records record history committed ih =>
      intro noReturn
      have kept := ih (fun earlier member => noReturn earlier (List.mem_append_left _ member))
      exact an_actual_retained_nonreturn_commit_keeps_the_current_loan_pending rows covers committed
        kept.1 kept.2 (noReturn record (List.mem_append_right _ (List.mem_singleton_self _)))

def departureAfterReturn {image : RustDescriptorImage} {choreo : Choreo}
    (group : SourceOrderGroup image choreo) (returned departure : Nat) : Bool :=
  group.data.normalized.paths.all fun path =>
    (group.data.activeRows path).all fun row =>
      if row.eventId == departure then
        group.choices.any (fun choice =>
          !(sourcePathArm? (canonicalProgramSource choreo).markers path choice.1 == some choice.2)) ||
        (group.data.sourcePredecessors path departure).contains returned
      else true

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

theorem a_known_pending_return_excludes_the_checked_source_departure
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {before : ActorProgressObservation} {sample : SourceSendAdmission} {session loan returned departure : Nat}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (ordered : departureAfterReturn group returned departure = true)
    (initialSegment : sourceFramePrefix group.rows before 1) (known : group.Known before)
    (imageAt : sample.image = image) (isDeparture : sample.event = departure)
    (origin : PreparedBase image choreo before sample.base)
    (checked : sample.check choreo session = true) : False := by
  have retained : sourceFramePrefix group.rows sample.base 1 ∧ group.Known sample.base := by
    cases origin with
    | current => exact ⟨initialSegment, known⟩
    | fresh prepared =>
        exact an_actual_retained_reset_cannot_erase_a_known_unfinished_group
          covers prepared initialSegment (by simp [rows]) known
  obtain ⟨data, path, row, entry, decoded, pathAt, rowAt, entryAt, active, side, ready, _⟩ :=
    checked_source_send_has_its_ready_source_row checked
  have decodedImage : image.decodeActorOrder? choreo = some data := by simpa only [imageAt] using decoded
  have sameData := Option.some.inj (decodedImage.symm.trans group.decoded)
  subst data
  have rowSame := decoded_actor_row_lookup_preserves_its_index
    (decoded_actor_order_fields group.decoded).2.2.2.2.1 rowAt
  have belongs : row.eventId = departure := rowSame.trans isDeparture
  have agrees : observedChoicesAgree (canonicalProgramSource choreo) path sample.base = true := by
    unfold SourceSendAdmission.check at checked
    have rest := (Bool.and_eq_true_iff.mp checked).2
    simp only [decoded, pathAt, rowAt, entryAt, Bool.and_eq_true, and_assoc] at rest
    exact rest.2.1
  have choices := a_known_group_selects_the_actual_path retained.2 agrees
  have compatible : group.choices.any (fun choice =>
      !(sourcePathArm? (canonicalProgramSource choreo).markers path choice.1 == some choice.2)) = false := by
    apply List.any_eq_false.mpr
    intro choice member
    simp only [List.all_eq_true.mp choices choice member, Bool.not_true]
    intro impossible
    cases impossible
  have one := List.all_eq_true.mp (List.all_eq_true.mp ordered path (List.mem_of_getElem? pathAt)) row active
  have predecessor : returned ∈ group.data.sourcePredecessors path departure := by
    apply List.contains_iff_mem.mp
    simpa only [belongs, beq_self_eq_true, if_true, compatible, Bool.false_or] using one
  have done := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 returned
    (by simpa only [belongs] using predecessor)
  have impossible := (retained.1.2 1 returned (by simp [rows])).1 done
  omega

theorem an_actual_accepted_departure_has_a_real_return_since_the_pending_loan
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {first last : ActorProgressObservation} {records : List ActorCommitRecord}
    {sample : SourceSendAdmission} {session loan returned departure : Nat}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (ordered : departureAfterReturn group returned departure = true)
    (history : History image choreo session first last records)
    (initialSegment : sourceFramePrefix group.rows first 1) (known : group.Known first)
    (imageAt : sample.image = image) (isDeparture : sample.event = departure)
    (origin : PreparedBase image choreo last sample.base)
    (checked : sample.check choreo session = true) :
    ∃ record ∈ records, record.step.event = returned := by
  classical
  by_cases found : ∃ record ∈ records, record.step.event = returned
  · exact found
  · have noReturn : ∀ record ∈ records, record.step.event ≠ returned := by
      intro record member same
      exact found ⟨record, member, same⟩
    have pending := an_actual_history_without_the_return_keeps_the_current_loan_pending
      rows covers history initialSegment known noReturn
    exact False.elim (a_known_pending_return_excludes_the_checked_source_departure rows covers ordered
      pending.1 pending.2 imageAt isDeparture origin checked)

theorem a_checked_source_pair_requires_its_loan_before_the_return
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {loan returned : Nat} (rows : group.rows = [loan, returned]) :
    PairedRestorationProgress.returnRequiresLoan group.data loan returned := by
  intro path selected row active same
  have required := group.ordered path selected
    (loan, 0) (by simp [rows]) (returned, 1) (by simp [rows])
    (List.any_eq_true.mpr ⟨row, active, beq_iff_eq.mpr same⟩) (by simp)
  exact required

theorem a_checked_source_pair_has_joint_membership_in_every_actual_roll
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {loan returned : Nat} {roll : DecodedRollRow}
    (rows : group.rows = [loan, returned]) (member : roll ∈ group.rolls) :
    PairedRestorationProgress.rollContains roll loan = PairedRestorationProgress.rollContains roll returned := by
  have uniform := group.uniformReset roll member returned (by simp [rows])
  have equivalent : (PairedRestorationProgress.rollContains roll returned = true ↔
      PairedRestorationProgress.rollContains roll loan = true) := by
    simpa only [rows, List.head_cons, PairedRestorationProgress.rollContains,
      Bool.and_eq_true, decide_eq_true_eq, event_range_membership] using uniform
  cases left : PairedRestorationProgress.rollContains roll loan <;>
    cases right : PairedRestorationProgress.rollContains roll returned <;> simp_all

theorem actual_retained_preparation_preserves_the_uniform_pair_invariant
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {loan returned : Nat} {before base : ActorProgressObservation}
    {previousPath nextPath scope event : Nat} {credits : List Nat} {roll : DecodedRollRow}
    (rows : group.rows = [loan, returned])
    (prepared : prepareObservedActorBody? image choreo before
      previousPath nextPath scope event credits = some (roll, base))
    (invariant : PairedRestorationProgress.paired before loan returned) :
    PairedRestorationProgress.paired base loan returned := by
  obtain ⟨previous, choices, previousAt, rollMember, scopeAt,
    baseAt, choicesAt, agrees, complete⟩ :=
    a_prepared_retained_reset_has_its_exact_source_checks (group := group) prepared
  rw [baseAt]
  exact PairedRestorationProgress.an_actual_uniform_reset_preserves_the_pair_invariant invariant
    (a_checked_source_pair_has_joint_membership_in_every_actual_roll rows rollMember)
    (fun child member => a_checked_source_pair_has_joint_membership_in_every_actual_roll rows
      (a_preserved_child_comes_from_the_exact_decoded_rolls member))

theorem every_actual_retained_history_keeps_return_implies_loan
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {first last : ActorProgressObservation} {records : List ActorCommitRecord} {session loan returned : Nat}
    (rows : group.rows = [loan, returned])
    (history : History image choreo session first last records)
    (initial : first.doneState.done returned = false) :
    PairedRestorationProgress.paired last loan returned := by
  have required := a_checked_source_pair_requires_its_loan_before_the_return rows
  induction history with
  | refl => exact PairedRestorationProgress.initial_unfinished_returns_satisfy_the_pair_invariant initial
  | quiet history progress choices ih =>
      intro returnedDone
      rw [progress] at returnedDone
      rw [progress]
      exact ih returnedDone
  | commit history committed ih =>
      cases committed with
      | current checked =>
          exact PairedRestorationProgress.a_checked_source_commit_preserves_the_pair_invariant
            group.decoded required (checked_record_is_a_checked_commit checked) ih
      | fresh prepared sameBase checked =>
          have base := actual_retained_preparation_preserves_the_uniform_pair_invariant rows prepared ih
          exact PairedRestorationProgress.a_checked_source_commit_preserves_the_pair_invariant
            group.decoded required (checked_record_is_a_checked_commit checked)
            (by simpa only [sameBase] using base)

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

theorem a_new_checked_loan_starts_the_exact_pending_pair
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {record : ActorCommitRecord} {session loan returned : Nat}
    (rows : group.rows = [loan, returned])
    (checked : record.check image choreo session = true)
    (isLoan : record.step.event = loan)
    (invariant : PairedRestorationProgress.paired record.step.before loan returned) :
    sourceFramePrefix group.rows record.step.after 1 ∧ group.Known record.step.after := by
  have different : loan ≠ returned := by simpa [rows] using group.distinct
  have pending := PairedRestorationProgress.a_new_checked_loan_leaves_its_real_return_unfinished
    (checked_record_is_a_checked_commit checked) isLoan different invariant
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, completed, _, _, _⟩ :=
    accepted_actor_commit_matches_source_progress (checked_record_is_a_checked_commit checked)
  have loanDone : record.step.after.doneState.done loan = true := by simpa only [isLoan] using completed
  refine ⟨⟨by simp [rows], ?_⟩,
    a_class_commit_publishes_its_source_knowledge checked (by simp [rows, isLoan])⟩
  intro index target targetAt
  rw [rows] at targetAt
  cases index with
  | zero =>
      have same : loan = target := by simpa using targetAt
      subst target
      simp [loanDone]
  | succ index =>
      cases index with
      | zero =>
          have same : returned = target := by simpa using targetAt
          subst target
          simp [pending]
      | succ index => simp at targetAt

theorem a_real_retained_loan_after_its_actual_history_starts_pending
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {first before after : ActorProgressObservation} {records : List ActorCommitRecord}
    {record : ActorCommitRecord} {session loan returned : Nat}
    (rows : group.rows = [loan, returned])
    (history : History image choreo session first before records)
    (initial : first.doneState.done returned = false)
    (committed : CheckedCommit image choreo session before after record)
    (isLoan : record.step.event = loan) :
    sourceFramePrefix group.rows after 1 ∧ group.Known after := by
  have invariant := every_actual_retained_history_keeps_return_implies_loan rows history initial
  cases committed with
  | current checked => exact a_new_checked_loan_starts_the_exact_pending_pair rows checked isLoan invariant
  | fresh prepared sameBase checked =>
      have base := actual_retained_preparation_preserves_the_uniform_pair_invariant rows prepared invariant
      exact a_new_checked_loan_starts_the_exact_pending_pair rows checked isLoan
        (by simpa only [sameBase] using base)

theorem every_departure_after_a_real_retained_loan_has_a_current_return
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {first before after last : ActorProgressObservation} {earlier later : List ActorCommitRecord}
    {record : ActorCommitRecord} {sample : SourceSendAdmission} {session loan returned departure : Nat}
    (rows : group.rows = [loan, returned]) (covers : retainedChoicesCovered group = true)
    (ordered : departureAfterReturn group returned departure = true)
    (history : History image choreo session first before earlier)
    (initial : first.doneState.done returned = false)
    (committed : CheckedCommit image choreo session before after record)
    (isLoan : record.step.event = loan)
    (suffix : History image choreo session after last later)
    (imageAt : sample.image = image) (isDeparture : sample.event = departure)
    (origin : PreparedBase image choreo last sample.base)
    (checked : sample.check choreo session = true) :
    ∃ returnedRecord ∈ later, returnedRecord.step.event = returned := by
  have pending := a_real_retained_loan_after_its_actual_history_starts_pending rows history initial committed isLoan
  exact an_actual_accepted_departure_has_a_real_return_since_the_pending_loan rows covers ordered suffix
    pending.1 pending.2 imageAt isDeparture origin checked

end Hibana.PendingRestorationLoan
