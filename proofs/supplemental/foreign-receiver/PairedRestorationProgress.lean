import Hibana.ActorOccurrenceHistory
import Hibana.SourceResumptionProgress

/-! Paired loan/return progress is a property of existing completion bits.
No proof counter is used by the runtime. Uniform source roll membership prevents
a fresh loan from retaining an old completion of its real return. The final
origin theorem recovers an actual checked return after the new loan boundary,
even across arbitrary other checked resets.
-/

namespace Hibana.PairedRestorationProgress
open EndpointDelegation

structure Interval where
  first : Nat
  stop : Nat
  deriving DecidableEq

def Interval.contains (interval : Interval) (event : Nat) : Bool :=
  interval.first ≤ event && event < interval.stop

/-- Route arms and roll bodies are the source contexts which must agree for
a pair. Parallel/sequence nodes contribute their contained contexts; strict
source order is an additional separate check. -/
def contexts : Source → Nat → List Interval
  | .send _, _ => []
  | .seq left right, start | .par left right, start =>
      contexts left start ++ contexts right (start + left.eventCount)
  | .route _ left right, start =>
      ⟨start, start + left.eventCount⟩ ::
      ⟨start + left.eventCount, start + left.eventCount + right.eventCount⟩ ::
      (contexts left start ++ contexts right (start + left.eventCount))
  | .roll body, start => ⟨start, start + body.eventCount⟩ :: contexts body start

def sameContexts (rows : List Interval) (first second : Nat) : Bool :=
  rows.all fun row => row.contains first == row.contains second

theorem every_checked_context_contains_both_points_or_neither
    {rows : List Interval} {first second : Nat} {row : Interval}
    (checked : sameContexts rows first second = true) (member : row ∈ rows) :
    row.contains first = row.contains second :=
  beq_iff_eq.mp (List.all_eq_true.mp checked row member)

theorem a_scope_cut_between_the_pair_declines_the_certificate
    {rows : List Interval} {first second : Nat} {row : Interval}
    (member : row ∈ rows) (cut : row.contains first ≠ row.contains second) :
    sameContexts rows first second ≠ true := by
  intro checked
  exact cut (every_checked_context_contains_both_points_or_neither checked member)

def rollContains (roll : DecodedRollRow) (event : Nat) : Bool :=
  roll.eventStart ≤ event && event < roll.eventStart + roll.eventLength

def sameRolls (rows : List DecodedRollRow) (loan returned : Nat) : Bool :=
  rows.all fun row => rollContains row loan == rollContains row returned

theorem every_checked_reset_contains_both_paired_rows_or_neither
    {rows : List DecodedRollRow} {loan returned : Nat} {row : DecodedRollRow}
    (checked : sameRolls rows loan returned = true) (member : row ∈ rows) :
    rollContains row loan = rollContains row returned :=
  beq_iff_eq.mp (List.all_eq_true.mp checked row member)

def paired (snapshot : ActorProgressObservation) (loan returned : Nat) : Prop :=
  snapshot.doneState.done returned = true → snapshot.doneState.done loan = true

theorem initial_unfinished_returns_satisfy_the_pair_invariant
    {snapshot : ActorProgressObservation} {loan returned : Nat}
    (pending : snapshot.doneState.done returned = false) : paired snapshot loan returned := by
  intro done
  simp only [pending, Bool.false_eq_true] at done

theorem a_pending_loan_has_no_old_return_completion
    {snapshot : ActorProgressObservation} {loan returned : Nat}
    (invariant : paired snapshot loan returned)
    (pending : snapshot.doneState.done loan = false) :
    snapshot.doneState.done returned = false := by
  cases result : snapshot.doneState.done returned with
  | false => rfl
  | true =>
      have done := invariant result
      simp only [pending, Bool.false_eq_true] at done

private theorem reset_completion_exact
    (snapshot : ActorProgressObservation) (roll : DecodedRollRow)
    (choices : List (Nat × Option RouteArm)) (preserved : List DecodedRollRow)
    (event : Nat) :
    (resetObservedActor snapshot roll choices preserved).doneState.done event =
      if preserved.any (fun child => rollContains child event) then snapshot.doneState.done event
      else if rollContains roll event then false else snapshot.doneState.done event := by
  simp only [resetObservedActor, ActorProgressObservation.doneState,
    ActorProgressObservation.progress, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add,
    rollContains]
  cases snapshot.steps[event]? <;> simp

private theorem preserved_pair_membership
    {preserved : List DecodedRollRow} {loan returned : Nat}
    (same : ∀ row ∈ preserved, rollContains row loan = rollContains row returned) :
    preserved.any (fun row => rollContains row loan) =
      preserved.any (fun row => rollContains row returned) := by
  induction preserved with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.any_cons, same row List.mem_cons_self,
        ih (fun child member => same child (List.mem_cons_of_mem row member))]

theorem an_actual_uniform_reset_preserves_the_pair_invariant
    {snapshot : ActorProgressObservation} {roll : DecodedRollRow}
    {choices : List (Nat × Option RouteArm)} {preserved : List DecodedRollRow}
    {loan returned : Nat}
    (invariant : paired snapshot loan returned)
    (same : rollContains roll loan = rollContains roll returned)
    (samePreserved : ∀ child ∈ preserved,
      rollContains child loan = rollContains child returned) :
    paired (resetObservedActor snapshot roll choices preserved) loan returned := by
  have retained := preserved_pair_membership samePreserved
  unfold paired
  rw [reset_completion_exact, reset_completion_exact, ← retained, ← same]
  split
  · exact invariant
  · split
    · intro impossible; contradiction
    · exact invariant

/-- Static predecessor facts are finite source/image facts. The proposition
does not postulate an execution or the absence of a future restoration. -/
def returnRequiresLoan (data : DecodedActorOrder) (loan returned : Nat) : Prop :=
  ∀ path ∈ data.normalized.paths, ∀ row ∈ data.activeRows path,
    row.eventId = returned → loan ∈ data.sourcePredecessors path returned

theorem a_checked_source_commit_preserves_the_pair_invariant
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {data : DecodedActorOrder} {loan returned : Nat}
    (decoded : image.decodeActorOrder? choreo = some data)
    (required : returnRequiresLoan data loan returned)
    (checked : sample.check image choreo = true)
    (invariant : paired sample.before loan returned) :
    paired sample.after loan returned := by
  obtain ⟨_, actual, path, row, binding, actualAt, pathAt, rowAt, rowSame,
    viewSame, active, bindingAt, parents, marked, closed, unchanged, rest⟩ :=
    accepted_actor_commit_matches_source_progress checked
  have sameData : actual = data := Option.some.inj (actualAt.symm.trans decoded)
  subst actual
  intro returnDone
  have beforeLoan : sample.before.doneState.done loan = true := by
    by_cases isReturn : sample.event = returned
    · have requiredRow := required path (List.mem_of_getElem? pathAt) row active
        (rowSame.trans isReturn)
      exact List.all_eq_true.mp parents loan (by simpa only [isReturn] using requiredRow)
    · have priorReturn : sample.before.doneState.done returned = true :=
        (unchanged returned (Ne.symm isReturn)).symm.trans returnDone
      exact invariant priorReturn
  by_cases isLoan : loan = sample.event
  · exact isLoan.symm ▸ marked
  · exact (unchanged loan isLoan).trans beforeLoan

private theorem a_checked_commit_was_unfinished
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    (checked : sample.check image choreo = true) :
    sample.before.doneState.done sample.event = false := by
  have physical := a_checked_source_commit_has_its_physical_transition checked
  unfold ActorCommitObservation.transitionCheck at physical
  have physical := (Bool.and_eq_true_iff.mp physical).1
  cases dataAt : image.decodeActorOrder? choreo with
  | none => simp [dataAt] at physical
  | some data =>
    cases pathAt : data.normalized.paths[sample.pathIndex]? with
    | none => simp [dataAt, pathAt] at physical
    | some path =>
      cases rowAt : data.rows[sample.event]? with
      | none => simp [dataAt, pathAt, rowAt] at physical
      | some row =>
        cases bindingAt : path.bindings.find? (fun binding => binding.1 == row.actionId.event) with
        | none => simp [dataAt, pathAt, rowAt, bindingAt] at physical
        | some binding =>
          simp only [dataAt, pathAt, rowAt, bindingAt, Bool.and_eq_true] at physical
          have pending := beq_iff_eq.mp physical.2.2.2.2.1.1
          change sample.before.progress[sample.event]?.getD false = false
          rw [pending]
          rfl

theorem a_new_checked_loan_leaves_its_real_return_unfinished
    {sample : ActorCommitObservation} {image : RustDescriptorImage} {choreo : Choreo}
    {loan returned : Nat}
    (checked : sample.check image choreo = true)
    (isLoan : sample.event = loan) (different : loan ≠ returned)
    (invariant : paired sample.before loan returned) :
    sample.after.doneState.done returned = false := by
  have loanPending : sample.before.doneState.done loan = false :=
    isLoan ▸ a_checked_commit_was_unfinished checked
  have returnPending := a_pending_loan_has_no_old_return_completion invariant loanPending
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, unchanged, _⟩ :=
    accepted_actor_commit_matches_source_progress checked
  exact (unchanged returned (by simpa only [isLoan] using Ne.symm different)).trans returnPending

theorem a_required_return_cannot_be_hidden_in_an_independent_retained_child
    {data : DecodedActorOrder} {path : NormalizedPath} {rolls : List DecodedRollRow}
    {credits : List Nat} {parent child : DecodedRollRow} {entry : Nat}
    {row : DecodedActorRow}
    (active : row ∈ data.activeRows path)
    (inside : rollContains child row.eventId = true)
    (required : row.eventId ∈ data.sourcePredecessors path entry) :
    child ∉ sourceIndependentRetainedChildren data path rolls credits parent entry := by
  intro retained
  have independent := retained_source_child_rows_are_parallel_to_the_entering_operation
    retained active inside
  have absent := (Bool.and_eq_true_iff.mp independent).1
  have present : (data.sourcePredecessors path entry).contains row.eventId = true :=
    List.contains_iff_mem.mpr required
  simp only [present, Bool.not_true, Bool.false_eq_true] at absent

theorem switching_from_another_arm_cannot_retain_old_children
    {data : DecodedActorOrder} {path : NormalizedPath} {rolls : List DecodedRollRow}
    {credits : List Nat} {parent : DecodedRollRow} {entry : Nat}
    (otherArm : ∀ row ∈ data.activeRows path, row.eventId ≠ entry) :
    sourceIndependentRetainedChildren data path rolls credits parent entry = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro child retained
  unfold sourceIndependentRetainedChildren at retained
  split at retained
  · simp at retained
  · have allowed := (List.mem_filter.mp retained).2
    simp only [Bool.and_eq_true, and_assoc] at allowed
    have enters := allowed.2.2.2.2.2.2.2
    obtain ⟨row, member, same⟩ := List.any_eq_true.mp enters
    exact otherArm row member (beq_iff_eq.mp same)

theorem a_previous_body_without_preserved_children_requires_the_actual_return
    {source : CanonicalProgramSource} {data : DecodedActorOrder} {path : NormalizedPath}
    {snapshot : ActorProgressObservation} {roll : DecodedRollRow} {row : DecodedActorRow}
    (complete : sourceActorBodyComplete source data path snapshot roll = true)
    (active : row ∈ data.activeRows path) (inside : rollContains roll row.eventId = true) :
    snapshot.doneState.done row.eventId = true := by
  have one := List.all_eq_true.mp (a_completed_source_body_has_its_current_rows complete) row active
  change (if rollContains roll row.eventId then snapshot.doneState.done row.eventId else true) = true at one
  simpa only [inside, if_true] using one

theorem a_current_return_completion_has_a_real_commit_after_the_new_loan
    {image : RustDescriptorImage} {choreo : Choreo} {session returned : Nat}
    {first final : ActorProgressObservation × Nat} {cleared : List Nat} {commits : Nat}
    (history : ActorMeasuredHistory image choreo session first final cleared commits)
    (pending : first.1.doneState.done returned = false)
    (completed : final.1.doneState.done returned = true) :
    ∃ before after prior marked later priorCommits laterCommits record,
      ActorMeasuredHistory image choreo session first before prior priorCommits ∧
      ActorMeasuredCommit image choreo session before after marked record ∧
      ActorMeasuredHistory image choreo session after final later laterCommits ∧
      record.step.event = returned ∧ returned ∉ later ∧
      record.check image choreo session = true := by
  rcases a_completed_mixed_history_row_has_its_actual_commit_origin history completed with
    ⟨old, _⟩ | ⟨before, after, prior, marked, later, priorCommits, laterCommits,
      record, initialHistory, actual, suffix, same, unreset⟩
  · simp only [pending, Bool.false_eq_true] at old
  · exact ⟨before, after, prior, marked, later, priorCommits, laterCommits,
      record, initialHistory, actual, suffix, same, unreset,
      (a_measured_commit_retains_its_checked_source_and_wire actual).1⟩

end Hibana.PairedRestorationProgress
