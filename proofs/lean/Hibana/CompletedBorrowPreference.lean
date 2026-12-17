import Hibana.ActorCandidateAdmission

/-!
Parallel borrowing selects a source region; it performs no source operation.
If this logical view's participating rows are already complete, any enabled row
in that region belongs to a fresh visit. Such a candidate remains available as
a fallback, but must not hide a valid unfinished forward region. A completed
child region need not be the head of an enclosing roll, so its existing borrow
origin can correctly remain `none`.

The active-row and completion statements use the existing decoded actor order,
selected source path and observed done bits. The selector theorem preserves an
arbitrary existing eligibility predicate, including the full borrow frontier,
parked-frame ownership and all region checks. Actual candidate admission and
source commit rules are unchanged. Binding these definitions to the Rust scan
requires the focused cursor/Endpoint regressions; this is not whole-Rust
refinement and creates no runtime completion table.
-/
namespace Hibana.CompletedBorrowPreference
open EndpointDelegation

def groupRows (data : DecodedActorOrder) (path : NormalizedPath)
    (view start finish : Nat) : List DecodedActorRow :=
  (data.activeRows path).filter fun row =>
    row.view == view && start ≤ row.actionId.event && row.actionId.event < finish

def groupComplete (data : DecodedActorOrder) (path : NormalizedPath)
    (snapshot : ActorProgressObservation) (view start finish : Nat) : Bool :=
  (groupRows data path view start finish).all fun row => snapshot.doneState.done row.eventId

theorem a_complete_group_has_no_unfinished_participating_row
    {data : DecodedActorOrder} {path : NormalizedPath}
    {snapshot : ActorProgressObservation} {view start finish : Nat}
    (complete : groupComplete data path snapshot view start finish = true)
    {row : DecodedActorRow} (member : row ∈ groupRows data path view start finish) :
    snapshot.doneState.done row.eventId = true :=
  List.all_eq_true.mp complete row member

theorem completion_is_exactly_the_absence_of_pending_view_rows
    (data : DecodedActorOrder) (path : NormalizedPath)
    (snapshot : ActorProgressObservation) (view start finish : Nat) :
    groupComplete data path snapshot view start finish = true ↔
      ¬ ∃ row ∈ groupRows data path view start finish,
        snapshot.doneState.done row.eventId = false := by
  constructor
  · intro complete ⟨row, member, pending⟩
    have done := a_complete_group_has_no_unfinished_participating_row complete member
    simp [pending] at done
  · intro noPending
    apply List.all_eq_true.mpr
    intro row member
    cases done : snapshot.doneState.done row.eventId with
    | false => exact False.elim (noPending ⟨row, member, done⟩)
    | true => rfl

/-- The Rust completion scan keeps unknown choices/owners as possible rows.
Once that conservative domain is complete, every compatible selected source
path is complete too. Descriptor/guard correspondence supplies `covers`. -/
theorem completing_all_possible_rows_completes_each_compatible_source_path
    {data : DecodedActorOrder} {path : NormalizedPath}
    {snapshot : ActorProgressObservation} {view start finish : Nat}
    (possible : List DecodedActorRow)
    (covers : ∀ row ∈ groupRows data path view start finish, row ∈ possible)
    (complete : possible.all (fun row => snapshot.doneState.done row.eventId) = true) :
    groupComplete data path snapshot view start finish = true := by
  apply List.all_eq_true.mpr
  intro row member
  exact List.all_eq_true.mp complete row (covers row member)

theorem a_completed_row_has_no_current_source_candidate
    (image : RustDescriptorImage) (choreo : Choreo) (retained : List Nat)
    (data : DecodedActorOrder) (path : NormalizedPath)
    (snapshot : ActorProgressObservation) (row : DecodedActorRow)
    (done : snapshot.doneState.done row.eventId = true) :
    sourceCurrentCandidateReady image choreo retained data path snapshot row = false := by
  simp [sourceCurrentCandidateReady, sourceCandidateRowReady, done]

theorem an_admitted_row_in_a_complete_group_requires_a_fresh_visit
    (image : RustDescriptorImage) (choreo : Choreo) (retained : List Nat)
    (data : DecodedActorOrder) (path : NormalizedPath)
    (snapshot : ActorProgressObservation) (previousPath nextPath view start finish : Nat)
    (row : DecodedActorRow)
    (complete : groupComplete data path snapshot view start finish = true)
    (member : row ∈ groupRows data path view start finish)
    (admitted : sourceCurrentCandidateReady image choreo retained data path snapshot row ||
      sourceFreshCandidateReady image choreo retained snapshot previousPath nextPath data path row = true) :
    sourceFreshCandidateReady image choreo retained snapshot previousPath nextPath data path row = true := by
  have done := a_complete_group_has_no_unfinished_participating_row complete member
  simpa [a_completed_row_has_no_current_source_candidate image choreo retained data path snapshot row done]
    using admitted

structure Candidate where
  start : Nat
  split : Nat
  finish : Nat
  origin : Option (Nat × Nat)
  deriving Repr, DecidableEq

def isRepeat (complete : Candidate → Bool) (candidate : Candidate) : Bool :=
  candidate.origin.isSome || complete candidate

def choose (eligible complete : Candidate → Bool) (candidates : List Candidate) : Option Candidate :=
  match candidates.find? (fun candidate => eligible candidate && !isRepeat complete candidate) with
  | some candidate => some candidate
  | none => candidates.find? (fun candidate => eligible candidate && isRepeat complete candidate)

theorem a_complete_group_is_a_repeat_candidate
    {complete : Candidate → Bool} {candidate : Candidate}
    (done : complete candidate = true) : isRepeat complete candidate = true := by
  simp [isRepeat, done]

theorem an_unfinished_group_without_an_origin_remains_current
    {complete : Candidate → Bool} {candidate : Candidate}
    (noOrigin : candidate.origin = none) (pending : complete candidate = false) :
    isRepeat complete candidate = false := by
  simp [isRepeat, noOrigin, pending]

theorem selection_retains_an_original_candidate
    {eligible complete : Candidate → Bool} {candidates : List Candidate} {selected : Candidate}
    (chosen : choose eligible complete candidates = some selected) : selected ∈ candidates := by
  unfold choose at chosen
  cases forward : candidates.find? (fun candidate => eligible candidate && !isRepeat complete candidate) with
  | none => exact List.mem_of_find?_eq_some (by simpa [forward] using chosen)
  | some candidate =>
      have same : candidate = selected := Option.some.inj (by simpa [forward] using chosen)
      exact same ▸ List.mem_of_find?_eq_some forward

theorem selection_never_expands_existing_eligibility
    {eligible complete : Candidate → Bool} {candidates : List Candidate} {selected : Candidate}
    (chosen : choose eligible complete candidates = some selected) : eligible selected = true := by
  unfold choose at chosen
  cases forward : candidates.find? (fun candidate => eligible candidate && !isRepeat complete candidate) with
  | none =>
      have found := List.find?_some (by simpa [forward] using chosen :
        candidates.find? (fun candidate => eligible candidate && isRepeat complete candidate) = some selected)
      exact (Bool.and_eq_true_iff.mp found).1
  | some candidate =>
      have same : candidate = selected := Option.some.inj (by simpa [forward] using chosen)
      have found := List.find?_some forward
      exact same ▸ (Bool.and_eq_true_iff.mp found).1

theorem selected_regions_keep_every_existing_frontier_condition
    {eligible complete : Candidate → Bool} {candidates : List Candidate} {selected : Candidate}
    (condition : Candidate → Prop)
    (unchanged : ∀ candidate, eligible candidate = true → condition candidate)
    (chosen : choose eligible complete candidates = some selected) : condition selected :=
  unchanged selected (selection_never_expands_existing_eligibility chosen)

theorem a_parked_frame_stays_in_its_selected_region
    {eligible complete : Candidate → Bool} {candidates : List Candidate} {selected : Candidate}
    (frame : Nat)
    (retained : ∀ candidate, eligible candidate = true →
      candidate.start ≤ frame ∧ frame < candidate.finish)
    (chosen : choose eligible complete candidates = some selected) :
    selected.start ≤ frame ∧ frame < selected.finish :=
  selected_regions_keep_every_existing_frontier_condition _ retained chosen

theorem an_eligible_forward_group_prevents_repeat_fallback
    {eligible complete : Candidate → Bool} {candidates : List Candidate} {selected forward : Candidate}
    (member : forward ∈ candidates) (valid : eligible forward = true)
    (current : isRepeat complete forward = false)
    (chosen : choose eligible complete candidates = some selected) :
    isRepeat complete selected = false := by
  have present : candidates.find? (fun candidate => eligible candidate && !isRepeat complete candidate) ≠ none := by
    intro missing
    have rejected := List.find?_eq_none.mp missing forward member
    simp [valid, current] at rejected
  unfold choose at chosen
  cases found : candidates.find? (fun candidate => eligible candidate && !isRepeat complete candidate) with
  | none => exact False.elim (present found)
  | some candidate =>
      have same : candidate = selected := Option.some.inj (by simpa [found] using chosen)
      have checked := List.find?_some
        (p := fun item : Candidate => eligible item && !isRepeat complete item) found
      have admitted := (Bool.and_eq_true_iff.mp checked).2
      simpa [same] using admitted

theorem a_completed_child_does_not_hide_its_valid_forward_continuation
    {eligible complete : Candidate → Bool} (old next : Candidate)
    (oldValid : eligible old = true) (oldDone : complete old = true)
    (nextValid : eligible next = true) (nextCurrent : isRepeat complete next = false) :
    choose eligible complete [old, next] = some next := by
  simp [choose, List.find?, a_complete_group_is_a_repeat_candidate oldDone,
    oldValid, nextValid, nextCurrent]

theorem a_repeat_without_an_origin_is_preserved_when_no_forward_group_exists
    {eligible complete : Candidate → Bool} (old : Candidate)
    (oldValid : eligible old = true) (oldDone : complete old = true)
    (noOrigin : old.origin = none) :
    choose eligible complete [old] = some old ∧
      (choose eligible complete [old]).bind Candidate.origin = none := by
  simp [choose, List.find?, a_complete_group_is_a_repeat_candidate oldDone, oldValid, noOrigin]

theorem an_ineligible_parallel_sibling_cannot_be_selected
    {eligible complete : Candidate → Bool} {candidates : List Candidate} (sibling : Candidate)
    (rejected : eligible sibling = false) : choose eligible complete candidates ≠ some sibling := by
  intro chosen
  have admitted := selection_never_expands_existing_eligibility chosen
  simp [rejected] at admitted

#print axioms a_complete_group_has_no_unfinished_participating_row
#print axioms completion_is_exactly_the_absence_of_pending_view_rows
#print axioms completing_all_possible_rows_completes_each_compatible_source_path
#print axioms a_completed_row_has_no_current_source_candidate
#print axioms an_admitted_row_in_a_complete_group_requires_a_fresh_visit
#print axioms a_complete_group_is_a_repeat_candidate
#print axioms an_unfinished_group_without_an_origin_remains_current
#print axioms selection_retains_an_original_candidate
#print axioms selection_never_expands_existing_eligibility
#print axioms selected_regions_keep_every_existing_frontier_condition
#print axioms a_parked_frame_stays_in_its_selected_region
#print axioms an_eligible_forward_group_prevents_repeat_fallback
#print axioms a_completed_child_does_not_hide_its_valid_forward_continuation
#print axioms a_repeat_without_an_origin_is_preserved_when_no_forward_group_exists
#print axioms an_ineligible_parallel_sibling_cannot_be_selected
end Hibana.CompletedBorrowPreference
