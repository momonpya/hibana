import Hibana.ActorCandidateAdmission

namespace Hibana.RetainedCurrentPredecessor
open EndpointDelegation

/-- Scan only unset existing event bits. The source membership predicate
selects this candidate's predecessors, excluding parallel siblings and other
actors. This is a read-only predicate, not another completion store. -/
def pendingSourceScan (domain predecessors : List Nat) (state : CommitState) : Bool :=
  (domain.filter fun event => !state.done event).all fun event =>
    !predecessors.contains event

theorem pending_scan_checks_exactly_the_current_predecessors
    (domain predecessors : List Nat) (state : CommitState)
    (complete : ∀ event ∈ predecessors, event ∈ domain) :
    pendingSourceScan domain predecessors state = predecessors.all state.done := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro checked
    apply List.all_eq_true.mpr
    intro event member
    cases completed : state.done event with
    | true => rfl
    | false =>
      have pending : event ∈ domain.filter (fun entry => !state.done entry) :=
        List.mem_filter.mpr ⟨complete event member, by simp only [completed, Bool.not_false]⟩
      have excluded := List.all_eq_true.mp checked event pending
      have included : predecessors.contains event = true := by simpa using member
      simp only [included, Bool.not_true, Bool.false_eq_true] at excluded
  · intro ready
    apply List.all_eq_true.mpr
    intro event pending
    have pendingBit := (List.mem_filter.mp pending).2
    by_cases member : event ∈ predecessors
    · have completed := List.all_eq_true.mp ready event member
      simp only [completed, Bool.not_true, Bool.false_eq_true] at pendingBit
    · have excluded : predecessors.contains event = false := by simpa using member
      simp only [excluded, Bool.not_false]

/-- The production pending iterator covers the exact earlier resident rows;
the existing source order check proves that every prerequisite is earlier. -/
def currentSourceScan (data : DecodedActorOrder) (path : NormalizedPath)
    (before : ActorProgressObservation) (event : Nat) : Bool :=
  pendingSourceScan (List.range event) (data.sourcePredecessors path event) before.doneState

theorem checked_source_scan_needs_no_prefix_closure
    (data : DecodedActorOrder) (path : NormalizedPath)
    (before : ActorProgressObservation) (event : Nat)
    (checked : data.pathOrderCheck path = true) :
    currentSourceScan data path before event =
      (data.sourcePredecessors path event).all before.doneState.done := by
  apply pending_scan_checks_exactly_the_current_predecessors
  intro predecessor member
  exact List.mem_range.mpr
    (checked_actor_source_predecessors_are_backward checked event predecessor member)

theorem an_outgoing_current_scan_has_the_existing_source_meaning
    (image : RustDescriptorImage) (choreo : Choreo) (retained : List Nat)
    (data : DecodedActorOrder) (path : NormalizedPath)
    (before : ActorProgressObservation) (row : DecodedActorRow)
    (checked : data.pathOrderCheck path = true)
    (outgoing : row.actionId.side ≠ .receive) :
    (!before.doneState.done row.eventId && currentSourceScan data path before row.eventId) =
      sourceCandidateRowReady image choreo retained data path before row := by
  rw [a_non_receive_candidate_never_uses_retained_completion
    image choreo retained data path before row outgoing]
  unfold sourceRowReady
  rw [checked_source_scan_needs_no_prefix_closure data path before row.eventId checked]

theorem a_missing_current_predecessor_blocks_the_scan
    (domain predecessors : List Nat) (state : CommitState)
    (complete : ∀ event ∈ predecessors, event ∈ domain)
    (event : Nat) (member : event ∈ predecessors) (pending : state.done event = false) :
    pendingSourceScan domain predecessors state = false := by
  rw [pending_scan_checks_exactly_the_current_predecessors domain predecessors state complete]
  cases checked : predecessors.all state.done with
  | false => rfl
  | true =>
    have completed := List.all_eq_true.mp checked event member
    exact False.elim (Bool.false_ne_true (pending.symm.trans completed))

/-- Adding the scan to a constructor-checked compact guard neither loses a
source-ready outgoing event nor relies on the broken transitive closure. -/
theorem compact_guard_and_scan_equal_the_full_source_guard
    (expected : Nat → List Nat) (actual domain : List Nat)
    (event : Nat) (state : CommitState)
    (complete : ∀ prior ∈ expected event, prior ∈ domain)
    (covered : predecessorCoverage expected actual event = true) :
    (actual.all state.done && pendingSourceScan domain (expected event) state) =
      (expected event).all state.done := by
  rw [pending_scan_checks_exactly_the_current_predecessors domain (expected event) state complete]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro checked
    exact (Bool.and_eq_true_iff.mp checked).2
  · intro ready
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_, ready⟩
    intro prior member
    have included := List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).1 prior member
    exact List.all_eq_true.mp ready prior (by simpa using included)

/-- A completion change outside this candidate's source cut cannot alter
the scan. In particular independent parallel publications remain independent. -/
theorem unrelated_completion_does_not_change_the_scan
    (domain predecessors : List Nat) (left right : CommitState)
    (complete : ∀ event ∈ predecessors, event ∈ domain)
    (same : ∀ event ∈ predecessors, left.done event = right.done event) :
    pendingSourceScan domain predecessors left = pendingSourceScan domain predecessors right := by
  rw [pending_scan_checks_exactly_the_current_predecessors domain predecessors left complete,
    pending_scan_checks_exactly_the_current_predecessors domain predecessors right complete]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro checked
    apply List.all_eq_true.mpr
    intro event member
    rw [← same event member]
    exact List.all_eq_true.mp checked event member
  · intro checked
    apply List.all_eq_true.mpr
    intro event member
    rw [same event member]
    exact List.all_eq_true.mp checked event member

/-- The restricted repair does not add any new prerequisite to receives.
Their explicit retained-region semantics are evaluated by the existing rule. -/
def outgoingRepairGuard (retained : List Nat) (row : DecodedActorRow)
    (sourceScan : Bool) : Bool :=
  if retained.isEmpty || row.actionId.side == .receive then true else sourceScan

theorem receive_authority_is_unchanged
    (retained : List Nat) (row : DecodedActorRow) (sourceScan : Bool)
    (receiving : row.actionId.side = .receive) :
    outgoingRepairGuard retained row sourceScan = true := by
  have same : (Side.receive == Side.receive) = true := rfl
  simp only [outgoingRepairGuard, receiving, same, Bool.or_true, if_true]

theorem ordinary_nonretained_admission_is_unchanged
    (row : DecodedActorRow) (sourceScan : Bool) :
    outgoingRepairGuard [] row sourceScan = true := by
  simp only [outgoingRepairGuard, List.isEmpty_nil, Bool.true_or, if_true]


end Hibana.RetainedCurrentPredecessor
