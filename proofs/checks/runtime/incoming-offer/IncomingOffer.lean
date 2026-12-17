import Std

/-! Source-linked selection laws for an incoming-only endpoint offer.

This models the new selection filter, not the entire Rust runtime. The existing
exact framed-receive classifier and event-admission predicate remain parameters:
the change must neither replace them nor grant a new event. Rust bridges cover
carrier dispatch, retained preview ownership, cancellation and real wakeups.
-/
namespace IncomingOffer

inductive Mode where
  | all
  | incoming
  deriving DecidableEq

inductive Kind where
  | send
  | wireReceive
  | localAction
  | terminalArm
  deriving DecidableEq

def Kind.incoming : Kind → Bool
  | .wireReceive => true
  | .send | .localAction | .terminalArm => false

structure Candidate where
  event : Nat
  kind : Kind
  deriving DecidableEq

inductive Outcome (α : Type) where
  | pending
  | ready (row : α)
  | error (code : Nat)
  deriving DecidableEq

/-- The existing framed classifier requires exactly one admitted occurrence.
Repeated source occurrences are not collapsed by a public message label. -/
def unique : List α → Outcome α
  | [] => .pending
  | [row] => .ready row
  | _ :: _ :: _ => .error 1

def admitted (permit frameMatches : Candidate → Bool) (rows : List Candidate) : List Candidate :=
  rows.filter (fun row => row.kind.incoming && permit row && frameMatches row)

theorem unique_ready_is_a_member (rows : List α) (row : α)
    (selected : unique rows = .ready row) : row ∈ rows := by
  cases rows with
  | nil => simp [unique] at selected
  | cons first rest =>
    cases rest with
    | nil =>
      have same : first = row := by simpa [unique] using selected
      subst row
      simp
    | cons second tail => simp [unique] at selected

theorem received_selection_keeps_all_original_checks
    (permit frameMatches : Candidate → Bool) (rows : List Candidate) (row : Candidate)
    (selected : unique (admitted permit frameMatches rows) = .ready row) :
    row ∈ rows ∧ row.kind.incoming = true ∧ permit row = true ∧ frameMatches row = true := by
  have member := unique_ready_is_a_member _ row selected
  simpa [admitted, Bool.and_eq_true, and_assoc] using member

theorem disallowed_source_events_are_never_returned
    (permit frameMatches : Candidate → Bool) (rows : List Candidate) (row : Candidate)
    (blocked : permit row = false) :
    unique (admitted permit frameMatches rows) ≠ .ready row := by
  intro selected
  have allowed := (received_selection_keeps_all_original_checks _ _ _ _ selected).2.2.1
  simp [blocked] at allowed

theorem wrong_frames_are_never_returned
    (permit frameMatches : Candidate → Bool) (rows : List Candidate) (row : Candidate)
    (wrong : frameMatches row = false) :
    unique (admitted permit frameMatches rows) ≠ .ready row := by
  intro selected
  have matched := (received_selection_keeps_all_original_checks _ _ _ _ selected).2.2.2
  simp [wrong] at matched

theorem outgoing_events_are_never_framed_receives
    (permit frameMatches : Candidate → Bool) (rows : List Candidate) (row : Candidate)
    (outgoing : row.kind = .send) :
    unique (admitted permit frameMatches rows) ≠ .ready row := by
  intro selected
  have incoming := (received_selection_keeps_all_original_checks _ _ _ _ selected).2.1
  simp [outgoing, Kind.incoming] at incoming

theorem an_ambiguous_actual_frame_still_rejects (first second : α) (tail : List α) :
    unique (first :: second :: tail) = .error 1 := rfl

theorem one_exact_admitted_receive_is_preserved (row : α) :
    unique [row] = .ready row := rfl

theorem no_framed_candidate_remains_pending : unique ([] : List α) = .pending := rfl

structure Frontier (α : Type) where
  incomingLanes : List Bool
  candidate : Option α
  readyWithoutInput : Bool

/-- The incoming-only mode changes no transport receive direction. It omits
autonomous projected choices and their unframed priority. -/
def filterFrontier : Mode → Frontier α → Frontier α
  | .all, frontier => frontier
  | .incoming, frontier => ⟨frontier.incomingLanes, none, false⟩

theorem original_frontier_is_unchanged (frontier : Frontier α) :
    filterFrontier .all frontier = frontier := rfl

theorem incoming_transport_lanes_are_unchanged (mode : Mode) (frontier : Frontier α) :
    (filterFrontier mode frontier).incomingLanes = frontier.incomingLanes := by
  cases mode <;> rfl

theorem incoming_mode_has_no_unframed_candidate (frontier : Frontier α) :
    (filterFrontier .incoming frontier).candidate = none := rfl

theorem incoming_mode_does_not_defer_a_frame_to_an_unframed_choice
    (frontier : Frontier α) :
    (filterFrontier .incoming frontier).readyWithoutInput = false := rfl

/-- Exact observed ingress is considered first, including errors. An unmatched
actual frame remains an error. Only the no-frame fallback is restricted. -/
def select (mode : Mode) (observed : Outcome α) (unmatchedFrame : Bool)
    (projected : Outcome α) : Outcome α :=
  match observed with
  | .ready row => .ready row
  | .error code => .error code
  | .pending =>
    if unmatchedFrame then .error 2
    else match mode with
      | .all => projected
      | .incoming => .pending

theorem actual_incoming_selection_is_preserved
    (mode : Mode) (row : α) (unmatched : Bool) (projected : Outcome α) :
    select mode (.ready row) unmatched projected = .ready row := rfl

theorem actual_errors_are_preserved
    (mode : Mode) (code : Nat) (unmatched : Bool) (projected : Outcome α) :
    select mode (.error code) unmatched projected = .error code := rfl

theorem malformed_frame_still_rejects (mode : Mode) (projected : Outcome α) :
    select mode .pending true projected = .error 2 := rfl

theorem the_original_unframed_path_is_preserved (projected : Outcome α) :
    select .all .pending false projected = projected := rfl

theorem early_read_waits_for_real_data (projected : Outcome α) :
    select .incoming .pending false projected = .pending := rfl

theorem an_outgoing_candidate_cannot_hide_an_actual_receive (incoming outgoing : α) :
    select .incoming (.ready incoming) false (.ready outgoing) = .ready incoming := rfl

theorem incoming_ready_requires_the_original_observation
    (observed projected : Outcome α) (unmatched : Bool) (row : α)
    (selected : select .incoming observed unmatched projected = .ready row) :
    observed = .ready row := by
  cases observed with
  | ready value => simpa [select] using selected
  | error code => simp [select] at selected
  | pending => cases unmatched <;> simp [select] at selected

/-- Publication rechecks the kind of both a retained preview and a newly
materialized preview. A send preview is never exposed as an incoming one. -/
def publish (mode : Mode) (row : Candidate) : Outcome Candidate :=
  if mode = .incoming ∧ row.kind.incoming = false then .error 3 else .ready row

theorem original_publication_is_unchanged (row : Candidate) :
    publish .all row = .ready row := by simp [publish]

theorem an_incoming_preview_is_preserved (mode : Mode) (row : Candidate)
    (incoming : row.kind.incoming = true) : publish mode row = .ready row := by
  simp [publish, incoming]

theorem a_retained_outgoing_preview_cannot_be_republished_as_incoming
    (event : Nat) : publish .incoming ⟨event, .send⟩ = .error 3 := by
  simp [publish, Kind.incoming]

theorem a_local_action_is_not_a_transport_receive (event : Nat) :
    publish .incoming ⟨event, .localAction⟩ = .error 3 := by
  simp [publish, Kind.incoming]

theorem a_terminal_arm_is_not_a_transport_receive (event : Nat) :
    publish .incoming ⟨event, .terminalArm⟩ = .error 3 := by
  simp [publish, Kind.incoming]

theorem publication_ready_is_receiving (row : Candidate)
    (published : publish .incoming row = .ready row) : row.kind.incoming = true := by
  cases kind : row.kind <;> simp_all [publish, Kind.incoming]

/-- The new classifier's ready result is one of the exact old admitted framed
receives. All custody, prefix, source-arm and borrow constraints in permit stay
necessary. This is a narrowing theorem, not an alternative admission rule. -/
theorem end_to_end_selection_does_not_add_authority
    (permit frameMatches : Candidate → Bool) (rows : List Candidate)
    (unmatched : Bool) (projected : Outcome Candidate) (row : Candidate)
    (selected : select .incoming (unique (admitted permit frameMatches rows))
      unmatched projected = .ready row) :
    row ∈ rows ∧ row.kind.incoming = true ∧ permit row = true ∧ frameMatches row = true := by
  exact received_selection_keeps_all_original_checks _ _ _ _
    (incoming_ready_requires_the_original_observation _ _ _ _ selected)

#print axioms unique_ready_is_a_member
#print axioms received_selection_keeps_all_original_checks
#print axioms disallowed_source_events_are_never_returned
#print axioms wrong_frames_are_never_returned
#print axioms outgoing_events_are_never_framed_receives
#print axioms an_ambiguous_actual_frame_still_rejects
#print axioms one_exact_admitted_receive_is_preserved
#print axioms no_framed_candidate_remains_pending
#print axioms original_frontier_is_unchanged
#print axioms incoming_transport_lanes_are_unchanged
#print axioms incoming_mode_has_no_unframed_candidate
#print axioms incoming_mode_does_not_defer_a_frame_to_an_unframed_choice
#print axioms actual_incoming_selection_is_preserved
#print axioms actual_errors_are_preserved
#print axioms malformed_frame_still_rejects
#print axioms the_original_unframed_path_is_preserved
#print axioms early_read_waits_for_real_data
#print axioms an_outgoing_candidate_cannot_hide_an_actual_receive
#print axioms incoming_ready_requires_the_original_observation
#print axioms original_publication_is_unchanged
#print axioms an_incoming_preview_is_preserved
#print axioms a_retained_outgoing_preview_cannot_be_republished_as_incoming
#print axioms a_local_action_is_not_a_transport_receive
#print axioms a_terminal_arm_is_not_a_transport_receive
#print axioms publication_ready_is_receiving
#print axioms end_to_end_selection_does_not_add_authority

end IncomingOffer
