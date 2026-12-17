import Hibana.NullableTerminalClosure
import Hibana.NullableTerminalShortCircuit
import Hibana.OwnedRetirement

set_option autoImplicit false

namespace Hibana.NullableViewCompletion
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableHardOrigins NullableTerminalCut

/-!
Completion of a view may read a proved *quiet closed nullable body* without
marking any of its original rows done. This is deliberately narrower than a
drained terminal receipt: receiving a message is not sender publication.

The original cursor predicate still decides which pending rows can block the
view or borrowed fragment. The new callback is used only at such a blocker.
It checks a real containing nullable body, original head retirement, the
original rooted catalogue, quiet current execution and all three original
pending-I/O guards. Its identity and complete original rows are retained.

The history/Binding adapter and permanent-retirement transport contract are
the same premises used by NullableTerminalCut/Closure. This source-shaped
composition is not an extraction theorem for arbitrary compiled Rust.
-/

structure Context where
  source : Source
  nullable : Address → Bool
  bindings : Rows
  owner : Nat

structure Candidate where
  body : Body
  heads : List Nat
  locations : EndpointKey → Location
  origins : List (Nat × Witness)
  finishes : List (Nat × FinishWitness)
  word : List Point
  pendingReset : Bool
  unpublished : Bool
  stagedInput : Bool

def rooted (context : Context) (candidate : Candidate) : Bool :=
  rootedOrigins context.source context.nullable context.bindings candidate.body
    context.owner candidate.heads candidate.origins

def retired (context : Context) (candidate : Candidate) : Bool :=
  allHeadsRetired context.bindings context.owner candidate.heads candidate.locations

def quiet (context : Context) (candidate : Candidate) : Bool :=
  quietCheck context.bindings candidate.body context.owner (replay candidate.word).observe

/-- Successful read-only kernel certificate, with the minimum-zero bit and
the exact current-I/O exclusions. It carries no completion credit. -/
def checked (context : Context) (candidate : Candidate) : Bool :=
  context.nullable candidate.body.identity.site &&
    !candidate.pendingReset && !candidate.unpublished && !candidate.stagedInput &&
    retired context candidate && rooted context candidate && quiet context candidate

theorem a_successful_certificate_keeps_every_original_guard
    {context : Context} {candidate : Candidate}
    (accepted : checked context candidate = true) :
    context.nullable candidate.body.identity.site = true ∧
      candidate.pendingReset = false ∧ candidate.unpublished = false ∧
      candidate.stagedInput = false ∧ retired context candidate = true ∧
      rooted context candidate = true ∧ quiet context candidate = true := by
  simpa [checked, Bool.and_eq_true_iff, and_assoc] using accepted

theorem the_rooted_catalogue_contains_the_full_origin_catalogue
    {context : Context} {candidate : Candidate}
    (roots : rooted context candidate = true) :
    fullOrigins context.source context.nullable context.bindings candidate.body
      context.owner candidate.origins = true := by
  apply List.all_eq_true.mpr
  intro row member
  have found := List.all_eq_true.mp roots row member
  cases witness : witnessFor candidate.origins row.1 with
  | none => simp [witness] at found
  | some origin =>
      have fields :
          checkedWitness origin context.source context.nullable context.bindings
            candidate.body context.owner (entryPoint row) = true ∧
          (candidate.heads.any fun head => decide (origin.seed = .accepted head) &&
            (headCarrier context.bindings context.owner head).isSome) = true := by
        simpa only [witness, Bool.and_eq_true] using found
      simpa only [witness] using fields.1

theorem the_new_certificate_supplies_the_existing_closed_ancestor_rule
    {context : Context} {candidate : Candidate}
    (accepted : checked context candidate = true) :
    NullableTerminalClosure.closed context.source context.nullable context.bindings
      candidate.body context.owner candidate.heads candidate.locations candidate.origins
      candidate.finishes candidate.word candidate.unpublished = true := by
  obtain ⟨_, _, unpublished, _, headGone, roots, empty⟩ :=
    a_successful_certificate_keeps_every_original_guard accepted
  have origins := the_rooted_catalogue_contains_the_full_origin_catalogue roots
  simp only [NullableTerminalClosure.closed, terminalCut, unpublished, retired,
    rooted, quiet] at *
  simp only [Bool.not_false, Bool.true_and, headGone, roots, origins, empty,
    Bool.true_or]

/-- The unchanged cut function on the quiet branch. Nonquiet receipt and
completion results remain independent and are not used by this extension. -/
def snapshot (context : Context) (candidate : Candidate)
    (complete receipts children : Bool) : NullableTerminalShortCircuit.Snapshot := {
  bounds := some ⟨candidate.body.first, candidate.body.first, candidate.body.stop⟩
  pendingReset := candidate.pendingReset
  pendingBody := candidate.unpublished
  stagedInput := candidate.stagedInput
  -- nullable_terminal_full_origins(first, stop, true) uses rooted witnesses.
  fullOrigins := rooted context candidate
  quiet := quiet context candidate
  complete := complete
  receipts := receipts
  foreignChildren := children
}

theorem accepted_quiet_certificate_passes_the_unchanged_terminal_cut
    {context : Context} {candidate : Candidate}
    (accepted : checked context candidate = true) (complete receipts children : Bool) :
    (NullableTerminalShortCircuit.reorderedCut
      (snapshot context candidate complete receipts children)).result = .ok () := by
  obtain ⟨_, reset, unpublished, staged, _, roots, empty⟩ :=
    a_successful_certificate_keeps_every_original_guard accepted
  simp [NullableTerminalShortCircuit.reorderedCut,
    NullableTerminalShortCircuit.pendingPrefix, NullableTerminalShortCircuit.inspect,
    NullableTerminalShortCircuit.reorderedTail,
    NullableTerminalShortCircuit.reorderedOriginTail,
    NullableTerminalShortCircuit.accept, NullableTerminalShortCircuit.finish,
    snapshot, reset, unpublished, staged, roots, empty]

theorem the_runtime_quiet_head_and_terminal_cut_checks_derive_the_certificate
    {context : Context} {candidate : Candidate} (complete receipts children : Bool)
    (minimum : context.nullable candidate.body.identity.site = true)
    (empty : quiet context candidate = true)
    (headsGone : retired context candidate = true)
    (cut : (NullableTerminalShortCircuit.reorderedCut
      (snapshot context candidate complete receipts children)).result = .ok ()) :
    checked context candidate = true := by
  cases reset : candidate.pendingReset <;>
    cases unpublished : candidate.unpublished <;>
    cases staged : candidate.stagedInput <;>
    cases roots : rooted context candidate <;>
    simp_all [NullableTerminalShortCircuit.reorderedCut,
      NullableTerminalShortCircuit.pendingPrefix, NullableTerminalShortCircuit.inspect,
      NullableTerminalShortCircuit.reorderedTail,
      NullableTerminalShortCircuit.reorderedOriginTail,
      NullableTerminalShortCircuit.accept, NullableTerminalShortCircuit.reject,
      NullableTerminalShortCircuit.finish, snapshot, checked]

theorem a_current_accepted_message_cannot_be_hidden_by_quiet_completion
    {context : Context} {candidate : Candidate}
    (history : NullableHardOrigins.History context.source context.nullable
      context.bindings candidate.body candidate.word)
    (accepted : checked context candidate = true)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (inside : originalBodyDomain candidate.body row.1 = true) :
    seen candidate.word (entryPoint row) = false := by
  have fields := a_successful_certificate_keeps_every_original_guard accepted
  exact full_owner_quiet_excludes_even_a_remote_nonresource_prefix history
    (the_rooted_catalogue_contains_the_full_origin_catalogue fields.2.2.2.2.2.1)
    fields.2.2.2.2.2.2 present inside

theorem a_true_current_acceptance_rejects_this_completion_certificate
    {context : Context} {candidate : Candidate}
    (history : NullableHardOrigins.History context.source context.nullable
      context.bindings candidate.body candidate.word)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (inside : originalBodyDomain candidate.body row.1 = true)
    (accepted : seen candidate.word (entryPoint row) = true) :
    checked context candidate = false := by
  cases verdict : checked context candidate with
  | false => rfl
  | true =>
      have empty := a_current_accepted_message_cannot_be_hidden_by_quiet_completion
        history verdict present inside
      simp [accepted] at empty

theorem a_future_original_invocation_stays_disabled_by_the_real_retired_heads
    {context : Context} {candidate : Candidate} {future : List Point}
    (accepted : checked context candidate = true)
    (history : RetiredHistory context.source context.nullable context.bindings
      candidate.body context.owner candidate.heads candidate.locations future)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (inside : originalBodyDomain candidate.body row.1 = true) :
    seen future (entryPoint row) = false := by
  have fields := a_successful_certificate_keeps_every_original_guard accepted
  exact actual_head_retirement_prevents_a_new_body_invocation history
    fields.2.2.2.2.1 fields.2.2.2.2.2.1 present inside

theorem accepted_completion_keeps_the_original_invocation_identity
    {context : Context} {candidate : Candidate}
    (accepted : checked context candidate = true)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (inside : originalBodyDomain candidate.body row.1 = true) :
    ∃ witness, witnessFor candidate.origins row.1 = some witness ∧
      witness.identity = candidate.body.identity := by
  have fields := a_successful_certificate_keeps_every_original_guard accepted
  obtain ⟨witness, found, path⟩ := a_full_origin_catalogue_covers_every_original_message
    (the_rooted_catalogue_contains_the_full_origin_catalogue fields.2.2.2.2.2.1)
    present inside
  exact ⟨witness, found,
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp path).1).1⟩

def covers (context : Context) (candidate : Candidate) (event : Nat) : Bool :=
  originalBodyDomain candidate.body event && checked context candidate

def covered (context : Context) (candidates : List Candidate) (event : Nat) : Bool :=
  candidates.any fun candidate => covers context candidate event

theorem coverage_names_an_actual_containing_certified_body
    {context : Context} {candidates : List Candidate} {event : Nat}
    (accepted : covered context candidates event = true) :
    ∃ candidate ∈ candidates, originalBodyDomain candidate.body event = true ∧
      checked context candidate = true := by
  obtain ⟨candidate, member, result⟩ := List.any_eq_true.mp accepted
  exact ⟨candidate, member,
    (Bool.and_eq_true_iff.mp result).1, (Bool.and_eq_true_iff.mp result).2⟩

/-- `blocker` is the unchanged cursor condition: current pending row, source
range, logical role or owned payload, actor admission, selected conflict, and
the existing passive continuation rule. It is never weakened by this file. -/
def complete (context : Context) (candidates : List Candidate)
    (rows : List Nat) (blocker : Nat → Bool) : Bool :=
  rows.all fun event => !blocker event || covered context candidates event

theorem every_original_blocker_requires_its_own_containing_certificate
    {context : Context} {candidates : List Candidate} {rows : List Nat}
    {blocker : Nat → Bool} (accepted : complete context candidates rows blocker = true)
    {event : Nat} (member : event ∈ rows) (pending : blocker event = true) :
    ∃ candidate ∈ candidates, originalBodyDomain candidate.body event = true ∧
      checked context candidate = true := by
  have tested := List.all_eq_true.mp accepted event member
  have certificate : covered context candidates event = true := by
    simpa only [pending, Bool.not_true, Bool.false_or] using tested
  exact coverage_names_an_actual_containing_certified_body certificate

theorem no_certificate_preserves_the_original_completion_predicate
    (context : Context) (rows : List Nat) (blocker : Nat → Bool) :
    complete context [] rows blocker = rows.all (fun event => !blocker event) := by
  simp [complete, covered]

theorem already_complete_views_stay_complete
    {context : Context} {candidates : List Candidate} {rows : List Nat}
    {blocker : Nat → Bool} (accepted : rows.all (fun event => !blocker event) = true) :
    complete context candidates rows blocker = true := by
  apply List.all_eq_true.mpr
  intro event member
  have noWork := List.all_eq_true.mp accepted event member
  simp only [noWork, Bool.true_or]

theorem a_nonquiet_body_cannot_supply_new_completion
    (context : Context) (candidate : Candidate) (event : Nat)
    (nonquiet : quiet context candidate = false) : covers context candidate event = false := by
  simp [covers, checked, nonquiet]

theorem a_mandatory_body_cannot_supply_new_completion
    (context : Context) (candidate : Candidate) (event : Nat)
    (mandatory : context.nullable candidate.body.identity.site = false) :
    covers context candidate event = false := by
  simp [covers, checked, mandatory]

theorem pending_or_staged_work_cannot_supply_new_completion
    (context : Context) (candidate : Candidate) (event : Nat)
    (pending : candidate.pendingReset = true ∨ candidate.unpublished = true ∨
      candidate.stagedInput = true) : covers context candidate event = false := by
  rcases pending with reset | unpublished | staged <;>
    simp [covers, checked, *]

theorem an_outside_source_row_cannot_borrow_the_body_certificate
    (context : Context) (candidate : Candidate) (event : Nat)
    (outside : originalBodyDomain candidate.body event = false) :
    covers context candidate event = false := by
  simp [covers, outside]

theorem every_newly_discharged_row_is_absent_from_the_actual_current_execution
    {context : Context} {candidates : List Candidate} {rows : List Nat}
    {blocker : Nat → Bool} (accepted : complete context candidates rows blocker = true)
    (histories : ∀ candidate ∈ candidates,
      NullableHardOrigins.History context.source context.nullable context.bindings
        candidate.body candidate.word)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (member : row.1 ∈ rows) (pending : blocker row.1 = true) :
    ∃ candidate ∈ candidates, originalBodyDomain candidate.body row.1 = true ∧
      checked context candidate = true ∧ seen candidate.word (entryPoint row) = false := by
  obtain ⟨candidate, resident, inside, certificate⟩ :=
    every_original_blocker_requires_its_own_containing_certificate accepted member pending
  exact ⟨candidate, resident, inside, certificate,
    a_current_accepted_message_cannot_be_hidden_by_quiet_completion
      (histories candidate resident) certificate present inside⟩

theorem the_same_discharged_row_cannot_start_a_fresh_retired_head_invocation
    {context : Context} {candidates : List Candidate} {rows : List Nat}
    {blocker : Nat → Bool} (accepted : complete context candidates rows blocker = true)
    {row : Nat × Binding} (present : row ∈ context.bindings)
    (member : row.1 ∈ rows) (pending : blocker row.1 = true) :
    ∃ candidate ∈ candidates, originalBodyDomain candidate.body row.1 = true ∧
      ∀ future, RetiredHistory context.source context.nullable context.bindings
        candidate.body context.owner candidate.heads candidate.locations future →
        seen future (entryPoint row) = false := by
  obtain ⟨candidate, resident, inside, certificate⟩ :=
    every_original_blocker_requires_its_own_containing_certificate accepted member pending
  exact ⟨candidate, resident, inside, fun _ history =>
    a_future_original_invocation_stays_disabled_by_the_real_retired_heads
      certificate history present inside⟩

/-- Only the Boolean answer is added. Runtime cursor state, queued/accepted
messages, route selection and every completion bit remain untouched. -/
def observeCompletion {State : Type} (state : State) (context : Context)
    (candidates : List Candidate) (rows : List Nat) (blocker : Nat → Bool) : State × Bool :=
  (state, complete context candidates rows blocker)

theorem completion_publishes_no_progress_receipt_or_choice
    {State Observation : Type} (state : State) (observe : State → Observation)
    (context : Context) (candidates : List Candidate) (rows : List Nat) (blocker : Nat → Bool) :
    (observeCompletion state context candidates rows blocker).1 = state ∧
      observe (observeCompletion state context candidates rows blocker).1 = observe state := by
  exact ⟨rfl, rfl⟩

theorem even_certified_completion_does_not_excuse_an_active_operation
    (before : Option SessionFault) (operation : PublicOperationPhase)
    (active : operation ≠ .idle) :
    retirementFirstFault before operation true = before.orElse (fun _ => some .endpointDropped) := by
  simp [retirementFirstFault, active]

end Hibana.NullableViewCompletion
