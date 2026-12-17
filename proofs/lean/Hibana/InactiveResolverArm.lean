import Std
import Hibana.PublicOperationKernel

/-
  Independent, pure, narrowly conservative classifier model. The old lookup
  is defined from concrete local rows, exact typed contracts, ordered arm
  ranges, controller entries, and first-pending/first-completed preference.
  Only old LabelMismatch changes. No successful index, PayloadMismatch,
  unknown contract, owned payload, or explicit resolver rejection changes.
  Rust decoding, callback implementation, I/O and liveness are not proved.
-/
namespace Hibana.InactiveResolverArm

inductive Payload where
  | wire (schema : Nat)
  | endpoint (role : Nat)
  deriving DecidableEq, Repr

inductive Direction where
  | send | local | recv
  deriving DecidableEq, Repr

structure Contract where
  role : Nat
  label : Nat
  payload : Payload
  deriving DecidableEq, Repr

structure Event where
  role : Nat
  label : Nat
  payload : Payload
  direction : Direction
  lane : Option Nat
  effect : Nat
  completed : Bool
  deriving DecidableEq, Repr

abbrev Rows := List (Option Event)

def rowAt (rows : Rows) (index : Nat) : Option Event :=
  (rows[index]?).bind id

def eventMatches (event : Event) (contract : Contract) : Bool :=
  decide (event.direction ≠ .recv ∧ event.role = contract.role ∧
    event.label = contract.label ∧ event.payload = contract.payload)

def exactRow (rows : Rows) (index : Nat) (contract : Contract) : Bool :=
  (rowAt rows index).any (fun event => eventMatches event contract)

def metadataAt (rows : Rows) (index : Nat) : Option Event := do
  let event ← rowAt rows index
  let _ ← event.lane
  pure event

def eligibleRow (rows : Rows) (index : Nat) (contract : Contract) : Bool :=
  exactRow rows index contract && (metadataAt rows index).isSome

def pendingRow (rows : Rows) (index : Nat) (contract : Contract) : Bool :=
  eligibleRow rows index contract && !(rowAt rows index).any (·.completed)

inductive Arm where
  | left | right
  deriving DecidableEq, Repr

def Arm.opposite : Arm → Arm
  | .left => .right
  | .right => .left

def decodeArm : Nat → Option Arm
  | 0 => some .left
  | 1 => some .right
  | _ => none

structure Scope where
  program : Nat
  id : Nat
  resolver : Option Nat
  start : Nat
  split : Nat
  stop : Nat
  leftEntry : Option Nat
  rightEntry : Option Nat
  deriving DecidableEq, Repr

def Scope.ordered (scope : Scope) : Prop :=
  scope.start ≤ scope.split ∧ scope.split ≤ scope.stop

instance (scope : Scope) : Decidable scope.ordered :=
  inferInstanceAs (Decidable (scope.start ≤ scope.split ∧ scope.split ≤ scope.stop))

def Scope.contains (scope : Scope) (arm : Arm) (index : Nat) : Bool :=
  match arm with
  | .left => decide (scope.start ≤ index ∧ index < scope.split)
  | .right => decide (scope.split ≤ index ∧ index < scope.stop)

def Scope.entry (scope : Scope) : Arm → Option Nat
  | .left => scope.leftEntry
  | .right => scope.rightEntry

def Scope.indices (scope : Scope) (arm : Arm) : List Nat :=
  (List.range scope.stop).filter (scope.contains arm)

/-- First unfinished eligible row, else first eligible row. If no unfinished
row exists, every eligible row is completed, reproducing that fallback. -/
def armSearch (rows : Rows) (scope : Scope) (arm : Arm)
    (contract : Contract) : Option Nat :=
  match (scope.indices arm).find? (fun index => pendingRow rows index contract) with
  | some index => some index
  | none => (scope.indices arm).find? (fun index => eligibleRow rows index contract)

inductive Error where
  | unavailable
  | invariant
  | outOfOrder
  | labelMismatch (expected actual : Nat)
  | payloadMismatch (expected actual : Payload)
  | resolverReject (resolver : Nat)
  | sessionFault (kind : Nat)
  deriving DecidableEq, Repr

abbrev Result := Except Error Nat

def oldSelected (rows : Rows) (scope : Scope) (rawArm original : Nat)
    (contract : Contract) : Result :=
  match decodeArm rawArm with
  | none => .error .invariant
  | some arm =>
    if scope.contains arm original && exactRow rows original contract then .ok original
    else match scope.entry arm with
    | some entry =>
      match metadataAt rows entry with
      | none => .error .invariant
      | some event =>
        if exactRow rows entry contract then .ok entry
        else match armSearch rows scope arm contract with
        | some index => .ok index
        | none =>
          if event.label = contract.label then
            .error (.payloadMismatch event.payload contract.payload)
          else .error (.labelMismatch event.label contract.label)
    | none => match armSearch rows scope arm contract with
      | some index => .ok index
      | none => .error .invariant

structure Selection where
  program : Nat
  scope : Nat
  resolver : Nat
  arm : Nat
  deriving DecidableEq, Repr

def inactiveExact (rows : Rows) (scope : Scope) (selection : Selection)
    (original : Nat) (contract : Contract) : Bool :=
  decide scope.ordered &&
  decide (selection.program = scope.program ∧ selection.scope = scope.id ∧
    scope.resolver = some selection.resolver) &&
  (match contract.payload with | .wire _ => true | .endpoint _ => false) &&
  (match decodeArm selection.arm with
    | none => false
    | some arm => scope.contains arm.opposite original) &&
  exactRow rows original contract

def refineLabelMismatch (inactive : Bool) : Result → Result
  | .error (.labelMismatch expected actual) =>
      if inactive then .error .unavailable else .error (.labelMismatch expected actual)
  | other => other

def newSelected (rows : Rows) (scope : Scope) (selection : Selection)
    (original : Nat) (contract : Contract) : Result :=
  refineLabelMismatch (inactiveExact rows scope selection original contract)
    (oldSelected rows scope selection.arm original contract)

theorem opposite_is_distinct (arm : Arm) : arm.opposite ≠ arm := by
  cases arm <;> decide

theorem opposite_ranges_disjoint (scope : Scope) (arm : Arm) (index : Nat)
    (opposite : scope.contains arm.opposite index = true) :
    scope.contains arm index = false := by
  cases arm <;> simp [Scope.contains, Arm.opposite] at * <;> omega

theorem scope_indices_exact (scope : Scope) (arm : Arm) (index : Nat)
    (ordered : scope.ordered) :
    index ∈ scope.indices arm ↔ scope.contains arm index = true := by
  constructor
  · intro member
    exact (List.mem_filter.mp member).2
  · intro member
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, member⟩
    cases arm <;> simp [Scope.contains, Scope.ordered] at * <;> omega

theorem exact_row_has_full_contract (rows : Rows) (index : Nat) (contract : Contract)
    (exact : exactRow rows index contract = true) :
    ∃ event, rowAt rows index = some event ∧ event.direction ≠ .recv ∧
      event.role = contract.role ∧ event.label = contract.label ∧
      event.payload = contract.payload := by
  cases located : rowAt rows index with
  | none => simp [exactRow, located] at exact
  | some event =>
    refine ⟨event, rfl, ?_⟩
    simpa [exactRow, located, eventMatches] using exact

theorem arm_search_has_exact_member (rows : Rows) (scope : Scope) (arm : Arm)
    (contract : Contract) (index : Nat)
    (found : armSearch rows scope arm contract = some index) :
    index ∈ scope.indices arm ∧ eligibleRow rows index contract = true := by
  unfold armSearch at found
  cases pending : (scope.indices arm).find? (fun index => pendingRow rows index contract) with
  | some selected =>
    simp only [pending, Option.some.injEq] at found
    subst selected
    refine ⟨List.mem_of_find?_eq_some pending, ?_⟩
    have checked : pendingRow rows index contract = true :=
      List.find?_some (p := fun i => pendingRow rows i contract) pending
    have both : eligibleRow rows index contract = true ∧
        (!(rowAt rows index).any (·.completed)) = true := by
      simpa only [pendingRow, Bool.and_eq_true] using checked
    exact both.1
  | none =>
    simp only [pending] at found
    exact ⟨List.mem_of_find?_eq_some found,
      List.find?_some (p := fun i => eligibleRow rows i contract) found⟩

theorem arm_search_none_exact (rows : Rows) (scope : Scope) (arm : Arm)
    (contract : Contract) :
    armSearch rows scope arm contract = none ↔
      ∀ index ∈ scope.indices arm, eligibleRow rows index contract = false := by
  constructor
  · intro missing index member
    unfold armSearch at missing
    cases pending : (scope.indices arm).find? (fun index => pendingRow rows index contract) with
    | some selected => simp [pending] at missing
    | none =>
      simp only [pending] at missing
      simpa using List.find?_eq_none.mp missing index member
  · intro absent
    have pending : (scope.indices arm).find? (fun index => pendingRow rows index contract) = none := by
      apply List.find?_eq_none.mpr
      intro index member
      simp [pendingRow, absent index member]
    have empty : (scope.indices arm).find? (fun index => eligibleRow rows index contract) = none := by
      apply List.find?_eq_none.mpr
      intro index member
      simp [absent index member]
    simp [armSearch, pending, empty]

theorem arm_search_preserves_first_pending (rows : Rows) (scope : Scope) (arm : Arm)
    (contract : Contract) (index : Nat)
    (first : (scope.indices arm).find? (fun i => pendingRow rows i contract) = some index) :
    armSearch rows scope arm contract = some index := by
  simp [armSearch, first]

theorem selected_original_keeps_exact_index (rows : Rows) (scope : Scope)
    (rawArm original : Nat) (arm : Arm) (contract : Contract)
    (decoded : decodeArm rawArm = some arm)
    (inside : scope.contains arm original = true)
    (exact : exactRow rows original contract = true) :
    oldSelected rows scope rawArm original contract = .ok original := by
  simp [oldSelected, decoded, inside, exact]

theorem selected_entry_keeps_exact_index (rows : Rows) (scope : Scope)
    (rawArm original entry : Nat) (arm : Arm) (contract : Contract) (event : Event)
    (decoded : decodeArm rawArm = some arm)
    (notOriginal : (scope.contains arm original && exactRow rows original contract) = false)
    (entryAt : scope.entry arm = some entry)
    (metadata : metadataAt rows entry = some event)
    (exact : exactRow rows entry contract = true) :
    oldSelected rows scope rawArm original contract = .ok entry := by
  simp [oldSelected, decoded, notOriginal, entryAt, metadata, exact]

theorem selected_scan_keeps_exact_index (rows : Rows) (scope : Scope)
    (rawArm original entry index : Nat) (arm : Arm) (contract : Contract) (event : Event)
    (decoded : decodeArm rawArm = some arm)
    (notOriginal : (scope.contains arm original && exactRow rows original contract) = false)
    (entryAt : scope.entry arm = some entry)
    (metadata : metadataAt rows entry = some event)
    (notEntry : exactRow rows entry contract = false)
    (scan : armSearch rows scope arm contract = some index) :
    oldSelected rows scope rawArm original contract = .ok index := by
  simp [oldSelected, decoded, notOriginal, entryAt, metadata, notEntry, scan]

theorem refine_success_exact (inactive : Bool) (result : Result) (index : Nat) :
    refineLabelMismatch inactive result = .ok index ↔ result = .ok index := by
  cases result with
  | ok selected => simp [refineLabelMismatch]
  | error error => cases error <;> cases inactive <;> simp [refineLabelMismatch]

theorem new_success_exact (rows : Rows) (scope : Scope) (selection : Selection)
    (original : Nat) (contract : Contract) (index : Nat) :
    newSelected rows scope selection original contract = .ok index ↔
      oldSelected rows scope selection.arm original contract = .ok index :=
  refine_success_exact _ _ _

theorem an_existing_success_is_identical (rows : Rows) (scope : Scope)
    (selection : Selection) (original index : Nat) (contract : Contract)
    (accepted : oldSelected rows scope selection.arm original contract = .ok index) :
    newSelected rows scope selection original contract = .ok index :=
  (new_success_exact _ _ _ _ _ _).mpr accepted

theorem no_new_index_can_be_admitted (rows : Rows) (scope : Scope)
    (selection : Selection) (original index : Nat) (contract : Contract)
    (accepted : newSelected rows scope selection original contract = .ok index) :
    oldSelected rows scope selection.arm original contract = .ok index :=
  (new_success_exact _ _ _ _ _ _).mp accepted

theorem refine_false_is_identity (result : Result) :
    refineLabelMismatch false result = result := by
  cases result with
  | ok index => rfl
  | error error => cases error <;> rfl

theorem refinement_changes_exactly_label_mismatch (inactive : Bool) (result : Result) :
    refineLabelMismatch inactive result ≠ result ↔
      inactive = true ∧ ∃ expected actual, result = .error (.labelMismatch expected actual) := by
  cases result with
  | ok index => simp [refineLabelMismatch]
  | error error => cases error <;> cases inactive <;> simp [refineLabelMismatch]

theorem payload_mismatch_is_unchanged (inactive : Bool) (expected actual : Payload) :
    refineLabelMismatch inactive (.error (.payloadMismatch expected actual)) =
      .error (.payloadMismatch expected actual) := by
  rfl

theorem invariant_is_unchanged (inactive : Bool) :
    refineLabelMismatch inactive (.error .invariant) = .error .invariant := by
  rfl

theorem inactive_requires_exact_opposite (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (inactive : inactiveExact rows scope selection original contract = true) :
    scope.ordered ∧ selection.program = scope.program ∧ selection.scope = scope.id ∧
      scope.resolver = some selection.resolver ∧
      (∃ schema, contract.payload = .wire schema) ∧
      (∃ arm, decodeArm selection.arm = some arm ∧
        scope.contains arm.opposite original = true ∧ scope.contains arm original = false) ∧
      exactRow rows original contract = true := by
  simp only [inactiveExact, Bool.and_eq_true, decide_eq_true_eq] at inactive
  obtain ⟨⟨⟨⟨ordered, key⟩, wire⟩, opposite⟩, exact⟩ := inactive
  refine ⟨ordered, key.1, key.2.1, key.2.2, ?_, ?_, exact⟩
  · cases payload : contract.payload with
    | wire schema => exact ⟨schema, rfl⟩
    | endpoint role => simp [payload] at wire
  · cases decoded : decodeArm selection.arm with
    | none => simp [decoded] at opposite
    | some arm =>
      simp only [decoded] at opposite
      exact ⟨arm, rfl, opposite, opposite_ranges_disjoint scope arm original opposite⟩

theorem changed_result_has_full_outbound_witness (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (changed : newSelected rows scope selection original contract ≠
      oldSelected rows scope selection.arm original contract) :
    ∃ event, rowAt rows original = some event ∧ event.direction ≠ .recv ∧
      event.role = contract.role ∧ event.label = contract.label ∧
      event.payload = contract.payload := by
  have conditions := (refinement_changes_exactly_label_mismatch _ _).mp changed
  have exact := (inactive_requires_exact_opposite _ _ _ _ _ conditions.1).2.2.2.2.2.2
  exact exact_row_has_full_contract rows original contract exact

theorem ineligible_is_identical (rows : Rows) (scope : Scope) (selection : Selection)
    (original : Nat) (contract : Contract)
    (inactive : inactiveExact rows scope selection original contract = false) :
    newSelected rows scope selection original contract =
      oldSelected rows scope selection.arm original contract := by
  simp [newSelected, inactive, refine_false_is_identity]

theorem wrong_original_contract_is_identical (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (wrong : exactRow rows original contract = false) :
    newSelected rows scope selection original contract =
      oldSelected rows scope selection.arm original contract := by
  apply ineligible_is_identical
  simp [inactiveExact, wrong]

theorem owned_send_is_identical (rows : Rows) (scope : Scope) (selection : Selection)
    (original role label payloadRole : Nat) :
    newSelected rows scope selection original ⟨role, label, .endpoint payloadRole⟩ =
      oldSelected rows scope selection.arm original ⟨role, label, .endpoint payloadRole⟩ := by
  apply ineligible_is_identical
  simp [inactiveExact]

theorem wrong_scope_key_is_identical (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (wrong : selection.scope ≠ scope.id) :
    newSelected rows scope selection original contract =
      oldSelected rows scope selection.arm original contract := by
  apply ineligible_is_identical
  simp [inactiveExact, wrong]

theorem wrong_program_key_is_identical (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (wrong : selection.program ≠ scope.program) :
    newSelected rows scope selection original contract =
      oldSelected rows scope selection.arm original contract := by
  apply ineligible_is_identical
  simp [inactiveExact, wrong]

theorem missing_dynamic_resolver_is_identical (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (missing : scope.resolver = none) :
    newSelected rows scope selection original contract =
      oldSelected rows scope selection.arm original contract := by
  apply ineligible_is_identical
  simp [inactiveExact, missing]

theorem invalid_arm_is_identical (rows : Rows) (scope : Scope)
    (selection : Selection) (original : Nat) (contract : Contract)
    (invalid : decodeArm selection.arm = none) :
    newSelected rows scope selection original contract =
      oldSelected rows scope selection.arm original contract := by
  apply ineligible_is_identical
  simp [inactiveExact, invalid]

theorem metadata_preserves_exact_row (rows : Rows) (index : Nat) (event : Event)
    (metadata : metadataAt rows index = some event) :
    rowAt rows index = some event := by
  cases located : rowAt rows index with
  | none => simp [metadataAt, located] at metadata
  | some actual =>
    cases lane : actual.lane with
    | none => simp [metadataAt, located, lane] at metadata
    | some value =>
      have same : actual = event := by
        simpa [metadataAt, located, lane] using metadata
      simp [same]

/-- No classification result is assumed. The old mismatch and new refusal
are both derived from the actual entry, the exact original row, the same
resolver key, opposite interval membership, and absence in the selected scan.
Thus neither entry relocation nor an available selected occurrence is lost. -/
theorem concrete_opposite_lookup_refuses_without_admission
    (rows : Rows) (scope : Scope) (selection : Selection)
    (original entry : Nat) (contract : Contract) (event : Event) (arm : Arm) (schema : Nat)
    (ordered : scope.ordered)
    (programKey : selection.program = scope.program)
    (scopeKey : selection.scope = scope.id)
    (resolverKey : scope.resolver = some selection.resolver)
    (decoded : decodeArm selection.arm = some arm)
    (wire : contract.payload = .wire schema)
    (opposite : scope.contains arm.opposite original = true)
    (exact : exactRow rows original contract = true)
    (entryAt : scope.entry arm = some entry)
    (metadata : metadataAt rows entry = some event)
    (different : event.label ≠ contract.label)
    (noSelected : ∀ index ∈ scope.indices arm, eligibleRow rows index contract = false) :
    oldSelected rows scope selection.arm original contract =
      .error (.labelMismatch event.label contract.label) ∧
    newSelected rows scope selection original contract = .error .unavailable := by
  have notOriginal := opposite_ranges_disjoint scope arm original opposite
  have entryRow := metadata_preserves_exact_row rows entry event metadata
  have notEntry : exactRow rows entry contract = false := by
    simp [exactRow, entryRow, eventMatches, different]
  have scan := (arm_search_none_exact rows scope arm contract).mpr noSelected
  have previous : oldSelected rows scope selection.arm original contract =
      .error (.labelMismatch event.label contract.label) := by
    simp [oldSelected, decoded, notOriginal, entryAt, metadata, notEntry, scan, different]
  have inactive : inactiveExact rows scope selection original contract = true := by
    simp [inactiveExact, ordered, programKey, scopeKey, resolverKey, wire, decoded, opposite, exact]
  refine ⟨previous, ?_⟩
  simp [newSelected, previous, inactive, refineLabelMismatch]

structure Borrow where
  view : Nat
  whole : Bool
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- Another matching row elsewhere cannot establish this original candidate's
actual borrow authority. The region uses source effects, not local row IDs. -/
def Borrow.permitsOriginal (borrow : Borrow) (rows : Rows)
    (original : Nat) (contract : Contract) : Bool :=
  decide (borrow.view = contract.role) &&
  (rowAt rows original).any (fun event =>
    decide (event.role = borrow.view) &&
      (borrow.whole || decide (borrow.start ≤ event.effect ∧ event.effect < borrow.stop)))

structure PublicInput where
  phase : PublicOperationPhase
  borrow : Borrow
  sessionFault : Option Nat
  /-- Existing fragment/phase error, obtained before dynamic resolution. -/
  boundaryError : Option Error
  /-- Observed result; explicit rejection is never replaced by a chosen arm. -/
  resolver : Except Error Selection
  /-- Existing BranchSend/other phase result, kept verbatim. Its offered-choice
  validation is outside this selected-controller classifier. -/
  otherPhase : Result

def publicPreview (refined : Bool) (input : PublicInput) (rows : Rows)
    (scope : Scope) (original : Nat) (contract : Contract) : Result :=
  match input.sessionFault with
  | some kind => .error (.sessionFault kind)
  | none =>
    if input.phase ≠ .send then input.otherPhase
    else match input.boundaryError with
    | some error => .error error
    | none => match input.resolver with
      | .error error => .error error
      | .ok selection =>
        let previous := oldSelected rows scope selection.arm original contract
        if refined && input.borrow.permitsOriginal rows original contract then
          refineLabelMismatch (inactiveExact rows scope selection original contract) previous
        else previous

theorem public_admitted_index_is_exact (input : PublicInput) (rows : Rows)
    (scope : Scope) (original index : Nat) (contract : Contract) :
    publicPreview true input rows scope original contract = .ok index ↔
      publicPreview false input rows scope original contract = .ok index := by
  unfold publicPreview
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split
          · exact refine_success_exact _ _ _
          · rfl

theorem another_public_phase_is_unchanged (input : PublicInput) (rows : Rows)
    (scope : Scope) (original : Nat) (contract : Contract)
    (other : input.phase ≠ .send) :
    publicPreview true input rows scope original contract =
      publicPreview false input rows scope original contract := by
  simp [publicPreview, other]

theorem branch_send_is_unchanged (input : PublicInput) (rows : Rows)
    (scope : Scope) (original : Nat) (contract : Contract)
    (branch : input.phase = .branchSend) :
    publicPreview true input rows scope original contract =
      publicPreview false input rows scope original contract := by
  apply another_public_phase_is_unchanged
  simp [branch]

theorem refused_original_borrow_is_unchanged (input : PublicInput) (rows : Rows)
    (scope : Scope) (original : Nat) (contract : Contract)
    (outside : input.borrow.permitsOriginal rows original contract = false) :
    publicPreview true input rows scope original contract =
      publicPreview false input rows scope original contract := by
  simp [publicPreview, outside]

theorem explicit_resolver_reject_is_unchanged (input : PublicInput) (rows : Rows)
    (scope : Scope) (original resolver : Nat) (contract : Contract)
    (reject : input.resolver = .error (.resolverReject resolver)) :
    publicPreview true input rows scope original contract =
      publicPreview false input rows scope original contract := by
  simp [publicPreview, reject]

theorem existing_boundary_error_is_unchanged (input : PublicInput) (rows : Rows)
    (scope : Scope) (original : Nat) (contract : Contract) (error : Error)
    (boundary : input.boundaryError = some error) :
    publicPreview true input rows scope original contract =
      publicPreview false input rows scope original contract := by
  simp [publicPreview, boundary]

theorem existing_session_fault_wins (refined : Bool) (input : PublicInput) (rows : Rows)
    (scope : Scope) (original kind : Nat) (contract : Contract)
    (fault : input.sessionFault = some kind) :
    publicPreview refined input rows scope original contract = .error (.sessionFault kind) := by
  simp [publicPreview, fault]

/-- A call-site ordering model only. The post-admission continuation is an
arbitrary function and is not the implementation of encoding or transport. -/
def afterAdmission (result : Result) (continuation : Nat → List Nat) : List Nat :=
  match result with
  | .ok index => continuation index
  | .error _ => []

theorem unavailable_has_no_postadmission_continuation (continuation : Nat → List Nat) :
    afterAdmission (.error .unavailable) continuation = [] := by
  rfl

theorem preserved_success_runs_identical_continuation (inactive : Bool) (index : Nat)
    (continuation : Nat → List Nat) :
    afterAdmission (refineLabelMismatch inactive (.ok index)) continuation =
      afterAdmission (.ok index) continuation := by
  rfl

/-- Reuse the canonical phase and finish edge. This says nothing about effects
inside a resolver callback or its success audit. -/
theorem ordinary_send_finish_returns_idle :
    transitionPublicOperation .send .finishSend = ⟨.held, .idle⟩ := by
  rfl

def exampleEvent (label : Nat) (schema : Nat := 7) : Event :=
  ⟨14, label, .wire schema, .send, some 0, 0, false⟩

def exampleRows : Rows := [some (exampleEvent 105), some (exampleEvent 240)]
def exampleScope : Scope := ⟨1, 44, some 9, 0, 1, 2, some 0, some 1⟩
def exampleSelection : Selection := ⟨1, 44, 9, 1⟩
def exampleBorrow : Borrow := ⟨14, true, 0, 2⟩
def exampleInput : PublicInput :=
  ⟨.send, exampleBorrow, none, none, .ok exampleSelection, .error .invariant⟩

theorem observed_shape_old_label_mismatch :
    publicPreview false exampleInput exampleRows exampleScope 0 ⟨14, 105, .wire 7⟩ =
      .error (.labelMismatch 240 105) := by
  rfl

theorem observed_shape_new_unavailable :
    publicPreview true exampleInput exampleRows exampleScope 0 ⟨14, 105, .wire 7⟩ =
      .error .unavailable := by
  rfl

theorem unchanged_snapshot_still_admits_selected_exit :
    publicPreview true exampleInput exampleRows exampleScope 1 ⟨14, 240, .wire 7⟩ =
      .ok 1 := by
  rfl

theorem an_unknown_label_remains_terminal :
    publicPreview true exampleInput exampleRows exampleScope 0 ⟨14, 106, .wire 7⟩ =
      .error (.labelMismatch 240 106) := by
  rfl

theorem an_unknown_schema_remains_terminal :
    publicPreview true exampleInput exampleRows exampleScope 0 ⟨14, 240, .wire 999⟩ =
      .error (.payloadMismatch (.wire 7) (.wire 999)) := by
  rfl

theorem same_label_opposite_schema_is_intentionally_terminal :
    newSelected [some (exampleEvent 55 1), some (exampleEvent 55 2)]
      exampleScope exampleSelection 0 ⟨14, 55, .wire 1⟩ =
      .error (.payloadMismatch (.wire 2) (.wire 1)) := by
  rfl

end Hibana.InactiveResolverArm
