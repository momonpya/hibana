import Std

set_option autoImplicit false

/-!
Candidate 233: check adjacent strict receipts for actual verification status.
Canonical adoption and runtime performance remain separate obligations.

This is a source-correspondence model of the *existing* immutable
CompiledProgramRef getters. It does not change constructor validation.
The constructor's relevant count and span checks are made explicit; all
remaining unchanged checks are represented by the same gate on both sides.
They may reject any byte contents. The field equations below hold for every
byte value, so no unchecked byte-validity oracle is needed.

Fault.invariant models the existing invariant-failure outcome, not stack
traces, panic messages, unwind hooks, machine instructions or elapsed time.
The callback model records external callback order and state. It deliberately
does not equate internal immutable-byte-read traces, whose omission is the
proposed optimization.
-/
namespace Hibana.NullableFieldProjection

inductive Fault where
  | invariant
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Except Fault α

def mapResult {α β : Type} (f : α → β) : Result α → Result β
  | .error error => .error error
  | .ok value => .ok (f value)

inductive Payload where
  | wire (schema : UInt32)
  | endpoint (role : UInt8)
  deriving DecidableEq, Repr

inductive Origin where
  | user
  | session
  deriving DecidableEq, Repr

structure Atom where
  fromRole : UInt8
  toRole : UInt8
  label : UInt8
  payload : Payload
  origin : Origin
  lane : UInt8
  deriving DecidableEq, Repr

/-- Byte addresses are total in the notation only. The span theorem below
proves that each of the nine accessed addresses is in the checked array. -/
abbrev Bytes := Nat → UInt8

structure Image where
  atomCount : Nat
  byteCount : Nat
  bytes : Bytes

def stride : Nat := 9
def descriptorCapacity : Nat := 65535
def compactCapacity : Nat := 65535
def maxAtoms : Nat := descriptorCapacity / stride

/-- Projection of ProgramImageColumns::try_new and the complete atom span.
The actual constructor also checks all payloads, role bounds, scope/index,
resolver and actor columns. That unchanged conjunction remains a gate. -/
def acceptedImage (image : Image) (remainingChecks : Bool) : Bool :=
  decide (image.atomCount ≤ maxAtoms) &&
    (decide (image.atomCount * stride ≤ image.byteCount) && remainingChecks)

theorem accepted_image_count_and_span
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) :
    image.atomCount ≤ maxAtoms ∧
      image.atomCount * stride ≤ image.byteCount ∧ remainingChecks = true := by
  have parts :
      decide (image.atomCount ≤ maxAtoms) = true ∧
        decide (image.atomCount * stride ≤ image.byteCount) = true ∧
        remainingChecks = true := by
    simpa only [acceptedImage, Bool.and_eq_true] using accepted
  exact ⟨of_decide_eq_true parts.1, of_decide_eq_true parts.2.1, parts.2.2⟩

theorem actual_column_bound_is_below_compact_capacity :
    maxAtoms < compactCapacity := by
  decide

theorem accepted_image_count_is_below_compact_capacity
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) :
    image.atomCount < compactCapacity := by
  exact Nat.lt_of_le_of_lt
    (accepted_image_count_and_span image remainingChecks accepted).1
    actual_column_bound_is_below_compact_capacity

theorem every_selected_field_is_inside_checked_span
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (event field : Nat) (eventIn : event < image.atomCount)
    (fieldIn : field < stride) :
    event * stride + field < image.byteCount := by
  have span := (accepted_image_count_and_span image remainingChecks accepted).2.1
  change event * 9 + field < image.byteCount
  change field < 9 at fieldIn
  change image.atomCount * 9 ≤ image.byteCount at span
  omega

theorem selected_address_fits_the_original_compact_byte_domain
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (event field : Nat) (eventIn : event < image.atomCount)
    (fieldIn : field < stride) :
    event * stride + field < descriptorCapacity := by
  have bound := (accepted_image_count_and_span image remainingChecks accepted).1
  change image.atomCount ≤ 7281 at bound
  change field < 9 at fieldIn
  change event * 9 + field < 65535
  omega

/-- The same low-endian four bytes as u32::from_le_bytes([3,4,5,6]).
The proposed getters do not reconstruct this unused Wire value. -/
def wireWord (bytes : Bytes) («at» : Nat) : UInt32 :=
  UInt32.ofNat
    ((bytes («at» + 3)).toNat +
      (bytes («at» + 4)).toNat * 256 +
      (bytes («at» + 5)).toNat * 65536 +
      (bytes («at» + 6)).toNat * 16777216)

/-- EventPayload::OWNED_FLAG = 1 << 1 = 2, with the actual UInt8 operation. -/
def isWire (bytes : Bytes) («at» : Nat) : Bool :=
  ((bytes («at» + 7)) &&& (2 : UInt8)) == 0

def fullAtomAt (bytes : Bytes) («at» : Nat) : Atom := {
  fromRole := bytes «at»
  toRole := bytes («at» + 1)
  label := bytes («at» + 2)
  payload :=
    if isWire bytes «at» then .wire (wireWord bytes «at»)
    else .endpoint (bytes («at» + 3))
  origin :=
    if ((bytes («at» + 7)) &&& (1 : UInt8)) == 0 then .user else .session
  lane := bytes («at» + 8)
}

/-- Existing CompiledProgramRef::event_endpoint field reads. -/
def endpointAt (bytes : Bytes) («at» : Nat) : Option UInt8 :=
  if isWire bytes «at» then none else some (bytes («at» + 3))

/-- Existing CompiledProgramRef::event_roles field reads. -/
def rolesAt (bytes : Bytes) («at» : Nat) : UInt8 × UInt8 :=
  (bytes «at», bytes («at» + 1))

def endpointOf : Payload → Option UInt8
  | .wire _ => none
  | .endpoint role => some role

theorem literal_owned_flag_is_two : ((1 : UInt8) <<< 1) = 2 := by
  decide

theorem full_atom_endpoint_projection_uses_exactly_the_same_bytes
    (bytes : Bytes) («at» : Nat) :
    endpointOf (fullAtomAt bytes «at»).payload = endpointAt bytes «at» := by
  cases wire : isWire bytes «at» <;>
    simp [fullAtomAt, endpointOf, endpointAt, wire]

theorem full_atom_roles_projection_uses_exactly_the_same_bytes
    (bytes : Bytes) («at» : Nat) :
    ((fullAtomAt bytes «at»).fromRole, (fullAtomAt bytes «at»).toRole) =
      rolesAt bytes «at» := by
  rfl

/-- Actual old atom_at: the compact identity check precedes the row-count
check. A missing row is None here, but event_atom_at converts it to a fault. -/
def atomAt (image : Image) (event : Nat) : Result (Option Atom) :=
  if event ≥ compactCapacity then .error .invariant
  else if event ≥ image.atomCount then .ok none
  else .ok (some (fullAtomAt image.bytes (event * stride)))

def fullEvent (image : Image) (event : Nat) : Result Atom :=
  match atomAt image event with
  | .error error => .error error
  | .ok none => .error .invariant
  | .ok (some atom) => .ok atom

/-- event_offset checks the same image's count and returns event * 9.
Every existing projected getter uses this unchanged checked offset. -/
def checkedField {α : Type} (image : Image) (event : Nat)
    (readAt : Nat → α) : Result α :=
  if event ≥ image.atomCount then .error .invariant
  else .ok (readAt (event * stride))

theorem projected_query_preserves_result_and_invariant_domain
    {α : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (event : Nat) (project : Atom → α) (readAt : Nat → α)
    (sameFields : ∀ «at», project (fullAtomAt image.bytes «at») = readAt «at») :
    mapResult project (fullEvent image event) = checkedField image event readAt := by
  have countBound := accepted_image_count_is_below_compact_capacity
    image remainingChecks accepted
  by_cases outsideCompact : event ≥ compactCapacity
  · have outsideRows : event ≥ image.atomCount := by omega
    simp [fullEvent, atomAt, mapResult, checkedField, outsideCompact, outsideRows]
  · by_cases outsideRows : event ≥ image.atomCount
    · simp [fullEvent, atomAt, mapResult, checkedField, outsideCompact, outsideRows]
    · simp [fullEvent, atomAt, mapResult, checkedField, outsideCompact, outsideRows,
        sameFields]

def oldEndpoint (image : Image) (event : Nat) : Result (Option UInt8) :=
  mapResult (fun atom => endpointOf atom.payload) (fullEvent image event)

def newEndpoint (image : Image) (event : Nat) : Result (Option UInt8) :=
  checkedField image event (endpointAt image.bytes)

def oldRoles (image : Image) (event : Nat) : Result (UInt8 × UInt8) :=
  mapResult (fun atom => (atom.fromRole, atom.toRole)) (fullEvent image event)

def newRoles (image : Image) (event : Nat) : Result (UInt8 × UInt8) :=
  checkedField image event (rolesAt image.bytes)

theorem existing_endpoint_getter_is_exact
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat) :
    oldEndpoint image event = newEndpoint image event := by
  exact projected_query_preserves_result_and_invariant_domain
    image remainingChecks accepted event (fun atom => endpointOf atom.payload)
    (endpointAt image.bytes)
    (full_atom_endpoint_projection_uses_exactly_the_same_bytes image.bytes)

theorem existing_roles_getter_is_exact
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat) :
    oldRoles image event = newRoles image event := by
  exact projected_query_preserves_result_and_invariant_domain
    image remainingChecks accepted event (fun atom => (atom.fromRole, atom.toRole))
    (rolesAt image.bytes)
    (full_atom_roles_projection_uses_exactly_the_same_bytes image.bytes)

theorem old_atom_none_is_still_an_event_query_fault
    (image : Image) (event : Nat)
    (outsideRows : event ≥ image.atomCount)
    (insideCompact : event < compactCapacity) :
    atomAt image event = .ok none ∧ fullEvent image event = .error .invariant := by
  have notOutside : ¬ event ≥ compactCapacity := by omega
  simp [atomAt, fullEvent, outsideRows, notOutside]

theorem every_out_of_range_endpoint_and_role_query_still_faults
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat)
    (outsideRows : event ≥ image.atomCount) :
    oldEndpoint image event = .error .invariant ∧
      newEndpoint image event = .error .invariant ∧
      oldRoles image event = .error .invariant ∧
      newRoles image event = .error .invariant := by
  rw [existing_endpoint_getter_is_exact image remainingChecks accepted,
    existing_roles_getter_is_exact image remainingChecks accepted]
  simp [newEndpoint, newRoles, checkedField, outsideRows]

theorem a_valid_wire_returns_none_not_a_missing_row
    (image : Image) (event : Nat) (insideRows : event < image.atomCount)
    (wire : isWire image.bytes (event * stride) = true) :
    newEndpoint image event = .ok none := by
  have notOutside : ¬ event ≥ image.atomCount := by omega
  simp [newEndpoint, checkedField, endpointAt, notOutside, wire]

theorem a_valid_endpoint_returns_the_same_role_byte
    (image : Image) (event : Nat) (insideRows : event < image.atomCount)
    (owned : isWire image.bytes (event * stride) = false) :
    newEndpoint image event = .ok (some (image.bytes (event * stride + 3))) := by
  have notOutside : ¬ event ≥ image.atomCount := by omega
  simp [newEndpoint, checkedField, endpointAt, notOutside, owned]

theorem endpoint_enum_equality_is_option_equality (payload : Payload) (role : UInt8) :
    decide (payload = .endpoint role) =
      decide (endpointOf payload = some role) := by
  cases payload <;> simp [endpointOf]

theorem endpoint_equality_map_commutes (result : Result Atom) (role : UInt8) :
    mapResult (fun atom => decide (atom.payload = .endpoint role)) result =
      mapResult (fun selected => decide (selected = some role))
        (mapResult (fun atom => endpointOf atom.payload) result) := by
  cases result with
  | error error => rfl
  | ok atom =>
      simp only [mapResult]
      exact congrArg (fun value => (Except.ok value : Result Bool))
        (endpoint_enum_equality_is_option_equality atom.payload role)

def oldEndpointEquals (image : Image) (event : Nat) (role : UInt8) : Result Bool :=
  mapResult (fun atom => decide (atom.payload = .endpoint role)) (fullEvent image event)

def newEndpointEquals (image : Image) (event : Nat) (role : UInt8) : Result Bool :=
  mapResult (fun selected => decide (selected = some role)) (newEndpoint image event)

def oldEndpointNotEquals (image : Image) (event : Nat) (role : UInt8) : Result Bool :=
  mapResult Bool.not (oldEndpointEquals image event role)

def newEndpointNotEquals (image : Image) (event : Nat) (role : UInt8) : Result Bool :=
  mapResult Bool.not (newEndpointEquals image event role)

theorem endpoint_comparison_preserves_wire_and_endpoint_cases
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat) (role : UInt8) :
    oldEndpointEquals image event role = newEndpointEquals image event role := by
  calc
    oldEndpointEquals image event role =
        mapResult (fun selected => decide (selected = some role)) (oldEndpoint image event) :=
      endpoint_equality_map_commutes (fullEvent image event) role
    _ = newEndpointEquals image event role := by
      rw [existing_endpoint_getter_is_exact image remainingChecks accepted]
      rfl

theorem endpoint_inequality_preserves_wire_and_endpoint_cases
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat) (role : UInt8) :
    oldEndpointNotEquals image event role = newEndpointNotEquals image event role := by
  unfold oldEndpointNotEquals newEndpointNotEquals
  rw [endpoint_comparison_preserves_wire_and_endpoint_cases image remainingChecks accepted]

def oldFrom (image : Image) (event : Nat) : Result UInt8 :=
  mapResult (fun atom => atom.fromRole) (fullEvent image event)

def newFrom (image : Image) (event : Nat) : Result UInt8 :=
  mapResult Prod.fst (newRoles image event)

theorem roles_first_projection_commutes (result : Result Atom) :
    mapResult (fun atom => atom.fromRole) result =
      mapResult Prod.fst (mapResult (fun atom => (atom.fromRole, atom.toRole)) result) := by
  cases result <;> rfl

theorem role_only_reads_preserve_the_exact_role
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat) :
    oldFrom image event = newFrom image event := by
  calc
    oldFrom image event = mapResult Prod.fst (oldRoles image event) :=
      roles_first_projection_commutes (fullEvent image event)
    _ = newFrom image event := by
      rw [existing_roles_getter_is_exact image remainingChecks accepted]
      rfl

def chooseLogicalRole (receive : Bool) (roles : UInt8 × UInt8) : UInt8 :=
  if receive then roles.2 else roles.1

def oldLogicalRole (image : Image) (event : Nat) (receive : Bool) : Result UInt8 :=
  mapResult (fun atom => if receive then atom.toRole else atom.fromRole) (fullEvent image event)

def newLogicalRole (image : Image) (event : Nat) (receive : Bool) : Result UInt8 :=
  mapResult (chooseLogicalRole receive) (newRoles image event)

theorem direction_role_projection_commutes (result : Result Atom) (receive : Bool) :
    mapResult (fun atom => if receive then atom.toRole else atom.fromRole) result =
      mapResult (chooseLogicalRole receive)
        (mapResult (fun atom => (atom.fromRole, atom.toRole)) result) := by
  cases result <;> rfl

theorem logical_role_at_preserves_receive_and_other_direction
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (event : Nat) (receive : Bool) :
    oldLogicalRole image event receive = newLogicalRole image event receive := by
  calc
    oldLogicalRole image event receive =
        mapResult (chooseLogicalRole receive) (oldRoles image event) :=
      direction_role_projection_commutes (fullEvent image event) receive
    _ = newLogicalRole image event receive := by
      rw [existing_roles_getter_is_exact image remainingChecks accepted]
      rfl

/-- operation_at(idx)? remains before the field getter. A missing local
operation returns None and does not ask for a global event atom. -/
def oldLogicalOperation (image : Image) (operation : Option (Nat × Bool)) :
    Result (Option UInt8) :=
  match operation with
  | none => .ok none
  | some (event, receive) => mapResult some (oldLogicalRole image event receive)

def newLogicalOperation (image : Image) (operation : Option (Nat × Bool)) :
    Result (Option UInt8) :=
  match operation with
  | none => .ok none
  | some (event, receive) => mapResult some (newLogicalRole image event receive)

theorem a_missing_operation_preserves_none_without_a_field_query (image : Image) :
    oldLogicalOperation image none = .ok none ∧
      newLogicalOperation image none = .ok none := by
  exact ⟨rfl, rfl⟩

theorem logical_role_at_keeps_the_whole_optional_result
    (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (operation : Option (Nat × Bool)) :
    oldLogicalOperation image operation = newLogicalOperation image operation := by
  cases operation with
  | none => rfl
  | some pair =>
      rcases pair with ⟨event, receive⟩
      simp only [oldLogicalOperation, newLogicalOperation]
      rw [logical_role_at_preserves_receive_and_other_direction
        image remainingChecks accepted]

/-- Constructor rejection is before either getter. Nothing turns this small
projection of its checks into a replacement for the actual constructor. -/
def constructThenQuery {α : Type} (image : Image) (remainingChecks : Bool)
    (query : Image → Result α) : Result α :=
  if acceptedImage image remainingChecks then query image else .error .invariant

theorem constructor_and_endpoint_query_preserve_refusal_and_result
    (image : Image) (remainingChecks : Bool) (event : Nat) :
    constructThenQuery image remainingChecks (fun source => oldEndpoint source event) =
      constructThenQuery image remainingChecks (fun source => newEndpoint source event) := by
  cases accepted : acceptedImage image remainingChecks with
  | false => simp [constructThenQuery, accepted]
  | true =>
      simpa [constructThenQuery, accepted] using
        existing_endpoint_getter_is_exact image remainingChecks accepted event

theorem constructor_and_roles_query_preserve_refusal_and_result
    (image : Image) (remainingChecks : Bool) (event : Nat) :
    constructThenQuery image remainingChecks (fun source => oldRoles source event) =
      constructThenQuery image remainingChecks (fun source => newRoles source event) := by
  cases accepted : acceptedImage image remainingChecks with
  | false => simp [constructThenQuery, accepted]
  | true =>
      simpa [constructThenQuery, accepted] using
        existing_roles_getter_is_exact image remainingChecks accepted event

/-! Callback and early-stop contexts. A callback can change arbitrary state
and emit an arbitrary ordered trace. An invariant result stops the chain.
The immutable field read itself has no callback, trace or state write. -/

abbrev Action (State Trace α : Type) := State → Result α × State × List Trace

def pureRead {State Trace α : Type} (result : Result α) : Action State Trace α :=
  fun state => (result, state, [])

def bindAction {State Trace α β : Type} (action : Action State Trace α)
    (next : α → Action State Trace β) : Action State Trace β :=
  fun state =>
    let (result, after, trace) := action state
    match result with
    | .error error => (.error error, after, trace)
    | .ok value =>
        let (output, finish, laterTrace) := next value after
        (output, finish, trace ++ laterTrace)

def guardedRead {State Trace α β : Type} (guard : Action State Trace Bool)
    (query : Result α) (next : α → Action State Trace β)
    (skipped : Action State Trace β) : Action State Trace β :=
  bindAction guard fun proceed =>
    if proceed then bindAction (pureRead query) next else skipped

theorem an_equal_pure_read_keeps_callback_state_and_order
    {State Trace α β : Type} (guard : Action State Trace Bool)
    (oldQuery newQuery : Result α) (same : oldQuery = newQuery)
    (next : α → Action State Trace β) (skipped : Action State Trace β) :
    guardedRead guard oldQuery next skipped =
      guardedRead guard newQuery next skipped := by
  rw [same]

theorem endpoint_extraction_keeps_short_circuit_and_callback_order
    {State Trace β : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat)
    (guard : Action State Trace Bool) (next : Option UInt8 → Action State Trace β)
    (skipped : Action State Trace β) :
    guardedRead guard (oldEndpoint image event) next skipped =
      guardedRead guard (newEndpoint image event) next skipped := by
  exact an_equal_pure_read_keeps_callback_state_and_order guard _ _
    (existing_endpoint_getter_is_exact image remainingChecks accepted event) next skipped

theorem endpoint_comparison_keeps_short_circuit_and_callback_order
    {State Trace β : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true) (event : Nat) (role : UInt8)
    (guard : Action State Trace Bool) (next : Bool → Action State Trace β)
    (skipped : Action State Trace β) :
    guardedRead guard (oldEndpointEquals image event role) next skipped =
      guardedRead guard (newEndpointEquals image event role) next skipped := by
  exact an_equal_pure_read_keeps_callback_state_and_order guard _ _
    (endpoint_comparison_preserves_wire_and_endpoint_cases
      image remainingChecks accepted event role) next skipped

/-- A finite scan stops on its first Some result, preserving the original
item order. This can represent an any/all decision, a loop break/return,
or continuing after an Endpoint extraction returns None. -/
def finiteScan {State Trace α : Type}
    (visit : Nat → Action State Trace (Option α)) :
    List Nat → Action State Trace (Option α)
  | [] => pureRead (.ok none)
  | event :: rest =>
      bindAction (visit event) fun result =>
        match result with
        | some value => pureRead (.ok (some value))
        | none => finiteScan visit rest

theorem finite_scan_preserves_all_callback_order_and_early_stops
    {State Trace α : Type}
    (oldVisit newVisit : Nat → Action State Trace (Option α))
    (same : ∀ event, oldVisit event = newVisit event) (events : List Nat) :
    finiteScan oldVisit events = finiteScan newVisit events := by
  have equal : oldVisit = newVisit := funext same
  rw [equal]

/-- The consumer is held unchanged. In particular, the Rust proposal does
not reorder a pre-query predicate, a subsequent callback, or source ordinals. -/
theorem all_endpoint_query_consumers_preserve_their_exact_result
    {α : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (consume : (Nat → Result (Option UInt8)) → α) :
    consume (oldEndpoint image) = consume (newEndpoint image) := by
  have queries : oldEndpoint image = newEndpoint image := by
    funext event
    exact existing_endpoint_getter_is_exact image remainingChecks accepted event
  rw [queries]

theorem all_role_query_consumers_preserve_their_exact_result
    {α : Type} (image : Image) (remainingChecks : Bool)
    (accepted : acceptedImage image remainingChecks = true)
    (consume : (Nat → Result UInt8) → α) :
    consume (oldFrom image) = consume (newFrom image) := by
  have queries : oldFrom image = newFrom image := by
    funext event
    exact role_only_reads_preserve_the_exact_role image remainingChecks accepted event
  rw [queries]

/-- These count explicit byte_at invocations in the Rust expressions only.
They make no claim about actual emitted loads or sampled/execution time. -/
def fullFieldReadOffsets (wire : Bool) : List Nat :=
  [7, 0, 1, 2] ++ (if wire then [3, 4, 5, 6] else [3]) ++ [8]

def endpointFieldReadOffsets (wire : Bool) : List Nat :=
  [7] ++ (if wire then [] else [3])

theorem source_field_read_counts (wire : Bool) :
    (fullFieldReadOffsets wire).length = (if wire then 9 else 6) ∧
      (endpointFieldReadOffsets wire).length = (if wire then 1 else 2) := by
  cases wire <;> decide

#print axioms accepted_image_count_and_span
#print axioms accepted_image_count_is_below_compact_capacity
#print axioms every_selected_field_is_inside_checked_span
#print axioms selected_address_fits_the_original_compact_byte_domain
#print axioms projected_query_preserves_result_and_invariant_domain
#print axioms existing_endpoint_getter_is_exact
#print axioms existing_roles_getter_is_exact
#print axioms every_out_of_range_endpoint_and_role_query_still_faults
#print axioms endpoint_comparison_preserves_wire_and_endpoint_cases
#print axioms endpoint_inequality_preserves_wire_and_endpoint_cases
#print axioms role_only_reads_preserve_the_exact_role
#print axioms logical_role_at_preserves_receive_and_other_direction
#print axioms logical_role_at_keeps_the_whole_optional_result
#print axioms constructor_and_endpoint_query_preserve_refusal_and_result
#print axioms constructor_and_roles_query_preserve_refusal_and_result
#print axioms endpoint_extraction_keeps_short_circuit_and_callback_order
#print axioms endpoint_comparison_keeps_short_circuit_and_callback_order
#print axioms finite_scan_preserves_all_callback_order_and_early_stops
#print axioms all_endpoint_query_consumers_preserve_their_exact_result
#print axioms all_role_query_consumers_preserve_their_exact_result
#print axioms source_field_read_counts

end Hibana.NullableFieldProjection
