import Hibana.MarkerQueryHoist

set_option autoImplicit false

/-!
One immutable source Roll getter: preserve its indexed row, raw minimum bit,
out-of-range result and missing-index fault while filtering raw tag/kind
before decoding. The original compact constructor still validates every raw
scope, including markers that the new getter skips. No universal uniqueness,
non-sentinel interval, local projection, cache, or ownership premise is used.

The column model keeps the original checked u16 range and five-byte stride.
Only the owned grammar's repeated header base calculation is shared locally.
The cost claims count scope-decoder calls, not CPU time or all instructions.
-/
namespace Hibana.SourceRollGetterPrefilter

open MarkerQueryHoist

theorem decoded_scope_has_supported_kind (raw : UInt16) (scope : ScopeId)
    (decoded : decodeScope raw = some scope) :
    raw.toNat = 65535 ∨ packedKind raw ≤ 2 := by
  unfold decodeScope at decoded
  split at decoded
  · exact Or.inl ‹raw.toNat = 65535›
  · split at decoded
    · cases decoded
    · split at decoded
      · exact Or.inr ‹packedKind raw ≤ 2›
      · cases decoded

theorem raw_kind_projection_is_the_literal_u16_operation (raw : UInt16) :
    (((raw >>> (13 : UInt16)) &&& (3 : UInt16)).toNat) = packedKind raw := by
  simp [packedKind]

theorem decoded_roll_gate_is_exact_raw_kind (raw : UInt16) (scope : ScopeId)
    (decoded : decodeScope raw = some scope) :
    rollGate scope = .ok (packedKind raw == 1) := by
  have same := decoded_scope_keeps_full_raw raw scope decoded
  have domain := decoded_scope_has_supported_kind raw scope decoded
  by_cases absent : raw.toNat = 65535
  · simp only [rollGate, same, packedKind, absent, ↓reduceIte] <;> rfl
  · have bounded : packedKind raw ≤ 2 := domain.resolve_left absent
    have kinds : packedKind raw = 0 ∨ packedKind raw = 1 ∨ packedKind raw = 2 := by
      omega
    rcases kinds with zero | one | two
    · simp only [rollGate, same, absent, zero, ↓reduceIte] <;> rfl
    · simp only [rollGate, same, absent, one, ↓reduceIte] <;> rfl
    · simp only [rollGate, same, absent, two, ↓reduceIte] <;> rfl

structure SelectedRoll where
  scope : ScopeId
  first : Nat
  stop : Nat
  allowsEmpty : Bool
  deriving DecidableEq, Repr

/-- The same unmodified source_scope_bounds query, including its missing
result. The unused split remains present in the index response. -/
abbrev Bounds := ScopeId → Option (Nat × Nat × Nat)

def selectedResult (bounds : Bounds) (scope : ScopeId) (tag : UInt8) :
    Result (Option SelectedRoll) :=
  match bounds scope with
  | none => .error .invariant
  | some (first, _, stop) => .ok (some ⟨scope, first, stop, nullableBit tag⟩)

def decodedRow (bounds : Bounds) (marker : RawMarker) : Result (Option SelectedRoll) :=
  match decodeScope marker.rawScope with
  | none => .error .invariant
  | some scope =>
      match rollGate scope with
      | .error error => .error error
      | .ok isRoll =>
          if isRoll && enterBit marker.tag then selectedResult bounds scope marker.tag
          else .ok none

def prefilteredRow (bounds : Bounds) (marker : RawMarker) : Result (Option SelectedRoll) :=
  if enterBit marker.tag then
    if packedKind marker.rawScope == 1 then
      match decodeScope marker.rawScope with
      | none => .error .invariant
      | some scope => selectedResult bounds scope marker.tag
    else .ok none
  else .ok none

theorem every_valid_marker_keeps_its_exact_getter_result
    (bounds : Bounds) (marker : RawMarker) (scope : ScopeId)
    (decoded : decodeScope marker.rawScope = some scope) :
    decodedRow bounds marker = prefilteredRow bounds marker := by
  have gate := decoded_roll_gate_is_exact_raw_kind marker.rawScope scope decoded
  cases enter : enterBit marker.tag <;>
    cases kind : (packedKind marker.rawScope == 1) <;>
    simp [decodedRow, prefilteredRow, decoded, gate, enter, kind]

def decodedGetter (bounds : Bounds) (markers : List RawMarker) (row : Nat) :
    Result (Option SelectedRoll) :=
  match markers[row]? with
  | none => .ok none
  | some marker => decodedRow bounds marker

def prefilteredGetter (bounds : Bounds) (markers : List RawMarker) (row : Nat) :
    Result (Option SelectedRoll) :=
  match markers[row]? with
  | none => .ok none
  | some marker => prefilteredRow bounds marker

theorem complete_getter_keeps_the_exact_result
    (bounds : Bounds) (markers : List RawMarker) (row : Nat)
    (valid : ScopesValid markers) :
    decodedGetter bounds markers row = prefilteredGetter bounds markers row := by
  cases found : markers[row]? with
  | none => simp [decodedGetter, prefilteredGetter, found]
  | some marker =>
      obtain ⟨scope, decoded⟩ := valid marker (List.mem_of_getElem? found)
      simpa only [decodedGetter, prefilteredGetter, found] using
        every_valid_marker_keeps_its_exact_getter_result bounds marker scope decoded

theorem an_out_of_range_marker_still_returns_none
    (bounds : Bounds) (markers : List RawMarker) (row : Nat)
    (outside : markers.length ≤ row) :
    decodedGetter bounds markers row = .ok none ∧
      prefilteredGetter bounds markers row = .ok none := by
  have absent : markers[row]? = none := List.getElem?_eq_none outside
  simp [decodedGetter, prefilteredGetter, absent]

theorem an_absent_scope_still_returns_none
    (bounds : Bounds) (position : UInt16) (tag : UInt8) :
    decodedRow bounds ⟨position, 65535, tag⟩ = .ok none ∧
      prefilteredRow bounds ⟨position, 65535, tag⟩ = .ok none := by
  simp [decodedRow, prefilteredRow, decodeScope, rollGate, packedKind]

theorem a_non_enter_does_not_decode_or_query_bounds
    (bounds : Bounds) (marker : RawMarker) (notEnter : enterBit marker.tag = false) :
    prefilteredRow bounds marker = .ok none := by
  simp [prefilteredRow, notEnter]

theorem a_non_roll_does_not_decode_or_query_bounds
    (bounds : Bounds) (marker : RawMarker)
    (notRoll : (packedKind marker.rawScope == 1) = false) :
    prefilteredRow bounds marker = .ok none := by
  cases enter : enterBit marker.tag <;> simp [prefilteredRow, notRoll, enter]

theorem a_selected_missing_index_keeps_the_invariant_fault
    (bounds : Bounds) (marker : RawMarker) (scope : ScopeId)
    (decoded : decodeScope marker.rawScope = some scope)
    (isRoll : (packedKind marker.rawScope == 1) = true)
    (enter : enterBit marker.tag = true) (missing : bounds scope = none) :
    decodedRow bounds marker = .error .invariant ∧
      prefilteredRow bounds marker = .error .invariant := by
  have fast : prefilteredRow bounds marker = .error .invariant := by
    simp [prefilteredRow, enter, isRoll, decoded, selectedResult, missing]
  exact ⟨(every_valid_marker_keeps_its_exact_getter_result bounds marker scope decoded).trans fast,
    fast⟩

theorem a_selected_row_keeps_full_scope_bounds_and_current_bit
    (bounds : Bounds) (marker : RawMarker) (scope : ScopeId) (first split stop : Nat)
    (decoded : decodeScope marker.rawScope = some scope)
    (isRoll : (packedKind marker.rawScope == 1) = true)
    (enter : enterBit marker.tag = true) (found : bounds scope = some (first, split, stop)) :
    decodedRow bounds marker = .ok (some ⟨scope, first, stop, nullableBit marker.tag⟩) ∧
      prefilteredRow bounds marker = .ok (some ⟨scope, first, stop, nullableBit marker.tag⟩) := by
  have fast : prefilteredRow bounds marker =
      .ok (some ⟨scope, first, stop, nullableBit marker.tag⟩) := by
    simp [prefilteredRow, enter, isRoll, decoded, selectedResult, found]
  exact ⟨(every_valid_marker_keeps_its_exact_getter_result bounds marker scope decoded).trans fast,
    fast⟩

theorem the_whole_indexed_getter_function_is_unchanged
    (bounds : Bounds) (markers : List RawMarker) (valid : ScopesValid markers) :
    decodedGetter bounds markers = prefilteredGetter bounds markers := by
  funext row
  exact complete_getter_keeps_the_exact_result bounds markers row valid

/-- Applies to a finite marker walk with its original first-stop policy, or
any other pure consumer. Neither the caller nor its predicates are rewritten. -/
theorem every_getter_consumer_keeps_its_result
    {α : Type} (bounds : Bounds) (markers : List RawMarker) (valid : ScopesValid markers)
    (consume : (Nat → Result (Option SelectedRoll)) → α) :
    consume (decodedGetter bounds markers) = consume (prefilteredGetter bounds markers) := by
  rw [the_whole_indexed_getter_function_is_unchanged bounds markers valid]

def withoutMinimum (result : Result (Option SelectedRoll)) :
    Result (Option (ScopeId × Nat × Nat)) :=
  result.map (fun selected => selected.map (fun row => (row.scope, row.first, row.stop)))

theorem source_roll_at_also_keeps_its_result
    (bounds : Bounds) (markers : List RawMarker) (row : Nat) (valid : ScopesValid markers) :
    withoutMinimum (decodedGetter bounds markers row) =
      withoutMinimum (prefilteredGetter bounds markers row) := by
  rw [complete_getter_keeps_the_exact_result bounds markers row valid]

def constructThenGetter (columnFits remainingChecks : Bool) (markers : List RawMarker)
    (getter : List RawMarker → Result (Option SelectedRoll)) : Result (Option SelectedRoll) :=
  if constructorAccepted columnFits remainingChecks markers then getter markers
  else .error .invariant

theorem constructor_and_complete_getter_are_unchanged
    (columnFits remainingChecks : Bool) (bounds : Bounds) (markers : List RawMarker) (row : Nat) :
    constructThenGetter columnFits remainingChecks markers (fun rows => decodedGetter bounds rows row) =
      constructThenGetter columnFits remainingChecks markers
        (fun rows => prefilteredGetter bounds rows row) := by
  by_cases accepted : constructorAccepted columnFits remainingChecks markers = true
  · have valid := published_image_has_valid_scopes columnFits remainingChecks markers accepted
    simp only [constructThenGetter, accepted, ↓reduceIte,
      complete_getter_keeps_the_exact_result bounds markers row valid]
  · simp [constructThenGetter, accepted]

theorem any_invalid_scope_still_rejects_before_the_new_getter
    (columnFits remainingChecks : Bool) (bounds : Bounds) (markers : List RawMarker) (row : Nat)
    (bad : RawMarker) (member : bad ∈ markers) (invalid : decodeScope bad.rawScope = none) :
    constructThenGetter columnFits remainingChecks markers
      (fun rows => prefilteredGetter bounds rows row) = .error .invariant := by
  have rejects := invalid_scope_rejected_before_any_query
    columnFits remainingChecks markers bad member invalid
  simp [constructThenGetter, rejects]

structure MarkerRange where
  offset : UInt16
  count : UInt16
  deriving DecidableEq, Repr

/-- ProgramColumnRange::new with the literal nonzero stride 5. On an accepted
compact prefix the Nat multiplication also fits every supported usize. -/
def checkedMarkerRange (base count : Nat) : Result MarkerRange :=
  if base ≤ 65535 ∧ count ≤ 65535 ∧ count * 5 ≤ 65535 - base then
    .ok ⟨UInt16.ofNat base, UInt16.ofNat count⟩
  else .error .invariant

def unshiftedBase (columns : ColumnInputs) : Nat :=
  columns.atoms * 9 + columns.resolvers * 8 + columns.participants

def oldRange (columns : ColumnInputs) : Result MarkerRange :=
  checkedMarkerRange (markerBase columns) (markerCount columns)

def sharedHeaderRange (columns : ColumnInputs) : Result MarkerRange :=
  if columns.owned then
    let header := unshiftedBase columns
    checkedMarkerRange (header + 4) columns.headerCount
  else checkedMarkerRange (unshiftedBase columns) columns.ordinaryCount

theorem sharing_the_header_preserves_offset_count_stride_and_range_rejection
    (columns : ColumnInputs) : oldRange columns = sharedHeaderRange columns := by
  cases owned : columns.owned <;>
    simp [oldRange, sharedHeaderRange, markerBase, markerCount, unshiftedBase, owned]

theorem accepted_marker_extent_makes_the_u16_casts_exact
    (base count blobLen : Nat) (extentFits : base + count * 5 ≤ blobLen)
    (compactPrefix : blobLen ≤ 65535) :
    (UInt16.ofNat base).toNat = base ∧ (UInt16.ofNat count).toNat = count := by
  constructor
  · apply UInt16.toNat_ofNat_of_lt'
    change base < 65536
    omega
  · apply UInt16.toNat_ofNat_of_lt'
    change count < 65536
    omega

theorem accepted_marker_extent_keeps_every_field_in_bounds
    (base count row field blobLen : Nat) (extentFits : base + count * 5 ≤ blobLen)
    (compactPrefix : blobLen ≤ 65535) (inRow : row < count) (inField : field < 5) :
    base + row * 5 + field < blobLen ∧ base + row * 5 + field < 65535 := by
  exact ⟨in_bounds_marker_fields base count row field blobLen extentFits inRow inField,
    compact_marker_arithmetic_fits base count row field (by omega) inRow inField⟩

def prefilteredDecodeCount (marker : RawMarker) : Nat :=
  if enterBit marker.tag && (packedKind marker.rawScope == 1) then 1 else 0

theorem a_non_enter_performs_zero_scope_decodes
    (marker : RawMarker) (notEnter : enterBit marker.tag = false) :
    prefilteredDecodeCount marker = 0 := by
  simp [prefilteredDecodeCount, notEnter]

theorem a_non_roll_performs_zero_scope_decodes
    (marker : RawMarker) (notRoll : (packedKind marker.rawScope == 1) = false) :
    prefilteredDecodeCount marker = 0 := by
  simp [prefilteredDecodeCount, notRoll]

theorem prefiltering_never_increases_scope_decoder_calls (marker : RawMarker) :
    prefilteredDecodeCount marker ≤ 1 := by
  unfold prefilteredDecodeCount
  cases enterBit marker.tag && (packedKind marker.rawScope == 1) <;> decide

end Hibana.SourceRollGetterPrefilter
