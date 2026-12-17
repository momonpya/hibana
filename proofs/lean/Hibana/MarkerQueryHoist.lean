import Std

set_option autoImplicit false

namespace Hibana.MarkerQueryHoist

/-!
Pure marker queries over an already constructed immutable program image.

The raw fields use the actual u16/u8 domains. Scope decoding retains the exact
reserved-bit, kind-bit and absent-sentinel tests. The layout pass below walks
every marker, including those after a query's first possible successful match.
Its successful result therefore supplies the decoder precondition; this fact
is proved, not postulated. The other unchanged constructor checks are allowed
to reject any image.

The query theorems keep the first matching full-scope enter and its exact bit,
the missing-enter invariant, the unchanged kind gate, and constructor refusal.
No table, cache, progress field or ownership authority is introduced.
This is a source-correspondence proof, not verification of the Rust compiler.
-/

inductive Fault where
  | invariant
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Except Fault α

structure ScopeId where
  raw : UInt16
  deriving DecidableEq, Repr

structure RawMarker where
  position : UInt16
  rawScope : UInt16
  tag : UInt8
  deriving DecidableEq, Repr

def packedKind (raw : UInt16) : Nat := (raw.toNat >>> 13) &&& 3

/-- ScopeId::decode_raw, including the accepted absent sentinel. -/
def decodeScope (raw : UInt16) : Option ScopeId :=
  if raw.toNat = 65535 then some ⟨raw⟩
  else if (raw.toNat &&& 32768) != 0 then none
  else if packedKind raw ≤ 2 then some ⟨raw⟩
  else none

theorem decoded_scope_keeps_full_raw (raw : UInt16) (scope : ScopeId)
    (decoded : decodeScope raw = some scope) : scope.raw = raw := by
  unfold decodeScope at decoded
  split at decoded
  · cases decoded
    rfl
  · split at decoded
    · cases decoded
    · split at decoded
      · cases decoded
        rfl
      · cases decoded

structure LayoutSummary where
  extent : Nat
  rolls : Bool
  deriving DecidableEq, Repr

def advanceLayout (state : LayoutSummary) (scope : ScopeId) : LayoutSummary :=
  if scope.raw.toNat = 65535 then state
  else {
    extent := max state.extent ((scope.raw.toNat &&& 8191) + 1)
    rolls := state.rolls || packedKind scope.raw == 1
  }

/-- The all-row decoding loop in SourceOrderIndex::layout. -/
def layoutLoop (state : LayoutSummary) : List RawMarker → Option LayoutSummary
  | [] => some state
  | marker :: rest =>
      match decodeScope marker.rawScope with
      | none => none
      | some scope => layoutLoop (advanceLayout state scope) rest

/-- Column extent is checked before the loop. A rejected extent never reaches
a query. This Boolean represents that unchanged check on the same bytes. -/
def layout (columnFits : Bool) (markers : List RawMarker) : Option LayoutSummary :=
  if columnFits then layoutLoop ⟨0, false⟩ markers else none

def ScopesValid (markers : List RawMarker) : Prop :=
  ∀ marker ∈ markers, ∃ scope, decodeScope marker.rawScope = some scope

theorem layout_loop_success_validates_every_scope
    (markers : List RawMarker) (state result : LayoutSummary)
    (accepted : layoutLoop state markers = some result) : ScopesValid markers := by
  induction markers generalizing state with
  | nil => simp [ScopesValid]
  | cons head tail ih =>
    cases decoded : decodeScope head.rawScope with
    | none => simp [layoutLoop, decoded] at accepted
    | some scope =>
      have acceptedTail : layoutLoop (advanceLayout state scope) tail = some result := by
        simpa [layoutLoop, decoded] using accepted
      have validTail := ih (advanceLayout state scope) acceptedTail
      intro marker member
      rcases List.mem_cons.mp member with same | later
      · subst marker
        exact ⟨scope, decoded⟩
      · exact validTail marker later

theorem layout_success_validates_every_scope
    (columnFits : Bool) (markers : List RawMarker) (result : LayoutSummary)
    (accepted : layout columnFits markers = some result) : ScopesValid markers := by
  cases columnFits with
  | false => simp [layout] at accepted
  | true =>
    exact layout_loop_success_validates_every_scope markers ⟨0, false⟩ result
      (by simpa [layout] using accepted)

/-- All remaining atom, index, resolver and actor checks are unchanged. -/
def constructorAccepted (columnFits remainingChecks : Bool)
    (markers : List RawMarker) : Bool :=
  (layout columnFits markers).isSome && remainingChecks

theorem published_image_has_valid_scopes
    (columnFits remainingChecks : Bool) (markers : List RawMarker)
    (accepted : constructorAccepted columnFits remainingChecks markers = true) :
    ScopesValid markers := by
  have acceptedFields : (layout columnFits markers).isSome = true ∧ remainingChecks = true := by
    simpa only [constructorAccepted, Bool.and_eq_true] using accepted
  have present := acceptedFields.1
  cases found : layout columnFits markers with
  | none => simp [found] at present
  | some result =>
    exact layout_success_validates_every_scope columnFits markers result found

theorem invalid_scope_rejected_before_any_query
    (columnFits remainingChecks : Bool) (markers : List RawMarker)
    (marker : RawMarker) (member : marker ∈ markers)
    (invalid : decodeScope marker.rawScope = none) :
    constructorAccepted columnFits remainingChecks markers = false := by
  cases accepted : constructorAccepted columnFits remainingChecks markers with
  | false => rfl
  | true =>
    have valid := published_image_has_valid_scopes
      columnFits remainingChecks markers accepted
    obtain ⟨scope, decoded⟩ := valid marker member
    rw [invalid] at decoded
    cases decoded

def nullableBit (tag : UInt8) : Bool := (tag.toNat &&& 8) != 0
def enterBit (tag : UInt8) : Bool := (tag.toNat &&& 3) == 0

/-- Existing source_marker_at-based nullable scan. Its unused position field
is still part of each raw row, but cannot affect the result. -/
def decodedHasNullable : List RawMarker → Result Bool
  | [] => .ok false
  | marker :: rest =>
      match decodeScope marker.rawScope with
      | none => .error .invariant
      | some _ =>
          if nullableBit marker.tag then .ok true else decodedHasNullable rest

def directHasNullable : List RawMarker → Result Bool
  | [] => .ok false
  | marker :: rest =>
      if nullableBit marker.tag then .ok true else directHasNullable rest

theorem nullable_tag_only_scan_equal
    (markers : List RawMarker) (valid : ScopesValid markers) :
    decodedHasNullable markers = directHasNullable markers := by
  induction markers with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨scope, decoded⟩ := valid head (by simp)
    have validTail : ScopesValid tail := by
      intro marker member
      exact valid marker (List.mem_cons_of_mem head member)
    simp only [decodedHasNullable, directHasNullable, decoded, ih validTail]

/-- Existing scan: decode every visited row, compare the complete raw key,
then return the first matching enter's bit. Absence is an invariant failure. -/
def decodedRollScan : List RawMarker → UInt16 → Result Bool
  | [], _ => .error .invariant
  | marker :: rest, query =>
      match decodeScope marker.rawScope with
      | none => .error .invariant
      | some scope =>
          if scope.raw == query && enterBit marker.tag then .ok (nullableBit marker.tag)
          else decodedRollScan rest query

def directRollScan : List RawMarker → UInt16 → Result Bool
  | [], _ => .error .invariant
  | marker :: rest, query =>
      if marker.rawScope == query && enterBit marker.tag then .ok (nullableBit marker.tag)
      else directRollScan rest query

theorem raw_scope_scan_equal
    (markers : List RawMarker) (query : UInt16) (valid : ScopesValid markers) :
    decodedRollScan markers query = directRollScan markers query := by
  induction markers with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨scope, decoded⟩ := valid head (by simp)
    have rawEqual := decoded_scope_keeps_full_raw head.rawScope scope decoded
    have validTail : ScopesValid tail := by
      intro marker member
      exact valid marker (List.mem_cons_of_mem head member)
    simp only [decodedRollScan, directRollScan, decoded, rawEqual, ih validTail]

/-- ScopeId::kind and the unchanged Roll-only gate. Invalid kind outcomes are
kept explicit even though ordinary callers possess valid ScopeId values. -/
def rollGate (query : ScopeId) : Result Bool :=
  if query.raw.toNat = 65535 then .ok false
  else match packedKind query.raw with
    | 0 => .ok false
    | 1 => .ok true
    | 2 => .ok false
    | _ => .error .invariant

def decodedRollQuery (markers : List RawMarker) (query : ScopeId) : Result Bool := do
  let isRoll ← rollGate query
  if isRoll then decodedRollScan markers query.raw else .ok false

def directRollQuery (markers : List RawMarker) (query : ScopeId) : Result Bool := do
  let isRoll ← rollGate query
  if isRoll then directRollScan markers query.raw else .ok false

theorem complete_roll_query_equal
    (markers : List RawMarker) (query : ScopeId) (valid : ScopesValid markers) :
    decodedRollQuery markers query = directRollQuery markers query := by
  simp only [decodedRollQuery, directRollQuery, raw_scope_scan_equal markers query.raw valid]

def firstEnter : List RawMarker → UInt16 → Option RawMarker
  | [], _ => none
  | marker :: rest, query =>
      if marker.rawScope == query && enterBit marker.tag then some marker
      else firstEnter rest query

theorem direct_scan_is_exact_first_enter (markers : List RawMarker) (query : UInt16) :
    directRollScan markers query =
      match firstEnter markers query with
      | none => .error .invariant
      | some marker => .ok (nullableBit marker.tag) := by
  induction markers with
  | nil => rfl
  | cons head tail ih =>
    simp only [directRollScan, firstEnter]
    split
    · rfl
    · exact ih

theorem first_enter_minimum_bit_preserved
    (markers : List RawMarker) (query : UInt16) (marker : RawMarker)
    (valid : ScopesValid markers) (first : firstEnter markers query = some marker) :
    decodedRollScan markers query = .ok (nullableBit marker.tag) ∧
      directRollScan markers query = .ok (nullableBit marker.tag) := by
  have direct := direct_scan_is_exact_first_enter markers query
  rw [first] at direct
  exact ⟨(raw_scope_scan_equal markers query valid).trans direct, direct⟩

theorem missing_enter_invariant_preserved
    (markers : List RawMarker) (query : UInt16)
    (valid : ScopesValid markers) (missing : firstEnter markers query = none) :
    decodedRollScan markers query = .error .invariant ∧
      directRollScan markers query = .error .invariant := by
  have direct := direct_scan_is_exact_first_enter markers query
  rw [missing] at direct
  exact ⟨(raw_scope_scan_equal markers query valid).trans direct, direct⟩

theorem non_roll_query_false
    (markers : List RawMarker) (query : ScopeId) (nonRoll : rollGate query = .ok false) :
    decodedRollQuery markers query = .ok false ∧ directRollQuery markers query = .ok false := by
  simp only [decodedRollQuery, directRollQuery, nonRoll]
  exact ⟨rfl, rfl⟩

/-- The constructor still precedes any query, so malformed images are not
silently accepted merely because the new query skips redundant decoding. -/
def constructThenQuery (columnFits remainingChecks : Bool) (markers : List RawMarker)
    (query : List RawMarker → Result Bool) : Result Bool :=
  if constructorAccepted columnFits remainingChecks markers then query markers
  else .error .invariant

theorem constructor_and_nullable_query_equal
    (columnFits remainingChecks : Bool) (markers : List RawMarker) :
    constructThenQuery columnFits remainingChecks markers decodedHasNullable =
      constructThenQuery columnFits remainingChecks markers directHasNullable := by
  by_cases accepted : constructorAccepted columnFits remainingChecks markers = true
  · have valid := published_image_has_valid_scopes columnFits remainingChecks markers accepted
    simp only [constructThenQuery, accepted, ↓reduceIte, nullable_tag_only_scan_equal markers valid]
  · simp [constructThenQuery, accepted]

theorem constructor_and_roll_query_equal
    (columnFits remainingChecks : Bool) (markers : List RawMarker) (query : ScopeId) :
    constructThenQuery columnFits remainingChecks markers (fun rows => decodedRollQuery rows query) =
      constructThenQuery columnFits remainingChecks markers (fun rows => directRollQuery rows query) := by
  by_cases accepted : constructorAccepted columnFits remainingChecks markers = true
  · have valid := published_image_has_valid_scopes columnFits remainingChecks markers accepted
    simp only [constructThenQuery, accepted, ↓reduceIte, complete_roll_query_equal markers query valid]
  · simp [constructThenQuery, accepted]

/-- These are the actual immutable column formulas. The owned grammar's count
comes from the unchanged header and adds the existing four-byte header offset. -/
structure ColumnInputs where
  atoms : Nat
  resolvers : Nat
  participants : Nat
  owned : Bool
  ordinaryCount : Nat
  headerCount : Nat

def markerCount (columns : ColumnInputs) : Nat :=
  if columns.owned then columns.headerCount else columns.ordinaryCount

def markerBase (columns : ColumnInputs) : Nat :=
  columns.atoms * 9 + columns.resolvers * 8 + columns.participants +
    if columns.owned then 4 else 0

def oldAddress (columns : ColumnInputs) (row : Nat) : Option Nat :=
  if row < markerCount columns then some (markerBase columns + row * 5) else none

def hoistedAddress (count base row : Nat) : Option Nat :=
  if row < count then some (base + row * 5) else none

theorem hoisted_count_and_offset_are_identical (columns : ColumnInputs) (row : Nat) :
    oldAddress columns row = hoistedAddress (markerCount columns) (markerBase columns) row := rfl

/-- Every directly read field stays within the already validated column.
The same bound also prevents the proposed Rust usize arithmetic overflowing,
because the compact descriptor extent is no larger than 65535 bytes. -/
theorem in_bounds_marker_fields (base count row field blobLen : Nat)
    (extentFits : base + count * 5 ≤ blobLen) (inRow : row < count) (inField : field < 5) :
    base + row * 5 + field < blobLen := by omega

theorem compact_marker_arithmetic_fits (base count row field : Nat)
    (extentFits : base + count * 5 ≤ 65535) (inRow : row < count) (inField : field < 5) :
    base + row * 5 + field < 65535 := by omega

#print axioms decoded_scope_keeps_full_raw
#print axioms layout_loop_success_validates_every_scope
#print axioms layout_success_validates_every_scope
#print axioms published_image_has_valid_scopes
#print axioms invalid_scope_rejected_before_any_query
#print axioms nullable_tag_only_scan_equal
#print axioms raw_scope_scan_equal
#print axioms complete_roll_query_equal
#print axioms direct_scan_is_exact_first_enter
#print axioms first_enter_minimum_bit_preserved
#print axioms missing_enter_invariant_preserved
#print axioms non_roll_query_false
#print axioms constructor_and_nullable_query_equal
#print axioms constructor_and_roll_query_equal
#print axioms hoisted_count_and_offset_are_identical
#print axioms in_bounds_marker_fields
#print axioms compact_marker_arithmetic_fits

end Hibana.MarkerQueryHoist
