import Std

set_option autoImplicit false

namespace Hibana.RoleScopeKey

/-!
Proposal only: consult the adjacent check receipt for compilation status.

The immutable resident roll column already has a binary search. Each probe
currently decodes a complete row and reconstructs a ScopeId only to recover
its 13-bit ordinal. The proposed sealed accessor reads those same two key
bytes directly. The raw RoleLaneImage decoder remains unchanged.

This model derives pointwise key equality from the complete constructor's
all-row check. Function extensionality then preserves every pure consumer of
that key accessor, including the unchanged binary-search control flow.
It does not assert that an unchecked raw descriptor is a sealed image.
-/

inductive Fault where
  | invariant
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Except Fault α

structure RawRollRow where
  ordinalAndMinimum : BitVec 16
  eventRange : UInt32
  retirement : UInt32
  deriving DecidableEq, Repr

def rawOrdinal (row : RawRollRow) : BitVec 16 :=
  row.ordinalAndMinimum &&& 8191

def encodedRollScope (row : RawRollRow) : BitVec 16 :=
  8192 ||| rawOrdinal row

def directKey (row : RawRollRow) : Nat := (rawOrdinal row).toNat

def validScope (row : RawRollRow) : Bool :=
  (row.ordinalAndMinimum &&& 49152) == 0

def eventStart (row : RawRollRow) : Nat := row.eventRange.toNat >>> 16
def eventLength (row : RawRollRow) : Nat := row.eventRange.toNat &&& 65535

/-- Raw row acceptance includes the existing packed range sentinel and bounds.
The retirement word is read here, but its stronger source correspondence is
part of the unchanged remaining constructor checks. -/
def rowValid (eventCount : Nat) (row : RawRollRow) : Bool :=
  validScope row && row.eventRange.toNat != 4294967295 &&
    eventLength row != 0 && decide (eventStart row + eventLength row ≤ eventCount)

theorem ordinal_fits_scope_constructor (row : RawRollRow) :
    rawOrdinal row ≤ (8191 : BitVec 16) := by
  rw [BitVec.le_def]
  change (row.ordinalAndMinimum.toNat &&& 8191) ≤ 8191
  exact Nat.and_le_right

theorem reconstructed_scope_reserved_bit_clear (row : RawRollRow) :
    (encodedRollScope row &&& 32768) = (0 : BitVec 16) := by
  unfold encodedRollScope rawOrdinal
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  change (0 : BitVec 16) ||| (row.ordinalAndMinimum &&& 0) = 0
  simp

theorem reconstructed_scope_not_absent (row : RawRollRow) :
    encodedRollScope row ≠ (65535 : BitVec 16) := by
  intro absent
  have clear := reconstructed_scope_reserved_bit_clear row
  rw [absent] at clear
  have impossible : (32768 : BitVec 16) = 0 := clear
  exact (by decide : (32768 : BitVec 16) ≠ 0) impossible

theorem scope_ordinal_round_trip (row : RawRollRow) :
    (encodedRollScope row &&& 8191) = rawOrdinal row := by
  unfold encodedRollScope rawOrdinal
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_self]
  change (0 : BitVec 16) ||| (row.ordinalAndMinimum &&& 8191) =
    row.ordinalAndMinimum &&& 8191
  simp

/-- The full row decoder, followed by ScopeId::local_ordinal. The three
preceding theorems discharge the reconstructed ScopeId's range/reserved-bit/
absent checks over the complete u16 domain. -/
def decodedKey (eventCount : Nat) (row : RawRollRow) : Result Nat :=
  if rowValid eventCount row then
    .ok ((encodedRollScope row &&& 8191).toNat)
  else .error .invariant

theorem decoded_key_equals_raw_key (eventCount : Nat) (row : RawRollRow)
    (valid : rowValid eventCount row = true) :
    decodedKey eventCount row = .ok (directKey row) := by
  unfold decodedKey
  rw [if_pos valid]
  exact congrArg (fun raw : BitVec 16 => (Except.ok raw.toNat : Result Nat))
    (scope_ordinal_round_trip row)

theorem raw_decoder_still_rejects_invalid_row (eventCount : Nat) (row : RawRollRow)
    (invalid : rowValid eventCount row = false) :
    decodedKey eventCount row = .error .invariant := by
  simp [decodedKey, invalid]

/-- This unchanged constructor predicate includes full row checking. Column
extent, strict source ordering, source-minimum agreement and all other checks
can still reject. They are not replaced with the new key-only query. -/
def constructorAccepted (columnFits remainingChecks : Bool)
    (eventCount : Nat) (rows : List RawRollRow) : Bool :=
  columnFits && rows.all (rowValid eventCount) && remainingChecks

def RowsValid (eventCount : Nat) (rows : List RawRollRow) : Prop :=
  ∀ row ∈ rows, rowValid eventCount row = true

theorem full_constructor_validates_every_row
    (columnFits remainingChecks : Bool) (eventCount : Nat) (rows : List RawRollRow)
    (accepted : constructorAccepted columnFits remainingChecks eventCount rows = true) :
    RowsValid eventCount rows := by
  have fields : (columnFits = true ∧ rows.all (rowValid eventCount) = true) ∧
      remainingChecks = true := by
    simpa only [constructorAccepted, Bool.and_eq_true] using accepted
  have allValid := fields.1.2
  exact List.all_eq_true.mp allValid

def fullKeyAt (eventCount : Nat) (rows : List RawRollRow)
    (slot : Nat) : Result (Option Nat) :=
  match rows[slot]? with
  | none => .ok none
  | some row =>
      match decodedKey eventCount row with
      | .error error => .error error
      | .ok key => .ok (some key)

def directKeyAt (rows : List RawRollRow) (slot : Nat) : Result (Option Nat) :=
  .ok ((rows[slot]?).map directKey)

theorem every_slot_key_is_unchanged (eventCount : Nat) (rows : List RawRollRow)
    (valid : RowsValid eventCount rows) (slot : Nat) :
    fullKeyAt eventCount rows slot = directKeyAt rows slot := by
  cases found : rows[slot]? with
  | none => simp [fullKeyAt, directKeyAt, found]
  | some row =>
      have rowValid := valid row (List.mem_of_getElem? found)
      simp [fullKeyAt, directKeyAt, found,
        decoded_key_equals_raw_key eventCount row rowValid]

theorem complete_key_function_is_unchanged (eventCount : Nat) (rows : List RawRollRow)
    (valid : RowsValid eventCount rows) :
    fullKeyAt eventCount rows = directKeyAt rows := by
  funext slot
  exact every_slot_key_is_unchanged eventCount rows valid slot

/-- Covers the unchanged binary-search loop as a consumer of a pure immutable
key function. Equality is derived above, not assumed as a query premise. -/
theorem every_key_consumer_is_unchanged (eventCount : Nat) (rows : List RawRollRow)
    (valid : RowsValid eventCount rows)
    (consume : (Nat → Result (Option Nat)) → Result (Option Nat)) :
    consume (fullKeyAt eventCount rows) = consume (directKeyAt rows) := by
  rw [complete_key_function_is_unchanged eventCount rows valid]

def constructThenConsume (columnFits remainingChecks : Bool)
    (eventCount : Nat) (rows : List RawRollRow)
    (consume : (Nat → Result (Option Nat)) → Result (Option Nat))
    (keys : Nat → Result (Option Nat)) : Result (Option Nat) :=
  if constructorAccepted columnFits remainingChecks eventCount rows then consume keys
  else .error .invariant

theorem constructor_and_consumer_are_unchanged
    (columnFits remainingChecks : Bool) (eventCount : Nat) (rows : List RawRollRow)
    (consume : (Nat → Result (Option Nat)) → Result (Option Nat)) :
    constructThenConsume columnFits remainingChecks eventCount rows consume
      (fullKeyAt eventCount rows) =
    constructThenConsume columnFits remainingChecks eventCount rows consume
      (directKeyAt rows) := by
  by_cases accepted : constructorAccepted columnFits remainingChecks eventCount rows = true
  · have valid := full_constructor_validates_every_row
      columnFits remainingChecks eventCount rows accepted
    simp [constructThenConsume, accepted,
      every_key_consumer_is_unchanged eventCount rows valid consume]
  · simp [constructThenConsume, accepted]

theorem invalid_row_prevents_publication
    (columnFits remainingChecks : Bool) (eventCount : Nat) (rows : List RawRollRow)
    (row : RawRollRow) (member : row ∈ rows)
    (invalid : rowValid eventCount row = false) :
    constructorAccepted columnFits remainingChecks eventCount rows = false := by
  cases accepted : constructorAccepted columnFits remainingChecks eventCount rows with
  | false => rfl
  | true =>
      have valid := full_constructor_validates_every_row
        columnFits remainingChecks eventCount rows accepted row member
      simp [invalid] at valid

theorem invalid_suffix_cannot_be_hidden_by_key_lookup
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (earlier suffix : List RawRollRow) (bad : RawRollRow)
    (invalid : rowValid eventCount bad = false) :
    constructorAccepted columnFits remainingChecks eventCount (earlier ++ bad :: suffix) = false := by
  exact invalid_row_prevents_publication columnFits remainingChecks eventCount
    (earlier ++ bad :: suffix) bad (by simp) invalid

theorem column_extent_rejection_is_unchanged
    (remainingChecks : Bool) (eventCount : Nat) (rows : List RawRollRow) :
    constructorAccepted false remainingChecks eventCount rows = false := by
  simp [constructorAccepted]

theorem remaining_constructor_rejection_is_unchanged
    (columnFits : Bool) (eventCount : Nat) (rows : List RawRollRow) :
    constructorAccepted columnFits false eventCount rows = false := by
  simp [constructorAccepted]

end Hibana.RoleScopeKey
