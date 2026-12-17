import Hibana.ResidentRollSlotReuse
import Hibana.NullableFieldProjection

set_option autoImplicit false

/-!
Candidate256 source-correspondence model. An adjacent strict receipt is required
before adoption. This file does not assert runtime performance or whole-system
liveness. The raw RoleLaneImage reader and both complete constructors are unchanged.

The per-row bounds/decode checks below are the checks already performed while the
complete constructor consumes every resident slot. The remaining original checks
can reject any image. They are never replaced by this field accessor. The model
does not assume source marker ordering, source uniqueness or lookup correctness.

The raw reader uses all ten bytes; the proposed sealed accessor uses the first six.
The same arbitrary byte function supplies both. Literal little-endian equations
connect the full u32 range to the two u16 field reads, including every byte value.
The retained result contains full Roll scope identity, the minimum bit and an
exact usize end; original checked-u16 conversion is proved lossless. Invariant
failure is observable, but panic text, unwind hooks, byte-read counts and elapsed
time are outside this model. All arbitrary finite pure/stateful consumers of the
getter remain equal once the unchanged constructor publishes the immutable image.
-/
namespace Hibana.ResidentRollFields

open RoleScopeKey ResidentRollSlotReuse

abbrev Fields := BitVec 16 × Bool × Nat
abbrev Bytes := Nat → UInt8

def read16 (low high : UInt8) : UInt16 :=
  UInt16.ofNat (low.toNat + high.toNat * 256)

def read32 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216)

private theorem read16_exact (low high : UInt8) :
    (read16 low high).toNat = low.toNat + high.toNat * 256 := by
  have lower := low.toNat_lt
  have upper := high.toNat_lt
  unfold read16
  apply UInt16.toNat_ofNat_of_lt'
  change low.toNat + high.toNat * 256 < 65536
  change low.toNat < 256 at lower
  change high.toNat < 256 at upper
  omega

private theorem read32_exact (a b c d : UInt8) :
    (read32 a b c d).toNat =
      (read16 a b).toNat + (read16 c d).toNat * 65536 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  change a.toNat < 256 at ha
  change b.toNat < 256 at hb
  change c.toNat < 256 at hc
  change d.toNat < 256 at hd
  have bounded : a.toNat + b.toNat * 256 + c.toNat * 65536 +
      d.toNat * 16777216 < UInt32.size := by
    change a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216 < 4294967296
    omega
  simp only [read32, UInt32.toNat_ofNat_of_lt' bounded, read16_exact]
  omega

/-- The bytes occupy disjoint bit ranges. The casts in the Rust LE16 reads
cannot truncate either byte or its eight-bit left shift. -/
private theorem little_endian_or_shift_is_the_same_word (low high : UInt8) :
    (read16 low high).toNat = low.toNat ||| (high.toNat <<< 8) := by
  rw [read16_exact]
  have same := Nat.shiftLeft_add_eq_or_of_lt low.toNat_lt high.toNat
  simpa only [Nat.shiftLeft_eq, Nat.add_comm, Nat.or_comm] using same

theorem literal_little_endian_reads_preserve_start_and_length (a b c d : UInt8) :
    (read32 a b c d).toNat >>> 16 = (read16 c d).toNat ∧
      ((read32 a b c d).toNat &&& 65535) = (read16 a b).toNat := by
  have lowBound := (read16 a b).toNat_lt
  change (read16 a b).toNat < 65536 at lowBound
  have combined := read32_exact a b c d
  constructor
  · rw [Nat.shiftRight_eq_div_pow]
    change (read32 a b c d).toNat / 65536 = (read16 c d).toNat
    rw [combined]
    omega
  · change ((read32 a b c d).toNat &&& (2 ^ 16 - 1)) = (read16 a b).toNat
    rw [Hibana.ConstructiveScopeCodec.mask_by_explicit_bits, combined]
    change ((read16 a b).toNat + (read16 c d).toNat * 65536) % 65536 =
      (read16 a b).toNat
    omega

def fullRow (bytes : Bytes) (offset : Nat) : RawRollRow := {
  ordinalAndMinimum := (read16 (bytes offset) (bytes (offset + 1))).toBitVec
  eventRange := read32 (bytes (offset + 2)) (bytes (offset + 3))
    (bytes (offset + 4)) (bytes (offset + 5))
  retirement := read32 (bytes (offset + 6)) (bytes (offset + 7))
    (bytes (offset + 8)) (bytes (offset + 9))
}

def fieldScope (bytes : Bytes) (offset : Nat) : BitVec 16 :=
  8192 ||| ((read16 (bytes offset) (bytes (offset + 1))).toBitVec &&& 8191)

def fieldMinimum (bytes : Bytes) (offset : Nat) : Bool :=
  ((read16 (bytes offset) (bytes (offset + 1))).toBitVec &&& 8192) != 0

def fieldEnd (bytes : Bytes) (offset : Nat) : Nat :=
  (read16 (bytes (offset + 4)) (bytes (offset + 5))).toNat +
    (read16 (bytes (offset + 2)) (bytes (offset + 3))).toNat

def directFields (bytes : Bytes) (offset : Nat) : Fields :=
  (fieldScope bytes offset, fieldMinimum bytes offset, fieldEnd bytes offset)

private theorem full_range_end_is_the_two_field_sum (bytes : Bytes) (offset : Nat) :
    eventStart (fullRow bytes offset) + eventLength (fullRow bytes offset) =
      fieldEnd bytes offset := by
  have same := literal_little_endian_reads_preserve_start_and_length
    (bytes (offset + 2)) (bytes (offset + 3)) (bytes (offset + 4)) (bytes (offset + 5))
  dsimp only [eventStart, eventLength, fullRow, fieldEnd]
  rw [same.1, same.2]

private theorem valid_scope_is_not_the_empty_sentinel (eventCount : Nat)
    (row : RawRollRow) (valid : rowValid eventCount row = true) :
    row.ordinalAndMinimum ≠ 65535 := by
  have scopeValid : validScope row = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp valid).1).1).1
  intro same
  simp only [validScope, same] at scopeValid
  change false = true at scopeValid
  cases scopeValid

def fullFields (eventCount : Nat) (bytes : Bytes) (offset : Nat) :
    Result (Option Fields) :=
  let row := fullRow bytes offset
  if rowValid eventCount row then
    match localEventRowSet row with
    | .error fault => .error fault
    | .ok none => .ok none
    | .ok (some (_, finish)) =>
        .ok (some (encodedRollScope row, minimum row, finish.toNat))
  else .error .invariant

theorem a_checked_row_has_the_exact_projected_fields (eventCount : Nat)
    (bytes : Bytes) (offset : Nat) (bounded : eventCount ≤ 65535)
    (valid : rowValid eventCount (fullRow bytes offset) = true) :
    fullFields eventCount bytes offset = .ok (some (directFields bytes offset)) := by
  have range := checked_local_event_row_set_conversion_succeeds
    eventCount (fullRow bytes offset) bounded valid
  have conversion := checked_range_conversion_preserves_local_event_bounds
    eventCount (fullRow bytes offset) bounded valid
  have notEmpty := valid_scope_is_not_the_empty_sentinel
    eventCount (fullRow bytes offset) valid
  have minimumSame : minimum (fullRow bytes offset) = fieldMinimum bytes offset := by
    simp only [minimum, bne_iff_ne.mpr notEmpty, Bool.true_and]
    rfl
  have scopeSame : encodedRollScope (fullRow bytes offset) = fieldScope bytes offset := rfl
  simp only [fullFields, valid, ↓reduceIte, range]
  rw [conversion.2.1, minimumSame, scopeSame, full_range_end_is_the_two_field_sum]
  rfl

structure Image where
  bytes : Bytes
  blobLength : Nat
  columnStart : Nat
  rowCount : Nat
  eventCount : Nat

def rowOffset (image : Image) (slot : Nat) : Nat := image.columnStart + slot * 10

/-- Full ten-byte access/decode is already performed on every retained slot by
validate_roll_projection, whose final slot==roll_scopes.len rejects a skipped
suffix. The complete constructor also checks event arity against its u16 facts.
All other original checks, including matching each source projection, ordering,
laminarity and retirement, remain in remainingChecks and may reject arbitrarily. -/
def completeConstructor (image : Image) (remainingChecks : Bool) : Bool :=
  decide (image.rowCount ≤ 65535) && (decide (image.eventCount ≤ 65535) &&
    ((List.range image.rowCount).all (fun slot =>
      decide (rowOffset image slot + 10 ≤ image.blobLength) &&
        rowValid image.eventCount (fullRow image.bytes (rowOffset image slot))) &&
      remainingChecks))

theorem the_complete_constructor_covers_every_byte_and_row (image : Image)
    (remainingChecks : Bool) (accepted : completeConstructor image remainingChecks = true)
    (slot : Nat) (inside : slot < image.rowCount) :
    image.eventCount ≤ 65535 ∧ rowOffset image slot + 10 ≤ image.blobLength ∧
      rowValid image.eventCount (fullRow image.bytes (rowOffset image slot)) = true := by
  have parts : decide (image.rowCount ≤ 65535) = true ∧
      decide (image.eventCount ≤ 65535) = true ∧
      (List.range image.rowCount).all (fun slot =>
        decide (rowOffset image slot + 10 ≤ image.blobLength) &&
          rowValid image.eventCount (fullRow image.bytes (rowOffset image slot))) = true ∧
      remainingChecks = true := by
    simpa only [completeConstructor, Bool.and_eq_true] using accepted
  have selected := List.all_eq_true.mp parts.2.2.1 slot (List.mem_range.mpr inside)
  have selectedParts := Bool.and_eq_true_iff.mp selected
  exact ⟨of_decide_eq_true parts.2.1, of_decide_eq_true selectedParts.1, selectedParts.2⟩

def oldGetter (image : Image) (slot : Nat) : Result (Option Fields) :=
  if slot < image.rowCount then
    if rowOffset image slot + 10 ≤ image.blobLength then
      fullFields image.eventCount image.bytes (rowOffset image slot)
    else .error .invariant
  else .ok none

def newGetter (image : Image) (slot : Nat) : Result (Option Fields) :=
  if slot < image.rowCount then
    if rowOffset image slot + 6 ≤ image.blobLength then
      .ok (some (directFields image.bytes (rowOffset image slot)))
    else .error .invariant
  else .ok none

theorem every_published_slot_preserves_option_fields_and_invariant_outcome
    (image : Image) (remainingChecks : Bool)
    (accepted : completeConstructor image remainingChecks = true) (slot : Nat) :
    oldGetter image slot = newGetter image slot := by
  by_cases inside : slot < image.rowCount
  · obtain ⟨bounded, fullSpan, valid⟩ :=
      the_complete_constructor_covers_every_byte_and_row image remainingChecks accepted slot inside
    have fieldSpan : rowOffset image slot + 6 ≤ image.blobLength := by omega
    simp only [oldGetter, newGetter, if_pos inside, if_pos fullSpan, if_pos fieldSpan]
    exact a_checked_row_has_the_exact_projected_fields
      image.eventCount image.bytes (rowOffset image slot) bounded valid
  · simp only [oldGetter, newGetter, if_neg inside]

def constructThenConsume {Value : Type} (image : Image) (remainingChecks : Bool)
    (getter : Nat → Result (Option Fields))
    (consume : (Nat → Result (Option Fields)) → Result Value) : Result Value :=
  if completeConstructor image remainingChecks then consume getter else .error .invariant

theorem unchanged_constructor_and_arbitrary_getter_consumers_are_equal
    {Value : Type} (image : Image) (remainingChecks : Bool)
    (consume : (Nat → Result (Option Fields)) → Result Value) :
    constructThenConsume image remainingChecks (oldGetter image) consume =
      constructThenConsume image remainingChecks (newGetter image) consume := by
  by_cases accepted : completeConstructor image remainingChecks = true
  · have same : oldGetter image = newGetter image := by
      funext slot
      exact every_published_slot_preserves_option_fields_and_invariant_outcome
        image remainingChecks accepted slot
    simp only [constructThenConsume, if_pos accepted, same]
  · simp only [constructThenConsume, if_neg accepted]

theorem arbitrary_stateful_callbacks_keep_values_trace_order_and_short_circuit
    {State Trace Value : Type} (image : Image) (remainingChecks : Bool)
    (accepted : completeConstructor image remainingChecks = true)
    (observe : (Nat → Result (Option Fields)) → State →
      Result Value × State × List Trace) :
    observe (oldGetter image) = observe (newGetter image) := by
  have same : oldGetter image = newGetter image := by
    funext slot
    exact every_published_slot_preserves_option_fields_and_invariant_outcome
      image remainingChecks accepted slot
  rw [same]

theorem raw_invalid_row_rejection_is_retained (eventCount : Nat)
    (bytes : Bytes) (offset : Nat)
    (invalid : rowValid eventCount (fullRow bytes offset) = false) :
    fullFields eventCount bytes offset = .error .invariant := by
  simp only [fullFields, invalid, Bool.false_eq_true, ↓reduceIte]

end Hibana.ResidentRollFields
