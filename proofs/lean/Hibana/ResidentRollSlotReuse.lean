import Hibana.RoleScopeKey
import Hibana.ConstructiveScopeCodec

set_option autoImplicit false
set_option maxRecDepth 4096

/-!
Candidate model: consult the adjacent strict receipts for actual check status.
Canonical adoption and wall-clock performance are separate obligations.

This models the resident RoleImageRef table, not the raw source marker table.
The explicit projection recurrence below checks every retained row and its
strictly increasing ordinal. It does not assume source marker uniqueness,
sorted source IDs, dense IDs, or a lookup-correctness oracle.

The source bridge must retain the existing complete constructor and the same
checked row/range conversion. Raw malformed RoleLaneImage values are not
published RoleImageRefs. No statement here promises wall-clock improvement.
-/
namespace Hibana.ResidentRollSlotReuse

open RoleScopeKey

structure ExpectedEntry where
  scope : BitVec 16
  first : Nat
  finish : Nat
  allowsEmpty : Bool

def minimum (row : RawRollRow) : Bool :=
  row.ordinalAndMinimum != 65535 && (row.ordinalAndMinimum &&& 8192) != 0

def expectedMatches (row : RawRollRow) (expected : ExpectedEntry) : Bool :=
  encodedRollScope row == expected.scope &&
    eventStart row == expected.first &&
    eventStart row + eventLength row == expected.finish &&
    minimum row == expected.allowsEmpty

def afterPrevious (previous : Option Nat) (row : RawRollRow) : Bool :=
  match previous with
  | none => true
  | some key => decide (key < directKey row)

/-- The retained expected entries come from the unchanged source-enter walk
after omitting exactly the scopes with no local rows. Arbitrary original
marker order is allowed. A successful complete walk must consume both lists. -/
def projectionCheck (eventCount : Nat) :
    Option Nat → List ExpectedEntry → List RawRollRow → Bool
  | _, [], [] => true
  | previous, expected :: expectedRest, row :: rest =>
      rowValid eventCount row &&
        (expectedMatches row expected &&
          (afterPrevious previous row &&
            projectionCheck eventCount (some (directKey row)) expectedRest rest))
  | _, _, _ => false

def keyCheck : Option Nat → List RawRollRow → Bool
  | _, [] => true
  | previous, row :: rest =>
      afterPrevious previous row && keyCheck (some (directKey row)) rest

def Ordered : List RawRollRow → Prop
  | [] => True
  | row :: rest =>
      (∀ later ∈ rest, directKey row < directKey later) ∧ Ordered rest

def acceptedImage (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow) : Bool :=
  columnFits && (decide (eventCount ≤ 65535) &&
    (decide (rows.length ≤ 65535) &&
      (projectionCheck eventCount none expected rows && remainingChecks)))

private theorem checked_projection_keeps_key_check
    (eventCount : Nat) (expected : List ExpectedEntry) :
    ∀ (previous : Option Nat) (rows : List RawRollRow),
      projectionCheck eventCount previous expected rows = true →
      keyCheck previous rows = true := by
  induction expected with
  | nil =>
      intro previous rows checked
      cases rows with
      | nil => rfl
      | cons row rest => simp [projectionCheck] at checked
  | cons expected expectedRest ih =>
      intro previous rows checked
      cases rows with
      | nil => simp [projectionCheck] at checked
      | cons row rest =>
          have fields : rowValid eventCount row = true ∧
              expectedMatches row expected = true ∧
              afterPrevious previous row = true ∧
              projectionCheck eventCount (some (directKey row)) expectedRest rest = true := by
            simpa only [projectionCheck, Bool.and_eq_true] using checked
          exact Bool.and_eq_true_iff.mpr
            ⟨fields.2.2.1, ih (some (directKey row)) rest fields.2.2.2⟩

private theorem checked_projection_validates_all_rows
    (eventCount : Nat) (expected : List ExpectedEntry) :
    ∀ (previous : Option Nat) (rows : List RawRollRow),
      projectionCheck eventCount previous expected rows = true →
      RowsValid eventCount rows := by
  induction expected with
  | nil =>
      intro previous rows checked
      cases rows with
      | nil => intro row member; cases member
      | cons row rest => simp [projectionCheck] at checked
  | cons expected expectedRest ih =>
      intro previous rows checked
      cases rows with
      | nil => simp [projectionCheck] at checked
      | cons row rest =>
          have fields : rowValid eventCount row = true ∧
              expectedMatches row expected = true ∧
              afterPrevious previous row = true ∧
              projectionCheck eventCount (some (directKey row)) expectedRest rest = true := by
            simpa only [projectionCheck, Bool.and_eq_true] using checked
          intro found member
          rcases List.mem_cons.mp member with same | later
          · subst found
            exact fields.1
          · exact ih (some (directKey row)) rest fields.2.2.2 found later

theorem complete_projection_consumes_the_entire_resident_column
    (eventCount : Nat) (expected : List ExpectedEntry) :
    ∀ (previous : Option Nat) (rows : List RawRollRow),
      projectionCheck eventCount previous expected rows = true →
      expected.length = rows.length := by
  induction expected with
  | nil =>
      intro previous rows checked
      cases rows with
      | nil => rfl
      | cons row rest => simp [projectionCheck] at checked
  | cons expected expectedRest ih =>
      intro previous rows checked
      cases rows with
      | nil => simp [projectionCheck] at checked
      | cons row rest =>
          have fields : rowValid eventCount row = true ∧
              expectedMatches row expected = true ∧
              afterPrevious previous row = true ∧
              projectionCheck eventCount (some (directKey row)) expectedRest rest = true := by
            simpa only [projectionCheck, Bool.and_eq_true] using checked
          exact congrArg Nat.succ
            (ih (some (directKey row)) rest fields.2.2.2)

private theorem previous_is_less_than_every_checked_later_key
    (rows : List RawRollRow) : ∀ previous,
    keyCheck (some previous) rows = true →
    ∀ row ∈ rows, previous < directKey row := by
  induction rows with
  | nil => intro previous checked row member; cases member
  | cons first rest ih =>
      intro previous checked row member
      change (decide (previous < directKey first) &&
        keyCheck (some (directKey first)) rest) = true at checked
      have fields := Bool.and_eq_true_iff.mp checked
      have before : previous < directKey first := of_decide_eq_true fields.1
      rcases List.mem_cons.mp member with same | later
      · subst row
        exact before
      · exact Nat.lt_trans before (ih (directKey first) fields.2 row later)

private theorem checked_keys_are_ordered (rows : List RawRollRow) :
    ∀ previous, keyCheck previous rows = true → Ordered rows := by
  induction rows with
  | nil => intro previous checked; trivial
  | cons row rest ih =>
      intro previous checked
      have tailChecked : keyCheck (some (directKey row)) rest = true :=
        (Bool.and_eq_true_iff.mp checked).2
      exact ⟨previous_is_less_than_every_checked_later_key rest _ tailChecked,
        ih _ tailChecked⟩

theorem actual_projection_checker_derives_strict_resident_order
    (eventCount : Nat) (expected : List ExpectedEntry)
    (rows : List RawRollRow)
    (checked : projectionCheck eventCount none expected rows = true) :
    RowsValid eventCount rows ∧ Ordered rows := by
  exact ⟨checked_projection_validates_all_rows eventCount expected none rows checked,
    checked_keys_are_ordered rows none
      (checked_projection_keeps_key_check eventCount expected none rows checked)⟩

theorem the_complete_constructor_keeps_bounds_validity_and_order
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow)
    (accepted : acceptedImage columnFits remainingChecks eventCount expected rows = true) :
    eventCount ≤ 65535 ∧ RowsValid eventCount rows ∧ Ordered rows := by
  have fields : columnFits = true ∧ decide (eventCount ≤ 65535) = true ∧
      decide (rows.length ≤ 65535) = true ∧
      projectionCheck eventCount none expected rows = true ∧ remainingChecks = true := by
    simpa only [acceptedImage, Bool.and_eq_true] using accepted
  exact ⟨of_decide_eq_true fields.2.1,
    actual_projection_checker_derives_strict_resident_order
      eventCount expected rows fields.2.2.2.1⟩

theorem the_complete_column_count_fits_its_original_u16_field
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow)
    (accepted : acceptedImage columnFits remainingChecks eventCount expected rows = true) :
    rows.length ≤ 65535 := by
  have fields : columnFits = true ∧ decide (eventCount ≤ 65535) = true ∧
      decide (rows.length ≤ 65535) = true ∧
      projectionCheck eventCount none expected rows = true ∧ remainingChecks = true := by
    simpa only [acceptedImage, Bool.and_eq_true] using accepted
  exact of_decide_eq_true fields.2.2.1

theorem every_masked_key_covers_the_full_13_bit_domain (row : RawRollRow) :
    directKey row < 8192 := by
  have bounded := ordinal_fits_scope_constructor row
  rw [BitVec.le_def] at bounded
  change (rawOrdinal row).toNat ≤ 8191 at bounded
  exact Nat.lt_of_le_of_lt bounded (by decide : 8191 < 8192)

theorem reconstructed_scope_keeps_the_full_roll_identity (row : RawRollRow) :
    (encodedRollScope row).toNat = 8192 + directKey row := by
  unfold encodedRollScope
  rw [BitVec.toNat_or]
  change 8192 ||| directKey row = 8192 + directKey row
  exact ConstructiveScopeCodec.original_roll_or_is_bounded_add
    (directKey row) (every_masked_key_covers_the_full_13_bit_domain row)

theorem reconstructed_scope_passes_the_known_roll_kind_and_absence_guards
    (row : RawRollRow) :
    (encodedRollScope row).toNat / 8192 = 1 ∧
      (encodedRollScope row).toNat ≠ 65535 := by
  have bounded := every_masked_key_covers_the_full_13_bit_domain row
  rw [reconstructed_scope_keeps_the_full_roll_identity]
  exact ⟨by omega, by omega⟩

theorem the_known_scope_target_is_exactly_the_same_masked_row_key
    (row : RawRollRow) :
    (encodedRollScope row &&& 8191).toNat = directKey row := by
  exact congrArg BitVec.toNat (scope_ordinal_round_trip row)

/-- This is the bounded optional access to the same immutable row column.
The actual footprint is this list's length, not an independent supplied count. -/
def rowAt : List RawRollRow → Nat → Option RawRollRow
  | [], _ => none
  | row :: _, 0 => some row
  | _ :: rest, index + 1 => rowAt rest index

def keyAt (rows : List RawRollRow) (index : Nat) : Nat :=
  match rowAt rows index with
  | none => 0
  | some row => directKey row

private theorem row_at_some_is_a_member (rows : List RawRollRow)
    (index : Nat) (row : RawRollRow) (found : rowAt rows index = some row) :
    row ∈ rows := by
  induction rows generalizing index with
  | nil => simp [rowAt] at found
  | cons first rest ih =>
      cases index with
      | zero =>
          have same : first = row := Option.some.inj found
          exact List.mem_cons.mpr (Or.inl same.symm)
      | succ index =>
          exact List.mem_cons.mpr (Or.inr (ih index found))

private theorem row_at_some_is_in_range (rows : List RawRollRow)
    (index : Nat) (row : RawRollRow) (found : rowAt rows index = some row) :
    index < rows.length := by
  induction rows generalizing index with
  | nil => simp [rowAt] at found
  | cons first rest ih =>
      cases index with
      | zero => exact Nat.zero_lt_succ _
      | succ index => exact Nat.succ_lt_succ (ih index found)

private theorem in_range_has_its_actual_row (rows : List RawRollRow)
    (index : Nat) (bounded : index < rows.length) :
    ∃ row, rowAt rows index = some row := by
  induction rows generalizing index with
  | nil => simp at bounded
  | cons first rest ih =>
      cases index with
      | zero => exact ⟨first, rfl⟩
      | succ index =>
          have smaller : index < rest.length := by simpa using bounded
          obtain ⟨row, found⟩ := ih index smaller
          exact ⟨row, found⟩

private theorem key_of_actual_row (rows : List RawRollRow)
    (index : Nat) (row : RawRollRow) (found : rowAt rows index = some row) :
    keyAt rows index = directKey row := by
  simp only [keyAt, found]

def StrictKeys (count : Nat) (keys : Nat → Nat) : Prop :=
  ∀ first second, first < second → second < count → keys first < keys second

theorem checked_resident_order_gives_strict_indexed_keys
    (rows : List RawRollRow) (ordered : Ordered rows) :
    StrictKeys rows.length (keyAt rows) := by
  induction rows with
  | nil => intro first second before bound; simp at bound
  | cons row rest ih =>
      intro first second before bound
      cases first with
      | zero =>
          cases second with
          | zero => omega
          | succ second =>
              have smaller : second < rest.length := by simpa using bound
              obtain ⟨later, found⟩ := in_range_has_its_actual_row rest second smaller
              change directKey row < keyAt rest second
              rw [key_of_actual_row rest second later found]
              exact ordered.1 later (row_at_some_is_a_member rest second later found)
      | succ first =>
          cases second with
          | zero => omega
          | succ second =>
              change keyAt rest first < keyAt rest second
              exact ih ordered.2 first second
                (by simpa using before) (by simpa using bound)

private theorem key_order_reflects_index_order
    (count : Nat) (keys : Nat → Nat) (ordered : StrictKeys count keys)
    (first second : Nat) (firstBound : first < count) (_secondBound : second < count)
    (before : keys first < keys second) : first < second := by
  rcases Nat.lt_trichotomy first second with earlier | same | later
  · exact earlier
  · subst second
    exact False.elim (Nat.lt_irrefl _ before)
  · exact False.elim (Nat.lt_asymm before (ordered second first later firstBound))

private theorem equal_keys_have_equal_indices
    (count : Nat) (keys : Nat → Nat) (ordered : StrictKeys count keys)
    (first second : Nat) (firstBound : first < count) (secondBound : second < count)
    (same : keys first = keys second) : first = second := by
  rcases Nat.lt_trichotomy first second with earlier | equal | later
  · have strict := ordered first second earlier secondBound
    rw [same] at strict
    exact False.elim (Nat.lt_irrefl _ strict)
  · exact equal
  · have strict := ordered second first later firstBound
    rw [same] at strict
    exact False.elim (Nat.lt_irrefl _ strict)

/-- Exact low/high comparison control flow, with fuel for the finite model.
The invariant proof below establishes that length-sized fuel cannot run out
while looking up an actually present key. No fuel is introduced in Rust. -/
def binarySearch (keys : Nat → Nat) (target : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, low, high =>
      if low < high then
        let middle := low + (high - low) / 2
        if keys middle < target then binarySearch keys target fuel (middle + 1) high
        else if target < keys middle then binarySearch keys target fuel low middle
        else some middle
      else none

theorem bounded_loop_arithmetic_cannot_wrap_a_supported_usize
    (count low high : Nat) (columnBound : count ≤ 65535)
    (opened : low < high) (limit : high ≤ count) :
    let middle := low + (high - low) / 2
    low ≤ middle ∧ middle < high ∧ middle + 1 ≤ high ∧
      high - low ≤ 65535 ∧ middle ≤ 65535 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem search_recovers_the_present_slot
    (count : Nat) (keys : Nat → Nat) (ordered : StrictKeys count keys)
    (wanted : Nat) (fuel : Nat) :
    ∀ low high, low ≤ wanted → wanted < high → high ≤ count → high - low ≤ fuel →
      binarySearch keys (keys wanted) fuel low high = some wanted := by
  induction fuel with
  | zero =>
      intro low high lower upper limit enough
      have impossible : False := by omega
      exact False.elim impossible
  | succ fuel ih =>
      intro low high lower upper limit enough
      have openInterval : low < high := by omega
      let middle := low + (high - low) / 2
      have middleLower : low ≤ middle := by dsimp only [middle]; omega
      have middleUpper : middle < high := by dsimp only [middle]; omega
      have middleBound : middle < count := Nat.lt_of_lt_of_le middleUpper limit
      have wantedBound : wanted < count := Nat.lt_of_lt_of_le upper limit
      change (if low < high then
        let middle := low + (high - low) / 2
        if keys middle < keys wanted then
          binarySearch keys (keys wanted) fuel (middle + 1) high
        else if keys wanted < keys middle then
          binarySearch keys (keys wanted) fuel low middle
        else some middle
        else none) = some wanted
      rw [if_pos openInterval]
      change (if keys middle < keys wanted then
        binarySearch keys (keys wanted) fuel (middle + 1) high
        else if keys wanted < keys middle then
          binarySearch keys (keys wanted) fuel low middle
        else some middle) = some wanted
      by_cases before : keys middle < keys wanted
      · rw [if_pos before]
        have beforeIndex := key_order_reflects_index_order count keys ordered
          middle wanted middleBound wantedBound before
        exact ih (middle + 1) high (by omega) upper limit (by omega)
      · rw [if_neg before]
        by_cases after : keys wanted < keys middle
        · rw [if_pos after]
          have afterIndex := key_order_reflects_index_order count keys ordered
            wanted middle wantedBound middleBound after
          exact ih low middle lower afterIndex (by omega) (by omega)
        · rw [if_neg after]
          have sameKey : keys middle = keys wanted := by omega
          exact congrArg some
            (equal_keys_have_equal_indices count keys ordered
              middle wanted middleBound wantedBound sameKey)

theorem the_actual_binary_lookup_returns_the_original_slot
    (rows : List RawRollRow) (ordered : Ordered rows)
    (slot : Nat) (bounded : slot < rows.length) :
    binarySearch (keyAt rows) (keyAt rows slot) rows.length 0 rows.length = some slot := by
  exact search_recovers_the_present_slot rows.length (keyAt rows)
    (checked_resident_order_gives_strict_indexed_keys rows ordered)
    slot rows.length 0 rows.length (Nat.zero_le _) bounded (Nat.le_refl _) (by omega)

theorem checked_range_conversion_preserves_local_event_bounds
    (eventCount : Nat) (row : RawRollRow) (bounded : eventCount ≤ 65535)
    (valid : rowValid eventCount row = true) :
    (UInt16.ofNat (eventStart row)).toNat = eventStart row ∧
    (UInt16.ofNat (eventStart row + eventLength row)).toNat =
      eventStart row + eventLength row ∧
    eventStart row ≤ eventStart row + eventLength row := by
  unfold rowValid at valid
  have finish : eventStart row + eventLength row ≤ eventCount :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  have firstSmall : eventStart row < UInt16.size := by
    change eventStart row < 65536
    omega
  have finishSmall : eventStart row + eventLength row < UInt16.size := by
    change eventStart row + eventLength row < 65536
    omega
  exact ⟨UInt16.toNat_ofNat_of_lt' firstSmall,
    UInt16.toNat_ofNat_of_lt' finishSmall, by omega⟩

def localEventRowSet (row : RawRollRow) : Result (Option (UInt16 × UInt16)) :=
  if row.eventRange.toNat = 4294967295 then .ok none
  else if eventStart row ≤ 65535 ∧ eventStart row + eventLength row ≤ 65535 ∧
      eventStart row ≤ eventStart row + eventLength row then
    .ok (some (UInt16.ofNat (eventStart row),
      UInt16.ofNat (eventStart row + eventLength row)))
  else .error .invariant

theorem checked_local_event_row_set_conversion_succeeds
    (eventCount : Nat) (row : RawRollRow) (bounded : eventCount ≤ 65535)
    (valid : rowValid eventCount row = true) :
    localEventRowSet row = .ok (some
      (UInt16.ofNat (eventStart row), UInt16.ofNat (eventStart row + eventLength row))) := by
  unfold rowValid at valid
  have finish : eventStart row + eventLength row ≤ eventCount :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  have notSentinelFlag : (row.eventRange.toNat != 4294967295) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).2
  have notSentinel : row.eventRange.toNat ≠ 4294967295 := by
    intro same
    rw [same] at notSentinelFlag
    change false = true at notSentinelFlag
    cases notSentinelFlag
  have rangeFits : eventStart row ≤ 65535 ∧
      eventStart row + eventLength row ≤ 65535 ∧
      eventStart row ≤ eventStart row + eventLength row :=
    ⟨by omega, by omega, by omega⟩
  simp only [localEventRowSet, if_neg notSentinel, if_pos rangeFits]

def decodedRowAt (eventCount : Nat) (rows : List RawRollRow) (slot : Nat) :
    Result (Option RawRollRow) :=
  match rowAt rows slot with
  | none => .ok none
  | some row =>
      if rowValid eventCount row then .ok (some row) else .error .invariant

/-- Both source versions keep this first full decode and exact range conversion.
Only the subsequent reverse lookup and second full decode are removed. -/
def checkedRowAt (eventCount : Nat) (rows : List RawRollRow) (slot : Nat) :
    Result (Option RawRollRow) :=
  match decodedRowAt eventCount rows slot with
  | .error fault => .error fault
  | .ok none => .ok none
  | .ok (some row) =>
      match localEventRowSet row with
      | .error fault => .error fault
      | .ok none => .ok none
      | .ok (some _) => .ok (some row)

def oldMinimumAt (eventCount : Nat) (rows : List RawRollRow) (slot : Nat) :
    Result (Option (BitVec 16 × Bool)) :=
  match checkedRowAt eventCount rows slot with
  | .error fault => .error fault
  | .ok none => .ok none
  | .ok (some row) =>
      match binarySearch (keyAt rows) (directKey row) rows.length 0 rows.length with
      | none => .ok (some (encodedRollScope row, false))
      | some recovered =>
          match decodedRowAt eventCount rows recovered with
          | .error fault => .error fault
          | .ok none => .ok (some (encodedRollScope row, false))
          | .ok (some again) => .ok (some (encodedRollScope row, minimum again))

def reusedMinimumAt (eventCount : Nat) (rows : List RawRollRow) (slot : Nat) :
    Result (Option (BitVec 16 × Bool)) :=
  match checkedRowAt eventCount rows slot with
  | .error fault => .error fault
  | .ok none => .ok none
  | .ok (some row) => .ok (some (encodedRollScope row, minimum row))

theorem inverse_lookup_and_immutable_row_reuse_keep_every_getter_result
    (eventCount : Nat) (rows : List RawRollRow)
    (bounded : eventCount ≤ 65535)
    (valid : RowsValid eventCount rows) (ordered : Ordered rows) (slot : Nat) :
    oldMinimumAt eventCount rows slot = reusedMinimumAt eventCount rows slot := by
  cases found : rowAt rows slot with
  | none => simp only [oldMinimumAt, reusedMinimumAt, checkedRowAt, decodedRowAt, found]
  | some row =>
      have rowValid := valid row (row_at_some_is_a_member rows slot row found)
      have range := checked_local_event_row_set_conversion_succeeds
        eventCount row bounded rowValid
      have recovered : binarySearch (keyAt rows) (directKey row)
          rows.length 0 rows.length = some slot := by
        simpa only [key_of_actual_row rows slot row found] using
          the_actual_binary_lookup_returns_the_original_slot rows ordered slot
            (row_at_some_is_in_range rows slot row found)
      simp only [oldMinimumAt, reusedMinimumAt, checkedRowAt, decodedRowAt, found,
        rowValid, ↓reduceIte, range, recovered]

theorem every_constructor_published_image_keeps_the_whole_minimum_function
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow)
    (accepted : acceptedImage columnFits remainingChecks eventCount expected rows = true) :
    oldMinimumAt eventCount rows = reusedMinimumAt eventCount rows := by
  have sealed := the_complete_constructor_keeps_bounds_validity_and_order
    columnFits remainingChecks eventCount expected rows accepted
  funext slot
  exact inverse_lookup_and_immutable_row_reuse_keep_every_getter_result
    eventCount rows sealed.1 sealed.2.1 sealed.2.2 slot

abbrev Getter := Nat → Result (Option (BitVec 16 × Bool))
abbrev Continuation (State : Type) := BitVec 16 → State → Result (Option Nat × State)

/-- State may contain all callback replies and its full observation log.
The old and new immutable getter prologues introduce no state transition. -/
def visitSlot (State : Type) (getter : Getter) (continuation : Continuation State)
    (slot : Nat) (state : State) : Result (Option Nat × State) :=
  match getter slot with
  | .error fault => .error fault
  | .ok none => .error .invariant
  | .ok (some (scope, allowsEmpty)) =>
      if allowsEmpty then continuation scope state else .ok (none, state)

/-- One literal lazy filter_map next operation, including the unconsumed suffix
and the callback state when a caller stops immediately after a yielded row. -/
def nextCandidate (State : Type)
    (visit : Nat → State → Result (Option Nat × State)) :
    List Nat → State → Result (Option Nat × List Nat × State)
  | [], state => .ok (none, [], state)
  | slot :: rest, state =>
      match visit slot state with
      | .error fault => .error fault
      | .ok (some candidate, nextState) => .ok (some candidate, rest, nextState)
      | .ok (none, nextState) => nextCandidate State visit rest nextState

theorem constructor_published_slot_reuse_keeps_the_stateful_continuation
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow)
    (accepted : acceptedImage columnFits remainingChecks eventCount expected rows = true)
    (State : Type) (continuation : Continuation State) :
    visitSlot State (oldMinimumAt eventCount rows) continuation =
      visitSlot State (reusedMinimumAt eventCount rows) continuation := by
  rw [every_constructor_published_image_keeps_the_whole_minimum_function
    columnFits remainingChecks eventCount expected rows accepted]

theorem each_lazy_next_keeps_candidate_unconsumed_suffix_and_callback_state
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow)
    (accepted : acceptedImage columnFits remainingChecks eventCount expected rows = true)
    (State : Type) (continuation : Continuation State) (slots : List Nat) (state : State) :
    nextCandidate State (visitSlot State (oldMinimumAt eventCount rows) continuation) slots state =
      nextCandidate State (visitSlot State (reusedMinimumAt eventCount rows) continuation) slots state := by
  rw [constructor_published_slot_reuse_keeps_the_stateful_continuation
    columnFits remainingChecks eventCount expected rows accepted State continuation]

abbrev Next (State : Type) :=
  List Nat → State → Result (Option Nat × List Nat × State)

/-- A consumer may stop after any finite number of yielded candidates. Returning
the exact remaining slots makes the stopping boundary observable as well. -/
def observeFirst (State : Type) (next : Next State) :
    Nat → List Nat → State → Result (List Nat × List Nat × State)
  | 0, slots, state => .ok ([], slots, state)
  | limit + 1, slots, state =>
      match next slots state with
      | .error fault => .error fault
      | .ok (none, remaining, finalState) => .ok ([], remaining, finalState)
      | .ok (some candidate, remaining, nextState) =>
          match observeFirst State next limit remaining nextState with
          | .error fault => .error fault
          | .ok (tail, suffix, finalState) => .ok (candidate :: tail, suffix, finalState)

theorem every_finite_early_stop_keeps_order_remaining_slots_and_observations
    (columnFits remainingChecks : Bool) (eventCount : Nat)
    (expected : List ExpectedEntry) (rows : List RawRollRow)
    (accepted : acceptedImage columnFits remainingChecks eventCount expected rows = true)
    (State : Type) (continuation : Continuation State)
    (limit : Nat) (slots : List Nat) (state : State) :
    observeFirst State
        (nextCandidate State (visitSlot State (oldMinimumAt eventCount rows) continuation))
        limit slots state =
      observeFirst State
        (nextCandidate State (visitSlot State (reusedMinimumAt eventCount rows) continuation))
        limit slots state := by
  rw [constructor_published_slot_reuse_keeps_the_stateful_continuation
    columnFits remainingChecks eventCount expected rows accepted State continuation]

def duplicateRows : List RawRollRow :=
  [⟨8192, 1, 4294967295⟩, ⟨0, 65537, 4294967295⟩]

def descendingRows : List RawRollRow :=
  [⟨8193, 1, 4294967295⟩, ⟨0, 65537, 4294967295⟩]

theorem per_row_validity_alone_does_not_justify_reusing_a_duplicate_slot :
    duplicateRows.all (rowValid 2) = true ∧
    keyCheck none duplicateRows = false ∧
    oldMinimumAt 2 duplicateRows 0 ≠ reusedMinimumAt 2 duplicateRows 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro same
  have impossible : (false : Bool) = true :=
    congrArg (fun value : Result (Option (BitVec 16 × Bool)) =>
      match value with
      | .ok (some (_, flag)) => flag
      | _ => false) same
  cases impossible

theorem per_row_validity_alone_does_not_justify_reusing_a_descending_slot :
    descendingRows.all (rowValid 2) = true ∧
    keyCheck none descendingRows = false ∧
    oldMinimumAt 2 descendingRows 0 ≠ reusedMinimumAt 2 descendingRows 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro same
  have impossible : (false : Bool) = true :=
    congrArg (fun value : Result (Option (BitVec 16 × Bool)) =>
      match value with
      | .ok (some (_, flag)) => flag
      | _ => false) same
  cases impossible

end Hibana.ResidentRollSlotReuse
