import Hibana.MarkerQueryHoist

set_option autoImplicit false

namespace Hibana.NullablePresenceFact

open Hibana.MarkerQueryHoist

/-!
The accompanying check receipts record whether this exact proposal was checked.

The runtime change proposed here adds one private immutable Boolean to the
sealed image, computed from that same image before publication. Constructor
acceptance is unchanged and still validates every scope, including a malformed
suffix after an earlier nullable marker. No cursor, visit or permission state
is stored. The Boolean reports exactly the previous raw-tag scan.

This imports the already checked MarkerQueryHoist source theorem and extends
it from decoded scan -> raw scan to raw scan -> stored immutable fact.
-/

def nullablePresence : List RawMarker → Bool
  | [] => false
  | marker :: rest => nullableBit marker.tag || nullablePresence rest

theorem raw_scan_returns_presence (markers : List RawMarker) :
    directHasNullable markers = .ok (nullablePresence markers) := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      cases bit : nullableBit marker.tag <;>
        simp [directHasNullable, nullablePresence, bit, ih]

theorem decoded_scan_returns_presence (markers : List RawMarker)
    (valid : ScopesValid markers) :
    decodedHasNullable markers = .ok (nullablePresence markers) := by
  rw [nullable_tag_only_scan_equal markers valid, raw_scan_returns_presence]

structure SealedImage where
  markers : List RawMarker
  nullableFact : Bool
  factExact : nullableFact = nullablePresence markers

/-- The marker list represents the immutable source bytes, not a runtime copy.
The equality field is proof-only; the Rust proposal stores just the Boolean. -/
def publish (columnFits remainingChecks : Bool) (markers : List RawMarker) :
    Option SealedImage :=
  if constructorAccepted columnFits remainingChecks markers then
    some ⟨markers, nullablePresence markers, rfl⟩
  else none

def query (image : SealedImage) : Bool := image.nullableFact

theorem sealed_query_is_exact (image : SealedImage) :
    query image = nullablePresence image.markers := image.factExact

theorem sealed_query_matches_raw_scan (image : SealedImage) :
    (.ok (query image) : Result Bool) = directHasNullable image.markers := by
  rw [raw_scan_returns_presence, sealed_query_is_exact]

def constructAndQuery (columnFits remainingChecks : Bool)
    (markers : List RawMarker) : Result Bool :=
  match publish columnFits remainingChecks markers with
  | none => .error .invariant
  | some image => .ok (query image)

theorem complete_constructor_query_is_unchanged
    (columnFits remainingChecks : Bool) (markers : List RawMarker) :
    constructThenQuery columnFits remainingChecks markers decodedHasNullable =
      constructAndQuery columnFits remainingChecks markers := by
  by_cases accepted : constructorAccepted columnFits remainingChecks markers = true
  · have valid := published_image_has_valid_scopes
      columnFits remainingChecks markers accepted
    simp [constructThenQuery, constructAndQuery, publish, accepted, query,
      decoded_scan_returns_presence markers valid]
  · simp [constructThenQuery, constructAndQuery, publish, accepted]

theorem current_raw_constructor_query_is_unchanged
    (columnFits remainingChecks : Bool) (markers : List RawMarker) :
    constructThenQuery columnFits remainingChecks markers directHasNullable =
      constructAndQuery columnFits remainingChecks markers := by
  by_cases accepted : constructorAccepted columnFits remainingChecks markers = true
  · simp [constructThenQuery, constructAndQuery, publish, accepted, query,
      raw_scan_returns_presence]
  · simp [constructThenQuery, constructAndQuery, publish, accepted]

theorem invalid_scope_still_prevents_publication
    (columnFits remainingChecks : Bool) (markers : List RawMarker)
    (marker : RawMarker) (member : marker ∈ markers)
    (invalid : decodeScope marker.rawScope = none) :
    publish columnFits remainingChecks markers = none := by
  have rejected := invalid_scope_rejected_before_any_query
    columnFits remainingChecks markers marker member invalid
  simp [publish, rejected]

/-- No early positive fact can bypass the full constructor's suffix check. -/
theorem invalid_suffix_rejected_after_any_prefix
    (columnFits remainingChecks : Bool) (earlier suffix : List RawMarker)
    (bad : RawMarker) (invalid : decodeScope bad.rawScope = none) :
    publish columnFits remainingChecks (earlier ++ bad :: suffix) = none := by
  exact invalid_scope_still_prevents_publication columnFits remainingChecks
    (earlier ++ bad :: suffix) bad (by simp) invalid

theorem column_rejection_still_prevents_publication
    (remainingChecks : Bool) (markers : List RawMarker) :
    publish false remainingChecks markers = none := by
  simp [publish, constructorAccepted, layout]

theorem remaining_rejection_still_prevents_publication
    (columnFits : Bool) (markers : List RawMarker) :
    publish columnFits false markers = none := by
  simp [publish, constructorAccepted]

/-- The old scan's marker-field reads; the constant query does not read markers.
This is an algorithmic count, not an elapsed-time benchmark. -/
def scanReads : List RawMarker → Nat
  | [] => 0
  | marker :: rest => 1 + if nullableBit marker.tag then 0 else scanReads rest

def queryMarkerReads (_image : SealedImage) : Nat := 0

theorem empty_image_presence_false : nullablePresence [] = false := rfl

theorem no_nullable_scan_reads_every_marker (markers : List RawMarker)
    (absent : nullablePresence markers = false) : scanReads markers = markers.length := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      cases bit : nullableBit marker.tag with
      | true => simp [nullablePresence, bit] at absent
      | false =>
          have absentRest : nullablePresence rest = false := by
            simpa [nullablePresence, bit] using absent
          simp [scanReads, bit, ih absentRest, Nat.add_comm]

theorem stored_query_reads_no_markers (image : SealedImage) :
    queryMarkerReads image = 0 := rfl

end Hibana.NullablePresenceFact
