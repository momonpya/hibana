import Hibana.ConstructiveScopeCodec
import Hibana.MarkerQueryHoist
set_option autoImplicit false

namespace Hibana.RouteSlotSupport

/-!
The successful kind/extent writes in SourceOrderIndex::from_bytes. A decoded
marker is absent or carries its complete kind and local ordinal. The original
range and nesting checks can reject additional traces; they do not write kind
bytes and therefore do not weaken these necessary acceptance invariants.
This model does not assume a marker-to-row support certificate.
-/

abbrev Kind := Nat

structure Scope where
  kind : Kind
  slot : Nat
  deriving DecidableEq

abbrev Marker := Option Scope

structure Index where
  kinds : Nat → Option Kind
  extent : Nat

def initial : Index := ⟨fun _ => none, 0⟩

def write (state : Index) (scope : Scope) : Index := {
  kinds := fun slot => if slot = scope.slot then some scope.kind else state.kinds slot
  extent := max state.extent (scope.slot + 1)
}

def Compatible (state : Index) (scope : Scope) : Prop :=
  state.kinds scope.slot = none ∨ state.kinds scope.slot = some scope.kind

instance (state : Index) (scope : Scope) : Decidable (Compatible state scope) := by
  unfold Compatible
  infer_instance

/-- Each present constructor marker writes its kind only after the same-slot
kind compatibility and decoded local-ordinal bounds have been checked. -/
inductive AcceptedPrefix : List Marker → Index → Prop where
  | empty : AcceptedPrefix [] initial
  | absent {markers : List Marker} {state : Index} :
      AcceptedPrefix markers state → AcceptedPrefix (markers ++ [none]) state
  | present {markers : List Marker} {state : Index} (scope : Scope) :
      AcceptedPrefix markers state → Compatible state scope → scope.kind ≤ 2 → scope.slot < 8192 →
      AcceptedPrefix (markers ++ [some scope]) (write state scope)

theorem scope_at_same_slot_has_exact_kind (scope : Scope) (kind : Kind) :
    (some (Scope.mk kind scope.slot) : Marker) = some scope ↔ kind = scope.kind := by
  cases scope
  simp

theorem accepted_prefix_derives_kind_support (markers : List Marker) (state : Index)
    (accepted : AcceptedPrefix markers state) :
    ∀ slot kind, state.kinds slot = some kind ↔ some (Scope.mk kind slot) ∈ markers := by
  induction accepted with
  | empty => simp [initial]
  | absent accepted ih =>
      intro slot kind
      simpa only [List.mem_append, List.mem_singleton, Option.some_ne_none,
        or_false] using ih slot kind
  | @present markers state scope accepted compatible kindBound bounded ih =>
      intro slot kind
      by_cases same : slot = scope.slot
      · subst slot
        have old := ih scope.slot kind
        have sameScope : Scope.mk kind scope.slot = scope ↔ kind = scope.kind := by
          cases scope
          simp
        rcases compatible with empty | matching
        · have absent : some (Scope.mk kind scope.slot) ∉ markers := by
            intro member
            have impossible := old.mpr member
            rw [empty] at impossible
            cases impossible
          simpa only [write, ↓reduceIte, Option.some.injEq, List.mem_append,
            List.mem_singleton, absent, false_or, sameScope]
            using (eq_comm : scope.kind = kind ↔ kind = scope.kind)
        · have oldSame : some (Scope.mk kind scope.slot) ∈ markers ↔ kind = scope.kind := by
            rw [← old, matching]
            simp only [Option.some.injEq, eq_comm]
          simpa only [write, ↓reduceIte, Option.some.injEq, List.mem_append,
            List.mem_singleton, oldSame, sameScope, or_self]
            using (eq_comm : scope.kind = kind ↔ kind = scope.kind)
      · have different : (some (Scope.mk kind slot) : Marker) ≠ some scope := by
          intro equal
          exact same (congrArg Scope.slot (Option.some.inj equal))
        simpa only [write, same, ↓reduceIte, List.mem_append, List.mem_singleton,
          different, or_false] using ih slot kind

theorem accepted_marker_is_below_final_extent (markers : List Marker) (state : Index)
    (accepted : AcceptedPrefix markers state) :
    ∀ scope, some scope ∈ markers → scope.slot < state.extent := by
  induction accepted with
  | empty => simp
  | absent accepted ih =>
      intro scope member
      exact ih scope (by simpa using member)
  | @present markers state added accepted compatible kindBound bounded ih =>
      intro scope member
      rcases List.mem_append.mp member with old | fresh
      · exact Nat.lt_of_lt_of_le (ih scope old) (Nat.le_max_left _ _)
      · have same : scope = added := Option.some.inj (List.mem_singleton.mp fresh)
        subst scope
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

theorem accepted_extent_fits_the_local_ordinal_domain
    (markers : List Marker) (state : Index) (accepted : AcceptedPrefix markers state) :
    state.extent ≤ 8192 := by
  induction accepted with
  | empty => simp [initial]
  | absent accepted ih => exact ih
  | present scope accepted compatible kindBound bounded ih =>
      exact Nat.max_le.mpr ⟨ih, by omega⟩

theorem route_kind_is_never_an_unwritten_hole (markers : List Marker) (state : Index)
    (accepted : AcceptedPrefix markers state) (slot : Nat)
    (route : state.kinds slot = some 0) : slot < state.extent := by
  exact accepted_marker_is_below_final_extent markers state accepted ⟨0, slot⟩
    ((accepted_prefix_derives_kind_support markers state accepted slot 0).mp route)

def markerQuery (markers : List Marker) (predicate : Nat → Bool) : Bool :=
  markers.all fun marker => match marker with
    | none => true
    | some scope => if scope.kind = 0 then predicate scope.slot else true

def rowQuery (state : Index) (predicate : Nat → Bool) : Bool :=
  (List.range state.extent).all fun slot =>
    if state.kinds slot = some 0 then predicate slot else true

theorem marker_query_is_exactly_route_membership
    (markers : List Marker) (predicate : Nat → Bool) :
    markerQuery markers predicate = true ↔
      ∀ slot, some (Scope.mk 0 slot) ∈ markers → predicate slot = true := by
  constructor
  · intro all slot member
    have checked := List.all_eq_true.mp all (some (Scope.mk 0 slot)) member
    simpa using checked
  · intro routes
    apply List.all_eq_true.mpr
    intro marker member
    cases marker with
    | none => rfl
    | some scope =>
        rcases scope with ⟨kind, slot⟩
        by_cases route : kind = 0
        · subst kind
          simpa only [↓reduceIte] using routes slot member
        · simp only [route, ↓reduceIte]

theorem source_row_scan_equals_the_original_marker_scan
    (markers : List Marker) (state : Index) (accepted : AcceptedPrefix markers state)
    (predicate : Nat → Bool) : rowQuery state predicate = markerQuery markers predicate := by
  apply Bool.eq_iff_iff.mpr
  rw [marker_query_is_exactly_route_membership]
  constructor
  · intro checked slot member
    have bounded := accepted_marker_is_below_final_extent markers state accepted
      ⟨0, slot⟩ member
    have route := (accepted_prefix_derives_kind_support markers state accepted slot 0).mpr member
    have answer := List.all_eq_true.mp checked slot (List.mem_range.mpr bounded)
    simpa only [route, ↓reduceIte] using answer
  · intro checked
    apply List.all_eq_true.mpr
    intro slot bounded
    by_cases route : state.kinds slot = some 0
    · have member := (accepted_prefix_derives_kind_support markers state accepted slot 0).mp route
      simpa only [route, ↓reduceIte] using checked slot member
    · simp only [route, ↓reduceIte]

def boundedQuery (markers : List Marker) (state : Index) (predicate : Nat → Bool) : Bool :=
  if state.extent ≤ markers.length then rowQuery state predicate else markerQuery markers predicate

theorem sparse_fallback_preserves_the_same_result
    (markers : List Marker) (state : Index) (accepted : AcceptedPrefix markers state)
    (predicate : Nat → Bool) :
    boundedQuery markers state predicate = markerQuery markers predicate := by
  unfold boundedQuery
  split
  · exact source_row_scan_equals_the_original_marker_scan markers state accepted predicate
  · rfl

theorem sparse_fallback_never_increases_the_iteration_bound
    (markerCount extent : Nat) :
    (if extent ≤ markerCount then extent else markerCount) ≤ markerCount := by
  split <;> omega

/-! Physical decoding uses the existing exact u16 ScopeId model. -/

def localOrdinal (raw : UInt16) : Nat := raw.toNat &&& 8191

theorem local_ordinal_mask_is_the_actual_thirteen_bit_remainder (raw : UInt16) :
    localOrdinal raw = raw.toNat % 8192 := by
  simpa only [localOrdinal, show 2 ^ 13 - 1 = 8191 from rfl,
    show 2 ^ 13 = 8192 from rfl] using
    ConstructiveScopeCodec.mask_by_explicit_bits raw.toNat 13

theorem every_decoded_local_ordinal_fits_the_constructor (raw : UInt16) :
    localOrdinal raw < 8192 := by
  rw [local_ordinal_mask_is_the_actual_thirteen_bit_remainder]
  exact Nat.mod_lt _ (by decide)

def wordMarker (raw : UInt16) : Option Marker :=
  match MarkerQueryHoist.decodeScope raw with
  | none => none
  | some decoded =>
      if decoded.raw.toNat = 65535 then some none
      else some (some ⟨MarkerQueryHoist.packedKind decoded.raw, localOrdinal decoded.raw⟩)

theorem exact_absent_sentinel_is_skipped : wordMarker 65535 = some none := by
  rfl

theorem accepted_nonabsent_scope_has_clear_reserved_bit_and_valid_kind
    (raw : UInt16) (scope : MarkerQueryHoist.ScopeId)
    (decoded : MarkerQueryHoist.decodeScope raw = some scope)
    (nonabsent : raw.toNat ≠ 65535) :
    raw.toNat &&& 32768 = 0 ∧ MarkerQueryHoist.packedKind raw ≤ 2 := by
  have clear : raw.toNat &&& 32768 = 0 := by
    by_cases zero : raw.toNat &&& 32768 = 0
    · exact zero
    · simp [MarkerQueryHoist.decodeScope, nonabsent, zero] at decoded
  have kind : MarkerQueryHoist.packedKind raw ≤ 2 := by
    by_cases bounded : MarkerQueryHoist.packedKind raw ≤ 2
    · exact bounded
    · simp [MarkerQueryHoist.decodeScope, nonabsent, clear, bounded] at decoded
  exact ⟨clear, kind⟩

theorem decoded_present_word_derives_all_typed_marker_fields
    (raw : UInt16) (scope : Scope) (decoded : wordMarker raw = some (some scope)) :
    scope.slot < 8192 ∧ scope.kind ≤ 2 ∧
      scope.slot = localOrdinal raw ∧ scope.kind = MarkerQueryHoist.packedKind raw ∧
      raw.toNat &&& 32768 = 0 := by
  cases original : MarkerQueryHoist.decodeScope raw with
  | none => simp [wordMarker, original] at decoded
  | some checked =>
      have fullRaw := MarkerQueryHoist.decoded_scope_keeps_full_raw raw checked original
      by_cases absent : raw.toNat = 65535
      · simp [wordMarker, original, fullRaw, absent] at decoded
      · have same : Scope.mk (MarkerQueryHoist.packedKind raw) (localOrdinal raw) = scope := by
          simpa only [wordMarker, original, fullRaw, absent, ↓reduceIte,
            Option.some.injEq] using decoded
        cases same
        have validity := accepted_nonabsent_scope_has_clear_reserved_bit_and_valid_kind
          raw checked original absent
        exact ⟨every_decoded_local_ordinal_fits_the_constructor raw,
          validity.2, rfl, rfl, validity.1⟩

theorem zero_kind_and_clear_reserved_bit_determine_the_full_route_key
    (raw : UInt16) (clear : raw.toNat &&& 32768 = 0)
    (kind : MarkerQueryHoist.packedKind raw = 0) : raw.toNat < 8192 := by
  have bit13 : raw.toNat.testBit 13 = false := by
    have checked := congrArg (fun value : Nat => value.testBit 0) kind
    simpa only [MarkerQueryHoist.packedKind, Nat.testBit_and, Nat.testBit_shiftRight,
      show (3 : Nat).testBit 0 = true from rfl, Bool.and_true, Nat.add_zero,
      Nat.zero_testBit] using checked
  have bit14 : raw.toNat.testBit 14 = false := by
    have checked := congrArg (fun value : Nat => value.testBit 1) kind
    simpa only [MarkerQueryHoist.packedKind, Nat.testBit_and, Nat.testBit_shiftRight,
      show (3 : Nat).testBit 1 = true from rfl, Bool.and_true,
      show 13 + 1 = 14 from rfl, Nat.zero_testBit] using checked
  have bit15 : raw.toNat.testBit 15 = false := by
    have checked := congrArg (fun value : Nat => value.testBit 15) clear
    simpa only [Nat.testBit_and, show (32768 : Nat).testBit 15 = true from rfl,
      Bool.and_true, Nat.zero_testBit] using checked
  change raw.toNat < 2 ^ 13
  apply Nat.lt_pow_two_of_testBit raw.toNat
  intro bit lower
  by_cases at13 : bit = 13
  · simpa only [at13] using bit13
  by_cases at14 : bit = 14
  · simpa only [at14] using bit14
  by_cases at15 : bit = 15
  · simpa only [at15] using bit15
  have high : 16 ≤ bit := by omega
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le raw.toNat_lt (Nat.pow_le_pow_right Nat.zero_lt_two high))

theorem reconstructed_route_scope_is_the_original_full_u16_key
    (raw : UInt16) (scope : Scope) (decoded : wordMarker raw = some (some scope))
    (route : scope.kind = 0) : UInt16.ofNat scope.slot = raw := by
  obtain ⟨small, valid, slot, kind, clear⟩ :=
    decoded_present_word_derives_all_typed_marker_fields raw scope decoded
  have rawSmall := zero_kind_and_clear_reserved_bit_determine_the_full_route_key
    raw clear (kind.symm.trans route)
  have same : scope.slot = raw.toNat := by
    rw [slot, local_ordinal_mask_is_the_actual_thirteen_bit_remainder,
      Nat.mod_eq_of_lt rawSmall]
  rw [same, UInt16.ofNat_toNat]

def advanceMarker (capacity : Nat) (state : Index) : Marker → Option Index
  | none => some state
  | some scope =>
      if scope.slot < capacity then
        if Compatible state scope then some (write state scope) else none
      else none

theorem physical_decoding_and_checked_write_derive_the_typed_prefix
    (capacity : Nat) (markers : List Marker) (state next : Index)
    (accepted : AcceptedPrefix markers state) (raw : UInt16) (marker : Marker)
    (decoded : wordMarker raw = some marker)
    (advanced : advanceMarker capacity state marker = some next) :
    AcceptedPrefix (markers ++ [marker]) next := by
  cases marker with
  | none =>
      have same : state = next := Option.some.inj advanced
      cases same
      exact AcceptedPrefix.absent accepted
  | some scope =>
      have fields := decoded_present_word_derives_all_typed_marker_fields raw scope decoded
      simp only [advanceMarker] at advanced
      split at advanced
      · split at advanced
        · rename_i compatible
          have same : write state scope = next := Option.some.inj advanced
          cases same
          exact AcceptedPrefix.present scope accepted compatible fields.2.1 fields.1
        · cases advanced
      · cases advanced

def foldRaw (capacity : Nat) (state : Index) : List UInt16 → Option (Index × List Marker)
  | [] => some (state, [])
  | raw :: rest =>
      match wordMarker raw with
      | none => none
      | some marker =>
          match advanceMarker capacity state marker with
          | none => none
          | some next =>
              match foldRaw capacity next rest with
              | none => none
              | some (final, markers) => some (final, marker :: markers)

theorem successful_raw_loop_derives_accepted_prefix
    (capacity : Nat) (words : List UInt16) (prior : List Marker) (state final : Index)
    (markers : List Marker) (accepted : AcceptedPrefix prior state)
    (success : foldRaw capacity state words = some (final, markers)) :
    AcceptedPrefix (prior ++ markers) final := by
  induction words generalizing prior state final markers with
  | nil =>
      have same : (state, []) = (final, markers) := Option.some.inj success
      cases same
      simpa using accepted
  | cons raw rest ih =>
      cases decoded : wordMarker raw with
      | none => simp [foldRaw, decoded] at success
      | some marker =>
          cases advanced : advanceMarker capacity state marker with
          | none => simp [foldRaw, decoded, advanced] at success
          | some next =>
              cases tail : foldRaw capacity next rest with
              | none => simp [foldRaw, decoded, advanced, tail] at success
              | some result =>
                  rcases result with ⟨tailState, tailMarkers⟩
                  have same : (tailState, marker :: tailMarkers) = (final, markers) := by
                    simpa only [foldRaw, decoded, advanced, tail, Option.some.injEq] using success
                  cases same
                  have stepped := physical_decoding_and_checked_write_derive_the_typed_prefix
                    capacity prior state next accepted raw marker decoded advanced
                  have finished := ih (prior ++ [marker]) next final tailMarkers stepped tail
                  simpa only [List.append_assoc, List.singleton_append] using finished

theorem actual_raw_decode_and_write_loop_supplies_query_equivalence
    (capacity : Nat) (words : List UInt16) (state : Index) (markers : List Marker)
    (success : foldRaw capacity initial words = some (state, markers))
    (predicate : Nat → Bool) :
    boundedQuery markers state predicate = markerQuery markers predicate := by
  have accepted := successful_raw_loop_derives_accepted_prefix capacity words [] initial state
    markers AcceptedPrefix.empty success
  exact sparse_fallback_preserves_the_same_result markers state (by simpa using accepted) predicate

theorem actual_source_extent_survives_its_u16_field
    (markers : List Marker) (state : Index) (accepted : AcceptedPrefix markers state) :
    (UInt16.ofNat state.extent).toNat = state.extent := by
  apply UInt16.toNat_ofNat_of_lt'
  have bounded := accepted_extent_fits_the_local_ordinal_domain markers state accepted
  change state.extent < 65536
  omega

end Hibana.RouteSlotSupport
