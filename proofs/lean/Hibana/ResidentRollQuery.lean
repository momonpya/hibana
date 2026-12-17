import Hibana.MarkerQueryHoist
import Hibana.SourceRollGetterPrefilter
import Hibana.ResidentRollSlotReuse
import Hibana.ResidentRollEndReuse
import Hibana.SourceQueryMemo

set_option autoImplicit false

/-!
PROOF DRAFT 251 — NOT COMPILED OR ACCEPTED.
All proof bodies are now written; the original strict checker has not yet run.
The initial incomplete statement snapshot remains in history/draft01. No
canonical source is modified by this file. Frozen Rust is the adjacent exact
candidate251 patch, whose SHA-256 begins ae75c284.

The source constructor and the complete actor/resident projection checker are
the original accepted checks. No global marker uniqueness, lookup oracle, row
presence, nonempty source bound, or producer-only invariant is a premise.
The proof must derive the first-enter bit for each represented resident scope.

Source identities model the same immutable CompiledProgramRef pointer. A source
table gives every identity its immutable fields; equality of identities rewrites
the fields, rather than assuming that two independent source images agree.
Mismatched pointers do not read the resident descriptor. Invalid scope bytes and
non-Roll/absent queries produce no hint and keep the original lazy fallback.

Cache hits stay ahead of every hint read. Normal resident answers use the same
cache install as normal source answers, so exact cache contents can be compared.
The observable model includes arbitrary callback/progress state, ordered trace,
short circuit and invariant outcome. It excludes internal immutable load counts,
panic diagnostics/unwind hooks and elapsed time. No storage/layout field is added.
-/
namespace Hibana.ResidentRollQuery

abbrev Result (Value : Type) := MarkerQueryHoist.Result Value
abbrev RawMarker := MarkerQueryHoist.RawMarker
abbrev RawRollRow := RoleScopeKey.RawRollRow
abbrev ContextCache := SourceQueryMemo.ContextCache

def scopeWord (scope : BitVec 16) : UInt16 := ⟨scope⟩

/-- The actual tag-first/raw-kind-first source_roll_at_with_empty selector.
The source constructor below independently validates every raw scope. -/
def selectedMarker (marker : RawMarker) : ResidentRollEndReuse.Marker :=
  if MarkerQueryHoist.enterBit marker.tag &&
      (MarkerQueryHoist.packedKind marker.rawScope == 1) then
    some (marker.rawScope.toBitVec, MarkerQueryHoist.nullableBit marker.tag)
  else none

structure Source where
  markers : List RawMarker
  bounds : ResidentRollEndReuse.Bounds
  columnFits : Bool
  remainingChecks : Bool

structure Resident where
  counts : List Nat
  effects : List UInt16
  rows : List RawRollRow
  columnFits : Bool
  remainingChecks : Bool

/-- Exact factoring of the unchanged source publication and resident publication
checks. EndReuse's walk includes every selected enter, shared indexed bounds,
first==finish omission, complete row pairing and strict retained ordinal order. -/
def accepted (source : Source) (resident : Resident) : Bool :=
  MarkerQueryHoist.constructorAccepted source.columnFits source.remainingChecks source.markers &&
    ResidentRollEndReuse.completeConstructor resident.columnFits resident.remainingChecks
      resident.counts resident.effects source.bounds (source.markers.map selectedMarker)
      resident.rows

def sourceQuery (source : Source) (scope : UInt16) : Result Bool :=
  MarkerQueryHoist.directRollQuery source.markers ⟨scope⟩

/-- All guarded local lookups are the existing implementations. The third end
component of minimum_by_slot is a stored-u16 cast; SlotReuse's checked minimum
projection has the identical decode/range failure domain and scope/bit fields. -/
def residentHint (resident : Resident) (scope : UInt16) : Result (Option Bool) :=
  match MarkerQueryHoist.decodeScope scope with
  | none => .ok none
  | some decoded =>
      match MarkerQueryHoist.rollGate decoded with
      | .error error => .error error
      | .ok false => .ok none
      | .ok true =>
          match ResidentRollSlotReuse.binarySearch
              (ResidentRollSlotReuse.keyAt resident.rows)
              (decoded.raw.toNat &&& 8191) resident.rows.length 0 resident.rows.length with
          | none => .ok none
          | some slot =>
              match ResidentRollSlotReuse.reusedMinimumAt
                  resident.effects.length resident.rows slot with
              | .error _ => .error .invariant
              | .ok none => .ok none
              | .ok (some (fullScope, answer)) =>
                  if fullScope = scope.toBitVec then .ok (some answer) else .ok none

/-- Mismatched source pointers return before reading/querying resident rows. -/
def boundHint {Identity : Type} [DecidableEq Identity]
    (wanted residentProgram : Identity) (resident : Resident) (scope : UInt16) :
    Result (Option Bool) :=
  if wanted = residentProgram then residentHint resident scope else .ok none

def queryWithResident {Identity : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident) (scope : UInt16) : Result Bool :=
  match boundHint wanted residentProgram resident scope with
  | .error error => .error error
  | .ok none => sourceQuery (sources wanted) scope
  | .ok (some answer) => .ok answer

def cached (query : UInt16 → Result Bool) (cache : ContextCache) (scope : UInt16) :
    Result Bool × ContextCache :=
  let step := SourceQueryMemo.memo query SourceQueryMemo.rollSlot cache.rolls scope
  (step.1, { cache with rolls := step.2 })

def cachedWithResident {Identity : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident) (cache : ContextCache) (scope : UInt16) :
    Result Bool × ContextCache :=
  cached (queryWithResident sources wanted residentProgram resident) cache scope

def actionResult {Value : Type} : Result Value → NullableFieldProjection.Result Value
  | .error _ => .error .invariant
  | .ok value => .ok value

def cacheAction {State Trace : Type}
    (query : ContextCache → UInt16 → Result Bool × ContextCache) (scope : UInt16) :
    NullableFieldProjection.Action (State × ContextCache) Trace Bool :=
  fun state =>
    let step := query state.2 scope
    (actionResult step.1, (state.1, step.2), [])

open RoleScopeKey ResidentRollSlotReuse ResidentRollEndReuse

private def entryScan : List ExpectedEntry → BitVec 16 → Result Bool
  | [], _ => .error .invariant
  | entry :: rest, query =>
      if entry.scope = query then .ok entry.allowsEmpty else entryScan rest query

private def selectedScan : List Marker → BitVec 16 → Result Bool
  | [], _ => .error .invariant
  | none :: rest, query => selectedScan rest query
  | some (scope, answer) :: rest, query =>
      if scope = query then .ok answer else selectedScan rest query

private def NonemptyScope (counts : List Nat) (effects : List UInt16)
    (bounds : Bounds) (scope : BitVec 16) : Prop :=
  ∃ first middle stop, bounds scope = some (first, middle, stop) ∧
    constructorBound counts effects first ≠ constructorBound counts effects stop

private theorem accepted_facts (source : Source) (resident : Resident)
    (checked : accepted source resident = true) :
    MarkerQueryHoist.ScopesValid source.markers ∧
      ∃ entries,
        projectedEntries resident.counts resident.effects source.bounds
          (source.markers.map selectedMarker) = .ok entries ∧
        projectionCheck resident.effects.length none entries resident.rows = true ∧
        resident.effects.length ≤ 65535 ∧
        RowsValid resident.effects.length resident.rows ∧ Ordered resident.rows := by
  have both :
      MarkerQueryHoist.constructorAccepted source.columnFits source.remainingChecks source.markers = true ∧
      completeConstructor resident.columnFits resident.remainingChecks resident.counts
        resident.effects source.bounds (source.markers.map selectedMarker) resident.rows = true := by
    simpa only [accepted, Bool.and_eq_true] using checked
  refine ⟨MarkerQueryHoist.published_image_has_valid_scopes
    source.columnFits source.remainingChecks source.markers both.1, ?_⟩
  have fields : decide (resident.counts.length ≤ 65535 / 9) = true ∧
      actorCheck resident.counts resident.effects = true ∧
      (match projectedEntries resident.counts resident.effects source.bounds
          (source.markers.map selectedMarker) with
        | .error _ => false
        | .ok entries => acceptedImage resident.columnFits resident.remainingChecks
            resident.effects.length entries resident.rows) = true := by
    simpa only [completeConstructor, Bool.and_eq_true] using both.2
  cases generated : projectedEntries resident.counts resident.effects source.bounds
      (source.markers.map selectedMarker) with
  | error fault => simp only [generated] at fields; cases fields.2.2
  | ok entries =>
      have sealed : acceptedImage resident.columnFits resident.remainingChecks
          resident.effects.length entries resident.rows = true := by
        simpa only [generated] using fields.2.2
      have components : resident.columnFits = true ∧
          decide (resident.effects.length ≤ 65535) = true ∧
          decide (resident.rows.length ≤ 65535) = true ∧
          projectionCheck resident.effects.length none entries resident.rows = true ∧
          resident.remainingChecks = true := by
        simpa only [acceptedImage, Bool.and_eq_true] using sealed
      have valid := the_complete_constructor_keeps_bounds_validity_and_order
        resident.columnFits resident.remainingChecks resident.effects.length entries resident.rows sealed
      exact ⟨entries, rfl, components.2.2.2.1, valid.1, valid.2.1, valid.2.2⟩

private theorem projection_pairs_every_row
    (eventCount : Nat) (expected : List ExpectedEntry) :
    ∀ previous rows, projectionCheck eventCount previous expected rows = true →
      ∀ row ∈ rows, ∃ entry ∈ expected, expectedMatches row entry = true := by
  induction expected with
  | nil =>
      intro previous rows checked row member
      cases rows with
      | nil => cases member
      | cons first rest => simp [projectionCheck] at checked
  | cons entry entries ih =>
      intro previous rows checked row member
      cases rows with
      | nil => cases member
      | cons first rest =>
          have fields : rowValid eventCount first = true ∧ expectedMatches first entry = true ∧
              afterPrevious previous first = true ∧
              projectionCheck eventCount (some (directKey first)) entries rest = true := by
            simpa only [projectionCheck, Bool.and_eq_true] using checked
          rcases List.mem_cons.mp member with head | later
          · subst row
            exact ⟨entry, List.mem_cons.mpr (Or.inl rfl), fields.2.1⟩
          · obtain ⟨matched, present, same⟩ := ih (some (directKey first)) rest fields.2.2.2 row later
            exact ⟨matched, List.mem_cons.mpr (Or.inr present), same⟩

private theorem generated_entries_have_the_shared_nonempty_projection
    (counts : List Nat) (effects : List UInt16) (bounds : Bounds) (markers : List Marker) :
    ∀ entries, projectedEntries counts effects bounds markers = .ok entries →
      ∀ entry ∈ entries, NonemptyScope counts effects bounds entry.scope := by
  induction markers with
  | nil =>
      intro entries generated entry member
      have empty : entries = [] := (Except.ok.inj generated).symm
      subst entries
      cases member
  | cons marker rest ih =>
      intro entries generated entry member
      cases marker with
      | none => exact ih entries generated entry member
      | some marker =>
          rcases marker with ⟨scope, answer⟩
          cases found : bounds scope with
          | none => simp only [projectedEntries, found] at generated; cases generated
          | some extent =>
              rcases extent with ⟨first, middle, stop⟩
              dsimp only [projectedEntries] at generated
              rw [found] at generated
              by_cases empty : constructorBound counts effects first = constructorBound counts effects stop
              · simp only [empty, ↓reduceIte] at generated
                exact ih entries generated entry member
              · simp only [empty, ↓reduceIte] at generated
                cases tail : projectedEntries counts effects bounds rest with
                | error fault => simp only [tail] at generated; cases generated
                | ok tailEntries =>
                    simp only [tail] at generated
                    have same := Except.ok.inj generated
                    subst entries
                    rcases List.mem_cons.mp member with head | later
                    · subst entry
                      exact ⟨first, middle, stop, found, empty⟩
                    · exact ih tailEntries tail entry later

private theorem nonempty_scope_cannot_equal_an_omitted_scope
    (counts : List Nat) (effects : List UInt16) (bounds : Bounds)
    (query scope : BitVec 16) (first middle stop : Nat)
    (nonempty : NonemptyScope counts effects bounds query)
    (found : bounds scope = some (first, middle, stop))
    (empty : constructorBound counts effects first = constructorBound counts effects stop) :
    scope ≠ query := by
  intro same
  subst scope
  obtain ⟨start, split, finish, present, different⟩ := nonempty
  rw [found] at present
  cases present
  exact different empty

private theorem selected_scan_survives_every_omission
    (counts : List Nat) (effects : List UInt16) (bounds : Bounds) (markers : List Marker)
    (query : BitVec 16) (nonempty : NonemptyScope counts effects bounds query) :
    ∀ entries, projectedEntries counts effects bounds markers = .ok entries →
      selectedScan markers query = entryScan entries query := by
  induction markers with
  | nil =>
      intro entries generated
      have empty : entries = [] := (Except.ok.inj generated).symm
      subst entries
      rfl
  | cons marker rest ih =>
      intro entries generated
      cases marker with
      | none => exact ih entries generated
      | some marker =>
          rcases marker with ⟨scope, answer⟩
          cases found : bounds scope with
          | none => simp only [projectedEntries, found] at generated; cases generated
          | some extent =>
              rcases extent with ⟨first, middle, stop⟩
              dsimp only [projectedEntries] at generated
              rw [found] at generated
              by_cases empty : constructorBound counts effects first = constructorBound counts effects stop
              · simp only [empty, ↓reduceIte] at generated
                have different := nonempty_scope_cannot_equal_an_omitted_scope
                  counts effects bounds query scope first middle stop nonempty found empty
                simpa only [selectedScan, different, ↓reduceIte] using ih entries generated
              · simp only [empty, ↓reduceIte] at generated
                cases tail : projectedEntries counts effects bounds rest with
                | error fault => simp only [tail] at generated; cases generated
                | ok tailEntries =>
                    simp only [tail] at generated
                    have same := Except.ok.inj generated
                    subst entries
                    by_cases sameScope : scope = query
                    · simp only [selectedScan, entryScan, sameScope, ↓reduceIte]
                    · simpa only [selectedScan, entryScan, sameScope, ↓reduceIte] using ih tailEntries tail

private theorem strict_keys_exclude_equal_full_scope (left right : RawRollRow)
    (less : directKey left < directKey right) :
    encodedRollScope left ≠ encodedRollScope right := by
  intro same
  have numeric := congrArg BitVec.toNat same
  rw [reconstructed_scope_keeps_the_full_roll_identity,
    reconstructed_scope_keeps_the_full_roll_identity] at numeric
  exact (Nat.ne_of_lt less) (Nat.add_left_cancel numeric)

private theorem checked_projection_keeps_the_first_entry_bit
    (eventCount : Nat) (expected : List ExpectedEntry) :
    ∀ previous rows, projectionCheck eventCount previous expected rows = true → Ordered rows →
      ∀ row ∈ rows, entryScan expected (encodedRollScope row) = .ok (minimum row) := by
  induction expected with
  | nil =>
      intro previous rows checked ordered row member
      cases rows with
      | nil => cases member
      | cons first rest => simp [projectionCheck] at checked
  | cons entry entries ih =>
      intro previous rows checked ordered row member
      cases rows with
      | nil => cases member
      | cons first rest =>
          have fields : rowValid eventCount first = true ∧ expectedMatches first entry = true ∧
              afterPrevious previous first = true ∧
              projectionCheck eventCount (some (directKey first)) entries rest = true := by
            simpa only [projectionCheck, Bool.and_eq_true] using checked
          have matched : encodedRollScope first = entry.scope ∧
              eventStart first = entry.first ∧ eventStart first + eventLength first = entry.finish ∧
              minimum first = entry.allowsEmpty := by
            simpa only [expectedMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] using fields.2.1
          rcases List.mem_cons.mp member with head | later
          · subst row
            simp only [entryScan, matched.1.symm, ↓reduceIte, matched.2.2.2]
          · have different : entry.scope ≠ encodedRollScope row := by
              rw [← matched.1]
              exact strict_keys_exclude_equal_full_scope first row (ordered.1 row later)
            simpa only [entryScan, different, ↓reduceIte] using
              ih (some (directKey first)) rest fields.2.2.2 ordered.2 row later

private theorem word_bits_injective (left right : UInt16)
    (same : left.toBitVec = right.toBitVec) : left = right := by
  cases left
  cases right
  cases same
  rfl

private theorem raw_first_scan_is_the_classified_scan
    (markers : List RawMarker) (query : UInt16)
    (roll : MarkerQueryHoist.packedKind query = 1) :
    MarkerQueryHoist.directRollScan markers query =
      selectedScan (markers.map selectedMarker) query.toBitVec := by
  induction markers with
  | nil => rfl
  | cons head tail ih =>
      cases enter : MarkerQueryHoist.enterBit head.tag with
      | false =>
          simp only [MarkerQueryHoist.directRollScan, enter, Bool.and_false,
            List.map_cons, selectedMarker, Bool.false_and]
          exact ih
      | true =>
          by_cases same : head.rawScope = query
          · have rawEqual : (head.rawScope == query) = true := by
              change decide (head.rawScope = query) = true
              exact decide_eq_true same
            have bitSame : head.rawScope.toBitVec = query.toBitVec := congrArg UInt16.toBitVec same
            have kindTrue : (MarkerQueryHoist.packedKind head.rawScope == 1) = true := by
              rw [same, roll]
              rfl
            rw [MarkerQueryHoist.directRollScan, List.map_cons, selectedMarker, enter, rawEqual, kindTrue]
            exact (if_pos bitSame).symm
          · have rawDifferent : (head.rawScope == query) = false := by
              change decide (head.rawScope = query) = false
              exact decide_eq_false same
            have bitDifferent : head.rawScope.toBitVec ≠ query.toBitVec := by
              intro bits
              exact same (word_bits_injective head.rawScope query bits)
            rw [MarkerQueryHoist.directRollScan, List.map_cons, selectedMarker, enter, rawDifferent]
            cases kind : (MarkerQueryHoist.packedKind head.rawScope == 1) with
            | false => exact ih
            | true =>
                change MarkerQueryHoist.directRollScan tail query =
                  if head.rawScope.toBitVec = query.toBitVec then
                    .ok (MarkerQueryHoist.nullableBit head.tag)
                  else selectedScan (tail.map selectedMarker) query.toBitVec
                rw [if_neg bitDifferent]
                exact ih

private theorem reconstructed_scope_has_the_original_roll_gate (row : RawRollRow) :
    MarkerQueryHoist.packedKind (scopeWord (encodedRollScope row)) = 1 ∧
      MarkerQueryHoist.rollGate ⟨scopeWord (encodedRollScope row)⟩ = .ok true := by
  have guards := reconstructed_scope_passes_the_known_roll_kind_and_absence_guards row
  have kind : MarkerQueryHoist.packedKind (scopeWord (encodedRollScope row)) = 1 := by
    unfold MarkerQueryHoist.packedKind
    change ((encodedRollScope row).toNat >>> 13) &&& 3 = 1
    rw [Nat.shiftRight_eq_div_pow]
    change ((encodedRollScope row).toNat / 8192) &&& 3 = 1
    rw [guards.1]
    rfl
  refine ⟨kind, ?_⟩
  have absent : (scopeWord (encodedRollScope row)).toNat ≠ 65535 := guards.2
  simp only [MarkerQueryHoist.rollGate, absent, ↓reduceIte, kind]

/- The complete-constructor bridge is the principal new obligation. -/
theorem complete_constructor_derives_the_first_full_scope_enter_bit
    (source : Source) (resident : Resident)
    (checked : accepted source resident = true)
    (row : RawRollRow) (member : row ∈ resident.rows) :
    ∃ marker,
      MarkerQueryHoist.firstEnter source.markers (scopeWord (RoleScopeKey.encodedRollScope row)) =
        some marker ∧
      MarkerQueryHoist.nullableBit marker.tag = ResidentRollSlotReuse.minimum row ∧
      sourceQuery source (scopeWord (RoleScopeKey.encodedRollScope row)) =
        .ok (ResidentRollSlotReuse.minimum row) := by
  obtain ⟨_, entries, generated, projection, _, _, ordered⟩ := accepted_facts source resident checked
  obtain ⟨entry, present, pairedEntry⟩ := projection_pairs_every_row
    resident.effects.length entries none resident.rows projection row member
  have matched : encodedRollScope row = entry.scope ∧
      eventStart row = entry.first ∧ eventStart row + eventLength row = entry.finish ∧
      minimum row = entry.allowsEmpty := by
    simpa only [expectedMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] using pairedEntry
  have nonempty : NonemptyScope resident.counts resident.effects source.bounds
      (encodedRollScope row) := by
    rw [matched.1]
    exact generated_entries_have_the_shared_nonempty_projection
      resident.counts resident.effects source.bounds (source.markers.map selectedMarker)
      entries generated entry present
  have projected := selected_scan_survives_every_omission
    resident.counts resident.effects source.bounds (source.markers.map selectedMarker)
    (encodedRollScope row) nonempty entries generated
  have paired := checked_projection_keeps_the_first_entry_bit
    resident.effects.length entries none resident.rows projection ordered row member
  have gate := reconstructed_scope_has_the_original_roll_gate row
  have rawScan : MarkerQueryHoist.directRollScan source.markers
      (scopeWord (encodedRollScope row)) = .ok (minimum row) := by
    calc
      _ = selectedScan (source.markers.map selectedMarker) (encodedRollScope row) :=
        raw_first_scan_is_the_classified_scan source.markers (scopeWord (encodedRollScope row)) gate.1
      _ = entryScan entries (encodedRollScope row) := projected
      _ = .ok (minimum row) := paired
  have query : sourceQuery source (scopeWord (encodedRollScope row)) = .ok (minimum row) := by
    simp only [sourceQuery, MarkerQueryHoist.directRollQuery, gate.2]
    exact rawScan
  have first := MarkerQueryHoist.direct_scan_is_exact_first_enter
    source.markers (scopeWord (encodedRollScope row))
  rw [rawScan] at first
  cases found : MarkerQueryHoist.firstEnter source.markers (scopeWord (encodedRollScope row)) with
  | none => rw [found] at first; cases first
  | some marker =>
      rw [found] at first
      exact ⟨marker, rfl, (Except.ok.inj first).symm, query⟩

private theorem an_actual_row_is_a_member (rows : List RawRollRow)
    (slot : Nat) (row : RawRollRow) (found : rowAt rows slot = some row) : row ∈ rows := by
  induction rows generalizing slot with
  | nil => simp [rowAt] at found
  | cons head tail ih =>
      cases slot with
      | zero =>
          have same : head = row := Option.some.inj found
          exact List.mem_cons.mpr (Or.inl same.symm)
      | succ slot =>
          exact List.mem_cons.mpr (Or.inr (ih slot found))

private theorem every_checked_minimum_is_total_and_names_its_actual_row
    (eventCount : Nat) (rows : List RawRollRow) (slot : Nat)
    (bounded : eventCount ≤ 65535) (valid : RowsValid eventCount rows) :
    ∃ result, reusedMinimumAt eventCount rows slot = .ok result ∧
      (∀ scope answer, result = some (scope, answer) →
        ∃ row ∈ rows, encodedRollScope row = scope ∧ minimum row = answer) := by
  cases found : rowAt rows slot with
  | none =>
      refine ⟨none, ?_, ?_⟩
      · simp only [reusedMinimumAt, checkedRowAt, decodedRowAt, found]
      · intro scope answer impossible
        cases impossible
  | some row =>
      have member := an_actual_row_is_a_member rows slot row found
      have rowChecked := valid row member
      have range := checked_local_event_row_set_conversion_succeeds eventCount row bounded rowChecked
      refine ⟨some (encodedRollScope row, minimum row), ?_, ?_⟩
      · simp only [reusedMinimumAt, checkedRowAt, decodedRowAt, found, rowChecked, ↓reduceIte, range]
      · intro scope answer same
        cases same
        exact ⟨row, member, rfl, rfl⟩

theorem every_checked_resident_hint_is_total_and_source_sound
    (source : Source) (resident : Resident)
    (checked : accepted source resident = true) (scope : UInt16) :
    ∃ hint, residentHint resident scope = .ok hint ∧
      (∀ answer, hint = some answer → sourceQuery source scope = .ok answer) := by
  obtain ⟨_, _, _, _, bounded, valid, _⟩ := accepted_facts source resident checked
  cases decoded : MarkerQueryHoist.decodeScope scope with
  | none =>
      refine ⟨none, ?_, ?_⟩
      · simp only [residentHint, decoded]
      · intro answer impossible
        cases impossible
  | some decodedScope =>
      have gate := SourceRollGetterPrefilter.decoded_roll_gate_is_exact_raw_kind scope decodedScope decoded
      cases kind : (MarkerQueryHoist.packedKind scope == 1) with
      | false =>
          refine ⟨none, ?_, ?_⟩
          · simp only [residentHint, decoded, gate, kind]
          · intro answer impossible
            cases impossible
      | true =>
          cases lookup : binarySearch (keyAt resident.rows) (decodedScope.raw.toNat &&& 8191)
              resident.rows.length 0 resident.rows.length with
          | none =>
              refine ⟨none, ?_, ?_⟩
              · simp only [residentHint, decoded, gate, kind, lookup]
              · intro answer impossible
                cases impossible
          | some slot =>
              obtain ⟨result, returned, named⟩ := every_checked_minimum_is_total_and_names_its_actual_row
                resident.effects.length resident.rows slot bounded valid
              cases result with
              | none =>
                  refine ⟨none, ?_, ?_⟩
                  · simp only [residentHint, decoded, gate, kind, lookup, returned]
                  · intro answer impossible
                    cases impossible
              | some result =>
                  rcases result with ⟨fullScope, storedAnswer⟩
                  by_cases same : fullScope = scope.toBitVec
                  · obtain ⟨row, member, sameScope, sameAnswer⟩ := named fullScope storedAnswer rfl
                    have rawSame : scopeWord (encodedRollScope row) = scope := by
                      rw [sameScope, same]
                      rfl
                    obtain ⟨_, _, _, query⟩ := complete_constructor_derives_the_first_full_scope_enter_bit
                      source resident checked row member
                    have sound : sourceQuery source scope = .ok storedAnswer := by
                      simpa only [rawSame, sameAnswer] using query
                    refine ⟨some storedAnswer, ?_, ?_⟩
                    · simp only [residentHint, decoded, gate, kind, lookup, returned, same, ↓reduceIte]
                    · intro answer equal
                      cases equal
                      exact sound
                  · refine ⟨none, ?_, ?_⟩
                    · simp only [residentHint, decoded, gate, kind, lookup, returned, same, ↓reduceIte]
                    · intro answer impossible
                      cases impossible

theorem exact_program_binding_and_lazy_fallback_keep_the_whole_query
    {Identity : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident) (checked : accepted (sources residentProgram) resident = true) :
    queryWithResident sources wanted residentProgram resident = sourceQuery (sources wanted) := by
  funext scope
  by_cases same : wanted = residentProgram
  · subst wanted
    obtain ⟨hint, returned, sound⟩ := every_checked_resident_hint_is_total_and_source_sound
      (sources residentProgram) resident checked scope
    cases hint with
    | none => simp only [queryWithResident, boundHint, ↓reduceIte, returned]
    | some answer =>
        simp only [queryWithResident, boundHint, ↓reduceIte, returned]
        exact (sound answer rfl).symm
  · simp only [queryWithResident, boundHint, same, ↓reduceIte]

/-- No coherence assumption is needed for old/new cache-state identity: even an
arbitrary pre-existing full-key hit returns through the same original branch. -/
theorem cache_hits_bypass_every_resident_lookup_and_fallback
    {Identity : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident) (cache : ContextCache) (scope : UInt16) (answer : Bool)
    (hit : cache.rolls (SourceQueryMemo.rollSlot scope) = some (scope, answer)) :
    cachedWithResident sources wanted residentProgram resident cache scope =
      (.ok answer, cache) := by
  unfold cachedWithResident cached
  rw [SourceQueryMemo.full_key_hit_returns_stored_answer
    (queryWithResident sources wanted residentProgram resident) SourceQueryMemo.rollSlot
    cache.rolls scope answer hit]

theorem every_cache_step_keeps_the_exact_result_full_state_and_fault
    {Identity : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident) (checked : accepted (sources residentProgram) resident = true) :
    cachedWithResident sources wanted residentProgram resident =
      cached (sourceQuery (sources wanted)) := by
  funext cache scope
  unfold cachedWithResident
  rw [exact_program_binding_and_lazy_fallback_keep_the_whole_query
    sources wanted residentProgram resident checked]

/-- Arbitrary callbacks can mutate progress, cache and their observation log.
The guard can skip or fail before the query; the continuation can fail or stop
after it. Equality includes the complete state and ordered trace in every case.
Repeated/adaptive consumers follow by substitution of the entire query action. -/
theorem arbitrary_lazy_guards_and_stateful_callbacks_keep_every_observation
    {Identity State Trace Value : Type} [DecidableEq Identity]
    (sources : Identity → Source) (wanted residentProgram : Identity)
    (resident : Resident) (checked : accepted (sources residentProgram) resident = true)
    (scope : UInt16)
    (guard : NullableFieldProjection.Action (State × ContextCache) Trace Bool)
    (next : Bool → NullableFieldProjection.Action (State × ContextCache) Trace Value)
    (skipped : NullableFieldProjection.Action (State × ContextCache) Trace Value) :
    NullableFieldProjection.bindAction guard (fun proceed =>
      if proceed then NullableFieldProjection.bindAction
        (cacheAction (cachedWithResident sources wanted residentProgram resident) scope) next
      else skipped) =
    NullableFieldProjection.bindAction guard (fun proceed =>
      if proceed then NullableFieldProjection.bindAction
        (cacheAction (cached (sourceQuery (sources wanted))) scope) next
      else skipped) := by
  rw [every_cache_step_keeps_the_exact_result_full_state_and_fault
    sources wanted residentProgram resident checked]

end Hibana.ResidentRollQuery
