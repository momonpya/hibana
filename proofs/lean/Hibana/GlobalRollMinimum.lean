import Hibana.NullableHardEdgeAncestors
import Hibana.ResidentRollQuery
import Hibana.ViewLaneRangeReuse

set_option autoImplicit false

/-!
Isolated candidate 255. This file is a draft until its strict receipts close.

The source-order first pass and marker cursor below are successful-execution
relations for the existing constructor, including every original range update,
the assigned-kind check, sparse extent, real-range checks and opened/present
comparison. Remaining unchanged constructor checks may reject any input.
No global sortedness, uniqueness, lookup-correctness or query-totality premise
is supplied. Ignored/unconsumed markers may be unsorted, and sentinel-start
rows may contain repeated enters with different minimum bits.

The candidate tries a binary-derived interval only for a real stored start.
Only a full raw-key Enter hit can return. Any miss uses the entire original
first-enter scan. Binary search needs index bounds, not a sorting theorem.
Faults represent invariant outcomes, not panic strings/unwind hooks, internal
immutable reads, machine instructions or elapsed time. No state is allocated.
-/
namespace Hibana.GlobalRollMinimum

open MarkerQueryHoist
open NullableHardEdgeAncestors

structure Index where
  count : Nat
  kinds : Nat → Option CtorKind
  ranges : Nat → RangeState

def initialIndex : Index :=
  ⟨0, fun _ => none, fun _ => ⟨absent, absent, absent⟩⟩

def markerKind (marker : RawMarker) : CtorKind :=
  if packedKind marker.rawScope = 0 then .route
  else if packedKind marker.rawScope = 1 then .roll else .parallel

def writeIndex (state : Index) (slot : Nat) (kind : CtorKind)
    (row : RangeState) : Index := {
  count := max state.count (slot + 1)
  kinds := fun observed => if observed = slot then some kind else state.kinds observed
  ranges := fun observed => if observed = slot then row else state.ranges observed
}

/-- Literal successful range-pass transitions. Global layout independently
validates every raw decoder, so literalSlotOf's absent case is exactly none().
The same-kind guard admits repeated sentinel starts and overwritten exits. -/
inductive FirstPass (capacity : Nat) : List RawMarker → Index → Index → Prop
  | done (state : Index) : FirstPass capacity [] state state
  | skip (marker : RawMarker) (rest : List RawMarker) (before final : Index)
      (missing : literalSlotOf marker.rawScope = none)
      (tail : FirstPass capacity rest before final) :
      FirstPass capacity (marker :: rest) before final
  | row (marker : RawMarker) (rest : List RawMarker) (before final : Index)
      (slot : Nat) (next : RangeState)
      (located : literalSlotOf marker.rawScope = some slot)
      (within : slot < capacity)
      (compatible : before.kinds slot = none ∨ before.kinds slot = some (markerKind marker))
      (stepped : rangeStep (markerKind marker) (before.ranges slot) (ctorMarker marker) = some next)
      (tail : FirstPass capacity rest (writeIndex before slot (markerKind marker) next) final) :
      FirstPass capacity (marker :: rest) before final

def rangeGuard (kind : Option CtorKind) (row : RangeState) (events : Nat) : Prop :=
  if kind = some .roll then row.first < row.stop ∧ row.stop ≤ events ∧ row.split = absent
  else row.first < row.split ∧ row.split < row.stop ∧ row.stop ≤ events

def presentSlots (index : Index) : List Nat :=
  (List.range index.count).filter (fun slot => decide ((index.ranges slot).first ≠ absent))

/-- The original increment condition, before deriving that consumed starts
cannot equal the sentinel. This deliberately has no added first!=absent test. -/
def actualOpening (index : Index) (marker : RawMarker) : Option Nat :=
  match literalSlotOf marker.rawScope with
  | none => none
  | some slot =>
      if enterBit marker.tag = true ∧ (index.ranges slot).first = marker.position.toNat
      then some slot else none

/-- One literal inner marker loop. Parent/stack checks are unchanged residual
constructor guards; these transitions retain the marker point, absent ordinal
and late-primary rejection checks needed by this query. -/
inductive TakeEvent (index : Index) (event : Nat) :
    List RawMarker → List RawMarker → List RawMarker → Prop
  | empty : TakeEvent index event [] [] []
  | stop (marker : RawMarker) (rest : List RawMarker)
      (later : event < marker.position.toNat) :
      TakeEvent index event (marker :: rest) [] (marker :: rest)
  | take (marker : RawMarker) (rest used tail : List RawMarker) (slot : Nat)
      (inside : marker.position.toNat ≤ event)
      (located : literalSlotOf marker.rawScope = some slot)
      (onTime : actualOpening index marker ≠ none → marker.position.toNat = event)
      (suffix : TakeEvent index event rest used tail) :
      TakeEvent index event (marker :: rest) (marker :: used) tail

inductive CursorRun (index : Index) :
    Nat → Nat → List RawMarker → List RawMarker → List RawMarker → Prop
  | done (event : Nat) (markers : List RawMarker) : CursorRun index event 0 markers [] markers
  | step (event fuel : Nat) (markers batch rest used tail : List RawMarker)
      (current : TakeEvent index event markers batch rest)
      (suffix : CursorRun index (event + 1) fuel rest used tail) :
      CursorRun index event (fuel + 1) markers (batch ++ used) tail

/-- A finite decoded view of the actual u16 marker-count and atom-count
fields. rows is obtained by reading exactly markerCount rows. -/
structure Source where
  markerCount : UInt16
  markerAt : Fin markerCount.toNat → RawMarker
  events : UInt16
  capacity : Nat
  columnFits : Bool
  remainingChecks : Bool

def rows (source : Source) : List RawMarker := List.ofFn source.markerAt

/-- Complete successful constructor evidence. Every field is an unchanged
executed constructor check or literal execution, never a query answer oracle.
The empty-extent early return retains its original absence of a cursor sweep. -/
structure CompleteConstructor (source : Source) (index : Index) : Prop where
  layoutAccepted : ∃ summary, layout source.columnFits (rows source) = some summary
  capacityFits : source.events.toNat ≤ source.capacity
  pass : FirstPass source.capacity (rows source) initialIndex index
  rangeChecks : ∀ slot, slot < index.count → (index.ranges slot).first ≠ absent →
    rangeGuard (index.kinds slot) (index.ranges slot) source.events.toNat
  normal : index.count ≠ 0 → ∃ used tail,
    CursorRun index 0 source.events.toNat (rows source) used tail ∧
    (used.filterMap (actualOpening index)).length = (presentSlots index).length
  remaining : source.remainingChecks = true

def indexKinds (index : Index) (slot : Nat) : CtorKind := (index.kinds slot).getD .route

private theorem assigned_kind_is_preserved
    (capacity : Nat) (markers : List RawMarker) (before final : Index)
    (pass : FirstPass capacity markers before final) :
    ∀ observed kind, before.kinds observed = some kind → final.kinds observed = some kind := by
  induction pass with
  | done state => intro observed kind known; exact known
  | skip marker rest before final missing tail ih => exact ih
  | row marker rest before final slot next located within compatible stepped tail ih =>
    intro observed kind known
    apply ih observed kind
    by_cases same : observed = slot
    · subst observed
      rcases compatible with missing | assigned
      · rw [known] at missing; cases missing
      · have equal : kind = markerKind marker := Option.some.inj (known.symm.trans assigned)
        simp only [writeIndex, ↓reduceIte, equal]
    · simpa only [writeIndex, same, ↓reduceIte] using known

private theorem literal_pass_projects_the_whole_slot
    (capacity : Nat) (markers : List RawMarker) (before final : Index)
    (pass : FirstPass capacity markers before final) :
    ∀ observed kind, final.kinds observed = some kind →
      rangeRun kind (before.ranges observed) (slotMarkers markers literalSlotOf observed) =
        some (final.ranges observed) := by
  induction pass with
  | done state => intro observed kind known; rfl
  | skip marker rest before final missing tail ih =>
    intro observed kind known
    simpa [slotMarkers, missing] using ih observed kind known
  | row marker rest before final slot next located within compatible stepped tail ih =>
    intro observed kind known
    by_cases same : observed = slot
    · subst observed
      have kept := assigned_kind_is_preserved capacity rest
        (writeIndex before slot (markerKind marker) next) final tail slot (markerKind marker)
        (by simp only [writeIndex, ↓reduceIte])
      have equal : markerKind marker = kind := Option.some.inj (kept.symm.trans known)
      have result := ih slot kind known
      have stepForKind : rangeStep kind (before.ranges slot) (ctorMarker marker) = some next := by
        rw [← equal]
        exact stepped
      simpa [slotMarkers, located, rangeRun, writeIndex, stepForKind] using result
    · have reverse : slot ≠ observed := fun equal => same equal.symm
      simpa [slotMarkers, located, same, reverse, writeIndex] using ih observed kind known

private def Supported (index : Index) : Prop :=
  ∀ slot, (index.ranges slot).first ≠ absent →
    slot < index.count ∧ ∃ kind, index.kinds slot = some kind

private theorem literal_pass_keeps_real_rows_assigned
    (capacity : Nat) (markers : List RawMarker) (before final : Index)
    (pass : FirstPass capacity markers before final) : Supported before → Supported final := by
  induction pass with
  | done state => intro support; exact support
  | skip marker rest before final missing tail ih => exact ih
  | row marker rest before final slot next located within compatible stepped tail ih =>
    intro support
    apply ih
    intro observed real
    by_cases same : observed = slot
    · subst observed
      refine ⟨?_, markerKind marker, ?_⟩
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · simp only [writeIndex, ↓reduceIte]
    · have oldReal : (before.ranges observed).first ≠ absent := by
        simpa only [writeIndex, same, ↓reduceIte] using real
      obtain ⟨bound, kind, stored⟩ := support observed oldReal
      refine ⟨Nat.lt_of_lt_of_le bound (Nat.le_max_left _ _), kind, ?_⟩
      simpa only [writeIndex, same, ↓reduceIte] using stored

private theorem complete_constructor_supplies_the_original_slot_passes
    (source : Source) (index : Index) (complete : CompleteConstructor source index) :
    Supported index ∧ RealSlotPasses (rows source) literalSlotOf (indexKinds index) index.ranges := by
  have initial : Supported initialIndex := by
    intro slot impossible
    exact False.elim (impossible rfl)
  have support := literal_pass_keeps_real_rows_assigned source.capacity (rows source)
    initialIndex index complete.pass initial
  refine ⟨support, ?_⟩
  intro slot real
  obtain ⟨bound, kind, stored⟩ := support slot real
  have kindEq : indexKinds index slot = kind := by simp only [indexKinds, stored, Option.getD_some]
  rw [kindEq]
  refine ⟨literal_pass_projects_the_whole_slot source.capacity (rows source)
    initialIndex index complete.pass slot kind stored, ?_⟩
  intro route
  have storedRoute : index.kinds slot = some .route := stored.trans (congrArg some route)
  have checked := complete.rangeChecks slot bound real
  have fields : (index.ranges slot).first < (index.ranges slot).split ∧
      (index.ranges slot).split < (index.ranges slot).stop ∧
      (index.ranges slot).stop ≤ source.events.toNat := by
    simpa [rangeGuard, storedRoute] using checked
  have separate := fields.1
  omega

private theorem take_is_a_prefix_and_has_bounded_points
    (index : Index) (event : Nat) (markers used tail : List RawMarker)
    (run : TakeEvent index event markers used tail) :
    markers = used ++ tail ∧ ∀ marker ∈ used, marker.position.toNat ≤ event := by
  induction run with
  | empty => exact ⟨rfl, by simp⟩
  | stop marker rest later => exact ⟨rfl, by simp⟩
  | take marker rest used tail slot inside located onTime suffix ih =>
    refine ⟨by rw [ih.1]; rfl, ?_⟩
    intro selected member
    rcases List.mem_cons.mp member with same | later
    · subst selected; exact inside
    · exact ih.2 selected later

private theorem cursor_constructs_a_prefix_below_its_event_limit
    (index : Index) (event fuel : Nat) (markers used tail : List RawMarker)
    (run : CursorRun index event fuel markers used tail) :
    markers = used ++ tail ∧ ∀ marker ∈ used, marker.position.toNat < event + fuel := by
  induction run with
  | done event markers => exact ⟨rfl, by simp⟩
  | step event fuel markers batch rest used tail current suffix ih =>
    have one := take_is_a_prefix_and_has_bounded_points index event markers batch rest current
    refine ⟨?_, ?_⟩
    · rw [one.1, ih.1, List.append_assoc]
    · intro marker member
      rcases List.mem_append.mp member with here | later
      · have bound := one.2 marker here; omega
      · have bound := ih.2 marker later; omega

private theorem actual_opening_is_primary_below_the_sentinel
    (index : Index) (marker : RawMarker) (below : marker.position.toNat < absent) :
    actualOpening index marker = primarySlot literalSlotOf index.ranges marker := by
  cases located : literalSlotOf marker.rawScope with
  | none => simp only [actualOpening, primarySlot, located]
  | some slot =>
    have fields := raw_enter_and_constructor_enter_are_the_same marker (index.ranges slot).first
    by_cases hit : enterBit marker.tag = true ∧ (index.ranges slot).first = marker.position.toNat
    · have real : (index.ranges slot).first ≠ absent := by omega
      have primary : Primary (index.ranges slot).first (ctorMarker marker) :=
        fields.mpr ⟨hit.1, hit.2.symm⟩
      simp only [actualOpening, primarySlot, located]
      rw [if_pos hit, if_pos ⟨real, primary⟩]
    · have missed : ¬((index.ranges slot).first ≠ absent ∧
          Primary (index.ranges slot).first (ctorMarker marker)) := by
        intro selected
        have actual := fields.mp selected.2
        exact hit ⟨actual.1, actual.2.symm⟩
      simp only [actualOpening, primarySlot, located, hit, missed, ↓reduceIte]

private theorem bounded_prefix_has_the_same_original_open_count
    (index : Index) (markers : List RawMarker)
    (below : ∀ marker ∈ markers, marker.position.toNat < absent) :
    markers.filterMap (actualOpening index) =
      markers.filterMap (primarySlot literalSlotOf index.ranges) := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons,
      actual_opening_is_primary_below_the_sentinel index marker (below marker (List.Mem.head _)),
      ih (fun selected member => below selected (List.Mem.tail marker member))]

private theorem roll_run_after_a_real_start_has_no_enter
    (row final : RangeState) (markers : List CtorMarker)
    (real : row.first ≠ absent) (accepted : rangeRun .roll row markers = some final) :
    markers.filter (fun marker => decide (marker.tag = .enter)) = [] := by
  induction markers generalizing row with
  | nil => rfl
  | cons marker rest ih =>
    cases step : rangeStep .roll row marker with
    | none => simp only [rangeRun, step] at accepted; cases accepted
    | some next =>
      have suffix : rangeRun .roll next rest = some final := by
        simpa only [rangeRun, step] using accepted
      have stable := accepted_step_keeps_an_already_real_start .roll row next marker real step
      have noEnter : marker.tag ≠ .enter := by
        intro enter
        rcases marker with ⟨point, tag⟩
        change tag = .enter at enter
        subst tag
        have impossible := an_enter_after_a_real_start_is_only_route_continuation
          .roll row next point real step
        cases impossible.1
      simp only [List.filter_cons, decide_eq_false noEnter, Bool.false_eq_true, ↓reduceIte,
        ih next (by simpa only [stable] using real) suffix]

private theorem a_consumed_enter_forces_exactly_one_enter_in_the_whole_roll_pass
    («prefix» tail : List CtorMarker) (row final : RangeState)
    (missing : row.first = absent)
    (below : ∀ marker ∈ «prefix», marker.point ≠ absent)
    (present : ∃ marker ∈ «prefix», marker.tag = .enter)
    (accepted : rangeRun .roll row («prefix» ++ tail) = some final) :
    ((«prefix» ++ tail).filter (fun marker => decide (marker.tag = .enter))).length = 1 := by
  induction «prefix» generalizing row with
  | nil => obtain ⟨marker, impossible, _⟩ := present; cases impossible
  | cons marker rest ih =>
    cases step : rangeStep .roll row marker with
    | none => simp only [List.cons_append, rangeRun, step] at accepted; cases accepted
    | some next =>
      have suffix : rangeRun .roll next (rest ++ tail) = some final := by
        simpa only [List.cons_append, rangeRun, step] using accepted
      by_cases enter : marker.tag = .enter
      · have nextFirst : next.first = marker.point := by
          rcases marker with ⟨point, tag⟩
          change tag = .enter at enter
          subst tag
          have same : { row with first := point } = next := Option.some.inj (by
            simpa only [rangeStep, missing, ↓reduceIte] using step)
          exact (congrArg RangeState.first same).symm
        have nextReal : next.first ≠ absent := by
          rw [nextFirst]
          exact below marker (List.Mem.head _)
        have noneLater := roll_run_after_a_real_start_has_no_enter next final (rest ++ tail)
          nextReal suffix
        simp only [List.cons_append, List.filter_cons, decide_eq_true enter, ↓reduceIte,
          noneLater, List.length_cons, List.length_nil]
      · have nextMissing : next.first = absent := by
          rcases marker with ⟨point, tag⟩
          cases tag <;> simp_all [rangeStep]
          exact (congrArg RangeState.first step).symm
        have later : ∃ selected ∈ rest, selected.tag = .enter := by
          obtain ⟨selected, member, chosen⟩ := present
          rcases List.mem_cons.mp member with same | later
          · subst selected; exact False.elim (enter chosen)
          · exact ⟨selected, later, chosen⟩
        simpa only [List.cons_append, List.filter_cons, decide_eq_false enter,
          Bool.false_eq_true, ↓reduceIte] using
          ih next nextMissing (fun selected member => below selected (List.Mem.tail marker member))
            later suffix

def slotEnter (slot : Nat) (marker : RawMarker) : Bool :=
  decide (literalSlotOf marker.rawScope = some slot ∧ enterBit marker.tag = true)

private theorem ctor_enter_is_the_literal_tag_test (marker : RawMarker) :
    (ctorMarker marker).tag = .enter ↔ enterBit marker.tag = true := by
  simpa only [Primary, ctorMarker, and_true] using
    raw_enter_and_constructor_enter_are_the_same marker marker.position.toNat

private theorem slot_enter_counts_are_literal
    (markers : List RawMarker) (slot : Nat) :
    ((slotMarkers markers literalSlotOf slot).filter
      (fun marker => decide (marker.tag = .enter))).length =
      (markers.filter (slotEnter slot)).length := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
    have tag := ctor_enter_is_the_literal_tag_test marker
    by_cases here : literalSlotOf marker.rawScope = some slot
    · by_cases enter : enterBit marker.tag = true
      · have selected := tag.mpr enter
        simpa [slotMarkers, slotEnter, here, enter, selected] using congrArg Nat.succ ih
      · have omitted : (ctorMarker marker).tag ≠ .enter := fun selected => enter (tag.mp selected)
        simpa [slotMarkers, slotEnter, here, enter, omitted] using ih
    · simpa [slotMarkers, slotEnter, here] using ih

private theorem complete_real_roll_has_exactly_one_slot_enter
    (source : Source) (index : Index) (complete : CompleteConstructor source index)
    (slot : Nat) (real : (index.ranges slot).first ≠ absent)
    (roll : index.kinds slot = some .roll) :
    ((rows source).filter (slotEnter slot)).length = 1 := by
  obtain ⟨support, passes⟩ := complete_constructor_supplies_the_original_slot_passes source index complete
  have assigned := (support slot real).1
  have nonzero : index.count ≠ 0 := by omega
  obtain ⟨used, tail, cursor, count⟩ := complete.normal nonzero
  obtain ⟨partition, points⟩ := cursor_constructs_a_prefix_below_its_event_limit
    index 0 source.events.toNat (rows source) used tail cursor
  have eventBound : source.events.toNat < 65536 := source.events.toNat_lt_size
  have below : ∀ marker ∈ used, marker.position.toNat < absent := by
    intro marker member
    have point := points marker member
    change marker.position.toNat < 65535
    omega
  have opened := bounded_prefix_has_the_same_original_open_count index used below
  have primaryCount : (used.filterMap (primarySlot literalSlotOf index.ranges)).length =
      (presentSlots index).length := by rw [← opened]; exact count
  have wholePasses : RealSlotPasses (used ++ tail) literalSlotOf (indexKinds index) index.ranges := by
    simpa only [← partition] using passes
  have included : ∀ marker ∈ used, ∀ wanted,
      literalSlotOf marker.rawScope = some wanted → (index.ranges wanted).first ≠ absent →
      wanted ∈ presentSlots index := by
    intro marker member wanted located valid
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (support wanted valid).1, decide_eq_true valid⟩
  have present : slot ∈ presentSlots index :=
    List.mem_filter.mpr ⟨List.mem_range.mpr assigned, decide_eq_true real⟩
  have cover := accepted_prefix_and_original_open_count_cover_every_present_slot
    used tail literalSlotOf (indexKinds index) index.ranges (presentSlots index)
    wholePasses included primaryCount slot
  obtain ⟨marker, member, picked⟩ := List.mem_filterMap.mp (cover.mpr present)
  have fields := (primary_selection_reads_the_final_slot_start literalSlotOf index.ranges marker slot).mp picked
  have localPresent : ∃ item ∈ slotMarkers used literalSlotOf slot, item.tag = .enter := by
    refine ⟨ctorMarker marker, ?_, fields.2.2.1⟩
    exact List.mem_map.mpr ⟨marker, List.mem_filter.mpr ⟨member, decide_eq_true fields.1⟩, rfl⟩
  have localBelow : ∀ item ∈ slotMarkers used literalSlotOf slot, item.point ≠ absent := by
    intro item member
    obtain ⟨raw, selected, same⟩ := List.mem_map.mp member
    subst item
    have bound := below raw (List.mem_filter.mp selected).1
    change raw.position.toNat ≠ absent
    omega
  have localRun := literal_pass_projects_the_whole_slot source.capacity (rows source)
    initialIndex index complete.pass slot .roll roll
  have combinedRun : rangeRun .roll ⟨absent, absent, absent⟩
      (slotMarkers used literalSlotOf slot ++ slotMarkers tail literalSlotOf slot) =
        some (index.ranges slot) := by
    simpa only [partition, slotMarkers, List.filter_append, List.map_append, initialIndex] using localRun
  have one := a_consumed_enter_forces_exactly_one_enter_in_the_whole_roll_pass
    (slotMarkers used literalSlotOf slot) (slotMarkers tail literalSlotOf slot)
    ⟨absent, absent, absent⟩ (index.ranges slot) rfl localBelow localPresent combinedRun
  have slotAppend : slotMarkers (rows source) literalSlotOf slot =
      slotMarkers used literalSlotOf slot ++ slotMarkers tail literalSlotOf slot := by
    simp only [partition, slotMarkers, List.filter_append, List.map_append]
  rw [← slotAppend, slot_enter_counts_are_literal] at one
  exact one

private theorem singleton_from_length_and_membership
    {Value : Type} (items : List Value) (chosen : Value)
    (one : items.length = 1) (member : chosen ∈ items) : items = [chosen] := by
  cases items with
  | nil => cases member
  | cons head rest =>
    cases rest with
    | nil =>
      have same : chosen = head := List.mem_singleton.mp member
      subst chosen
      rfl
    | cons second tail => exfalso; simp only [List.length_cons] at one; omega

private theorem full_matching_enter_is_a_member
    (markers : List RawMarker) (query : UInt16) (marker : RawMarker)
    (found : firstEnter markers query = some marker) :
    marker ∈ markers ∧ marker.rawScope = query ∧ enterBit marker.tag = true := by
  induction markers with
  | nil => cases found
  | cons head rest ih =>
    by_cases hit : (head.rawScope == query && enterBit head.tag) = true
    · have same : head = marker := Option.some.inj (by simpa only [firstEnter, hit, ↓reduceIte] using found)
      subst marker
      have fields : head.rawScope = query ∧ enterBit head.tag = true := by
        simpa only [Bool.and_eq_true, beq_iff_eq] using hit
      exact ⟨List.Mem.head _, fields⟩
    · have suffix : firstEnter rest query = some marker := by
        simpa only [firstEnter, hit, ↓reduceIte] using found
      have result := ih suffix
      exact ⟨List.Mem.tail head result.1, result.2⟩

private theorem filtering_other_rows_keeps_the_first_full_key
    (markers : List RawMarker) (query : UInt16) (keep : RawMarker → Bool)
    (covers : ∀ marker ∈ markers,
      (marker.rawScope == query && enterBit marker.tag) = true → keep marker = true) :
    firstEnter markers query = firstEnter (markers.filter keep) query := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
    have suffix := ih (fun selected member => covers selected (List.Mem.tail marker member))
    cases retained : keep marker with
    | true =>
      simp only [List.filter_cons, retained, ↓reduceIte, firstEnter]
      split
      · rfl
      · exact suffix
    | false =>
      have miss : (marker.rawScope == query && enterBit marker.tag) ≠ true := by
        intro hit
        have contradiction := covers marker (List.Mem.head _) hit
        rw [retained] at contradiction
        cases contradiction
      simp only [List.filter_cons, retained, Bool.false_eq_true, ↓reduceIte,
        firstEnter, miss, suffix]

/-- Only called after the unchanged Roll kind gate. Both physical extent and
stored-kind checks of source_scope_bounds are retained; no slot-only hit exists. -/
def indexedFirst (index : Index) (query : UInt16) : Option Nat :=
  match literalSlotOf query with
  | none => none
  | some slot =>
      if slot < index.count ∧ index.kinds slot = some .roll
      then some (index.ranges slot).first else none

theorem complete_constructor_derives_the_first_full_raw_enter
    (source : Source) (index : Index) (complete : CompleteConstructor source index)
    (query : UInt16) (roll : rollGate ⟨query⟩ = .ok true)
    (first : Nat) (indexed : indexedFirst index query = some first) (real : first ≠ absent)
    (marker : RawMarker) (member : marker ∈ rows source)
    (same : marker.rawScope = query) (enter : enterBit marker.tag = true) :
    firstEnter (rows source) query = some marker := by
  have notAbsent := a_selected_roll_is_never_the_absent_scope query roll
  have located : literalSlotOf query = some (rollDecode query) := by
    simp only [literalSlotOf, notAbsent, ↓reduceIte]
  have fields : rollDecode query < index.count ∧
      index.kinds (rollDecode query) = some .roll ∧
      (index.ranges (rollDecode query)).first = first := by
    simp only [indexedFirst, located] at indexed
    split at indexed
    · rename_i checked
      exact ⟨checked.1, checked.2, Option.some.inj indexed⟩
    · cases indexed
  have one := complete_real_roll_has_exactly_one_slot_enter source index complete
    (rollDecode query) (by simpa only [fields.2.2] using real) fields.2.1
  have selected : marker ∈ (rows source).filter (slotEnter (rollDecode query)) := by
    exact List.mem_filter.mpr ⟨member, by simp only [slotEnter, same, located, enter, and_self, decide_true]⟩
  have singleton := singleton_from_length_and_membership _ marker one selected
  have covers : ∀ selected ∈ rows source,
      (selected.rawScope == query && enterBit selected.tag) = true →
      slotEnter (rollDecode query) selected = true := by
    intro selected present matchKey
    have matched : selected.rawScope = query ∧ enterBit selected.tag = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using matchKey
    simp only [slotEnter, matched.1, located, matched.2, and_self, decide_true]
  rw [filtering_other_rows_keeps_the_first_full_key (rows source) query _ covers, singleton]
  have hit : (marker.rawScope == query && enterBit marker.tag) = true := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using And.intro same enter
  simp only [firstEnter, hit, ↓reduceIte]

/-- Exact lower/upper loop control with an explicit finite model budget.
The next theorem proves the interval is closed before this budget can expire.
No ordering hypothesis occurs anywhere in this search model. -/
def binaryState (positions : Nat → Nat) (wanted low high : Nat) : Nat → Nat × Nat
  | 0 => (low, high)
  | fuel + 1 =>
      if low < high then
        let middle := low + (high - low) / 2
        if positions middle < wanted then binaryState positions wanted (middle + 1) high fuel
        else binaryState positions wanted low middle fuel
      else (low, high)

private theorem bounded_binary_closes_without_exhausting_its_budget
    (positions : Nat → Nat) (wanted fuel : Nat) :
    ∀ low high, low ≤ high → high - low < fuel →
      let result := binaryState positions wanted low high fuel
      low ≤ result.1 ∧ result.1 ≤ high ∧ result.1 = result.2 := by
  induction fuel with
  | zero => intro low high ordered impossible; omega
  | succ fuel ih =>
    intro low high ordered room
    by_cases active : low < high
    · let middle := low + (high - low) / 2
      have bounds : low ≤ middle ∧ middle < high := by
        dsimp only [middle]
        constructor <;> omega
      by_cases before : positions middle < wanted
      · have result := ih (middle + 1) high (by omega) (by omega)
        simpa only [binaryState, active, middle, before, ↓reduceIte] using
          And.intro (show low ≤ (binaryState positions wanted (middle + 1) high fuel).1 by omega)
            result.2
      · have result := ih low middle (by omega) (by omega)
        simpa only [binaryState, active, middle, before, ↓reduceIte] using
          And.intro result.1
            (And.intro (show (binaryState positions wanted low middle fuel).1 ≤ high by omega) result.2.2)
    · simp only [binaryState, active, ↓reduceIte]
      exact ⟨Nat.le_refl _, ordered, by omega⟩

def lower (positions : Nat → Nat) (wanted count : Nat) : Nat :=
  (binaryState positions wanted 0 count (count + 1)).1

def markerPosition (markers : List RawMarker) (row : Nat) : Nat :=
  (markers.getD row ⟨0, 0, 0⟩).position.toNat

def markerWindow (source : Source) (first : Nat) : Nat × Nat :=
  let markers := rows source
  (lower (markerPosition markers) first markers.length,
    lower (markerPosition markers) (first + 1) markers.length)

def windowRows (source : Source) (first : Nat) : List RawMarker :=
  let window := markerWindow source first
  ((rows source).drop window.1).take (window.2 - window.1)

theorem binary_window_has_original_width_bounds_without_sortedness
    (source : Source) (index : Index) (complete : CompleteConstructor source index)
    (query : UInt16) (first : Nat) (indexed : indexedFirst index query = some first)
    (real : first ≠ absent) :
    (markerWindow source first).1 ≤ (rows source).length ∧
    (markerWindow source first).2 ≤ (rows source).length ∧
    (rows source).length ≤ 65535 ∧ first + 1 ≤ 65535 ∧
    (binaryState (markerPosition (rows source)) first 0 (rows source).length
      ((rows source).length + 1)).1 =
      (binaryState (markerPosition (rows source)) first 0 (rows source).length
        ((rows source).length + 1)).2 := by
  have left := bounded_binary_closes_without_exhausting_its_budget
    (markerPosition (rows source)) first ((rows source).length + 1) 0 (rows source).length
    (Nat.zero_le _) (by omega)
  have right := bounded_binary_closes_without_exhausting_its_budget
    (markerPosition (rows source)) (first + 1) ((rows source).length + 1) 0 (rows source).length
    (Nat.zero_le _) (by omega)
  have length : (rows source).length = source.markerCount.toNat := by simp only [rows, List.length_ofFn]
  have countBound : source.markerCount.toNat < 65536 := source.markerCount.toNat_lt_size
  have eventBound : source.events.toNat < 65536 := source.events.toNat_lt_size
  have firstBound : first + 1 ≤ 65535 := by
    cases found : literalSlotOf query with
    | none => simp only [indexedFirst, found] at indexed; cases indexed
    | some slot =>
      simp only [indexedFirst, found] at indexed
      split at indexed
      · rename_i checked
        have same := Option.some.inj indexed
        have rowReal : (index.ranges slot).first ≠ absent := by simpa only [same] using real
        have guards := complete.rangeChecks slot checked.1 rowReal
        have valid : (index.ranges slot).first < (index.ranges slot).stop ∧
            (index.ranges slot).stop ≤ source.events.toNat ∧ (index.ranges slot).split = absent := by
          simpa only [rangeGuard, checked.2, ↓reduceIte] using guards
        omega
      · cases indexed
  exact ⟨left.2.1, right.2.1, by omega, firstBound, left.2.2⟩

def indexedHint (source : Source) (index : Index) (query : UInt16) : Option Bool :=
  match indexedFirst index query with
  | none => none
  | some first =>
      if first = absent then none
      else (firstEnter (windowRows source first) query).map (fun marker => nullableBit marker.tag)

def originalQuery (source : Source) (query : UInt16) : Result Bool :=
  directRollQuery (rows source) ⟨query⟩

def indexedQuery (source : Source) (index : Index) (query : UInt16) : Result Bool := do
  let isRoll ← rollGate ⟨query⟩
  if isRoll then
    match indexedHint source index query with
    | none => directRollScan (rows source) query
    | some answer => .ok answer
  else .ok false

theorem every_positive_global_hint_keeps_the_original_first_bit
    (source : Source) (index : Index) (complete : CompleteConstructor source index)
    (query : UInt16) (roll : rollGate ⟨query⟩ = .ok true)
    (answer : Bool) (hint : indexedHint source index query = some answer) :
    directRollScan (rows source) query = .ok answer := by
  cases found : indexedFirst index query with
  | none => simp only [indexedHint, found] at hint; cases hint
  | some first =>
    by_cases missing : first = absent
    · simp only [indexedHint, found, missing, ↓reduceIte] at hint; cases hint
    · cases selected : firstEnter (windowRows source first) query with
      | none => simp only [indexedHint, found, missing, ↓reduceIte, selected, Option.map_none] at hint; cases hint
      | some marker =>
        have result : nullableBit marker.tag = answer := Option.some.inj (by
          simpa only [indexedHint, found, missing, ↓reduceIte, selected, Option.map_some] using hint)
        have fields := full_matching_enter_is_a_member (windowRows source first) query marker selected
        have member : marker ∈ rows source :=
          List.mem_of_mem_drop (List.mem_of_mem_take fields.1)
        have firstMatch := complete_constructor_derives_the_first_full_raw_enter
          source index complete query roll first found missing marker member fields.2.1 fields.2.2
        rw [direct_scan_is_exact_first_enter, firstMatch]
        change Except.ok (nullableBit marker.tag) = Except.ok answer
        exact congrArg Except.ok result

theorem whole_query_keeps_every_kind_hole_sentinel_and_invariant
    (source : Source) (index : Index) (complete : CompleteConstructor source index) :
    indexedQuery source index = originalQuery source := by
  funext query
  cases gate : rollGate ⟨query⟩ with
  | error error => simp only [indexedQuery, originalQuery, directRollQuery, gate]; rfl
  | ok isRoll =>
    cases isRoll with
    | false => simp only [indexedQuery, originalQuery, directRollQuery, gate]; rfl
    | true =>
      cases hint : indexedHint source index query with
      | none => simp only [indexedQuery, originalQuery, directRollQuery, gate, hint]
      | some answer =>
        have same := every_positive_global_hint_keeps_the_original_first_bit
          source index complete query gate answer hint
        simp only [indexedQuery, originalQuery, directRollQuery, gate, hint, same]

theorem every_cache_step_keeps_the_exact_result_and_complete_cache
    (source : Source) (index : Index) (complete : CompleteConstructor source index) :
    ResidentRollQuery.cached (indexedQuery source index) =
      ResidentRollQuery.cached (originalQuery source) := by
  rw [whole_query_keeps_every_kind_hole_sentinel_and_invariant source index complete]

theorem arbitrary_lazy_guards_and_callbacks_keep_all_observations
    {State Trace Value : Type}
    (source : Source) (index : Index) (complete : CompleteConstructor source index)
    (query : UInt16)
    (guard : NullableFieldProjection.Action (State × SourceQueryMemo.ContextCache) Trace Bool)
    (next : Bool → NullableFieldProjection.Action (State × SourceQueryMemo.ContextCache) Trace Value)
    (skipped : NullableFieldProjection.Action (State × SourceQueryMemo.ContextCache) Trace Value) :
    NullableFieldProjection.bindAction guard (fun proceed =>
      if proceed then NullableFieldProjection.bindAction
        (ResidentRollQuery.cacheAction (ResidentRollQuery.cached (indexedQuery source index)) query) next
      else skipped) =
    NullableFieldProjection.bindAction guard (fun proceed =>
      if proceed then NullableFieldProjection.bindAction
        (ResidentRollQuery.cacheAction (ResidentRollQuery.cached (originalQuery source)) query) next
      else skipped) := by
  rw [every_cache_step_keeps_the_exact_result_and_complete_cache source index complete]

end Hibana.GlobalRollMinimum
