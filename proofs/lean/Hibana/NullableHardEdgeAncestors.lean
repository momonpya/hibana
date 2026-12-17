import Hibana.NullableHardEdgeBounds
import Hibana.PositiveEntryRollIndex

set_option autoImplicit false

/-!
Local constructor/query correspondence for the existing Roll ancestor index.
The query layer is connected to finite first-pass, cursor, mixed-stack and
literal parent/head transitions. Query equality and ancestor completeness are
derived conclusions. The separate raw-word refinement supplies the physical
u16 parent/head storage and iterator connection; this module does not claim a
whole-Rust/compiler refinement. Strict check receipts identify accepted bytes.
-/
namespace Hibana.NullableHardEdgeAncestors

open MarkerQueryHoist

instance resultBoolEq : DecidableEq (Result Bool) := by
  intro left right
  cases left with
  | error fault =>
    cases fault
    cases right with
    | error other => cases other; exact isTrue rfl
    | ok bit => exact isFalse (by intro impossible; cases impossible)
  | ok bit =>
    cases right with
    | error fault => exact isFalse (by intro impossible; cases impossible)
    | ok other =>
      cases decEq bit other with
      | isTrue equal => exact isTrue (congrArg Except.ok equal)
      | isFalse different => exact isFalse (fun equal => different (Except.ok.inj equal))

structure Row where
  rawScope : UInt16
  first : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Contains (event : Nat) (row : Row) : Prop :=
  row.first ≤ event ∧ event < row.stop

instance (event : Nat) (row : Row) : Decidable (Contains event row) :=
  inferInstanceAs (Decidable (row.first ≤ event ∧ event < row.stop))

def Crosses (before after : Nat) (row : Row) : Prop :=
  Contains before row ∧ ¬ Contains after row

instance (before after : Nat) (row : Row) : Decidable (Crosses before after row) :=
  inferInstanceAs (Decidable (Contains before row ∧ ¬ Contains after row))

def TotalRows (markers : List RawMarker) (rows : List Row) : Prop :=
  ∀ row ∈ rows, ∃ bit, directRollQuery markers ⟨row.rawScope⟩ = .ok bit

/-- The old getter's selected rows. The unchanged constructor separately
ensures that a selected Roll has its indexed bounds; rejected images never
reach either hard-edge implementation. -/
def markerRow (bounds : UInt16 → Option (Nat × Nat)) (marker : RawMarker) : Option Row :=
  if enterBit marker.tag = true ∧ rollGate ⟨marker.rawScope⟩ = .ok true then
    match bounds marker.rawScope with
    | none => none
    | some (first, stop) => some ⟨marker.rawScope, first, stop⟩
  else none

def catalogue (markers : List RawMarker) (bounds : UInt16 → Option (Nat × Nat)) : List Row :=
  markers.filterMap (markerRow bounds)

def value : Result Bool → Bool
  | .ok bit => bit
  | .error _ => false

def blocks (markers : List RawMarker) (before after : Nat) (row : Row) : Bool :=
  decide (Crosses before after row) && value (directRollQuery markers ⟨row.rawScope⟩)

def scan (markers : List RawMarker) (before after : Nat) : List Row → Result Bool
  | [] => .ok false
  | row :: rest =>
      if Crosses before after row then
        match directRollQuery markers ⟨row.rawScope⟩ with
        | .error fault => .error fault
        | .ok true => .ok true
        | .ok false => scan markers before after rest
      else scan markers before after rest

theorem present_enter_supplies_total_original_query
    (markers : List RawMarker) (row : Row) (marker : RawMarker)
    (member : marker ∈ markers) (same : marker.rawScope = row.rawScope)
    (enter : enterBit marker.tag = true)
    (roll : rollGate ⟨marker.rawScope⟩ = .ok true) :
    ∃ bit, directRollQuery markers ⟨row.rawScope⟩ = .ok bit := by
  rw [← same]
  exact NullableHardEdgeBounds.selected_roll_makes_the_complete_original_query_total
    markers marker member enter roll

/-- Query totality is derived from actual selected markers. It is not an
arbitrary totality assumption attached to a completed constructor. -/
theorem extracted_catalogue_has_total_original_queries
    (markers : List RawMarker) (bounds : UInt16 → Option (Nat × Nat)) :
    TotalRows markers (catalogue markers bounds) := by
  intro row member
  obtain ⟨marker, present, selected⟩ := List.mem_filterMap.mp member
  by_cases gate : enterBit marker.tag = true ∧ rollGate ⟨marker.rawScope⟩ = .ok true
  · cases found : bounds marker.rawScope with
    | none => simp [markerRow, gate, found] at selected
    | some pair =>
      rcases pair with ⟨first, stop⟩
      have equal : (⟨marker.rawScope, first, stop⟩ : Row) = row := by
        simpa [markerRow, gate, found] using selected
      subst row
      exact present_enter_supplies_total_original_query markers
        ⟨marker.rawScope, first, stop⟩ marker present rfl gate.1 gate.2
  · simp [markerRow, gate] at selected

theorem total_scan_is_the_finite_boolean_disjunction
    (markers : List RawMarker) (before after : Nat) (rows : List Row)
    (total : TotalRows markers rows) :
    scan markers before after rows = .ok (rows.any (blocks markers before after)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      obtain ⟨bit, query⟩ := total row (by simp)
      have tail := ih (fun item member => total item (List.Mem.tail row member))
      by_cases cross : Crosses before after row <;> cases bit <;>
        simp [scan, cross, query, tail, blocks, value]

/-- A membership fact, not an equality of either query's result. The later
constructor lemmas must derive this fact for its actual constructed chain. -/
def CompleteAncestors (rows chain : List Row) (before : Nat) : Prop :=
  ∀ row, row ∈ chain ↔ row ∈ rows ∧ Contains before row

theorem every_blocking_row_contains_the_earlier_event
    (markers : List RawMarker) (before after : Nat) (row : Row)
    (blocked : blocks markers before after row = true) : Contains before row := by
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp blocked).1).1

theorem complete_ancestor_membership_preserves_boolean_rejection
    (markers : List RawMarker) (rows chain : List Row) (before after : Nat)
    (complete : CompleteAncestors rows chain before) :
    rows.any (blocks markers before after) = chain.any (blocks markers before after) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro rejected
    obtain ⟨row, member, blocked⟩ := List.any_eq_true.mp rejected
    exact List.any_eq_true.mpr ⟨row,
      (complete row).mpr ⟨member,
        every_blocking_row_contains_the_earlier_event markers before after row blocked⟩,
      blocked⟩
  · intro rejected
    obtain ⟨row, member, blocked⟩ := List.any_eq_true.mp rejected
    exact List.any_eq_true.mpr ⟨row, ((complete row).mp member).1, blocked⟩

theorem total_original_and_ancestor_scans_have_the_same_result
    (markers : List RawMarker) (rows chain : List Row) (before after : Nat)
    (total : TotalRows markers rows)
    (complete : CompleteAncestors rows chain before) :
    scan markers before after rows = scan markers before after chain := by
  have chainTotal : TotalRows markers chain :=
    fun row member => total row ((complete row).mp member).1
  rw [total_scan_is_the_finite_boolean_disjunction markers before after rows total,
    total_scan_is_the_finite_boolean_disjunction markers before after chain chainTotal,
    complete_ancestor_membership_preserves_boolean_rejection
      markers rows chain before after complete]

def hardEdge (precedes : Bool) (markers : List RawMarker)
    (before after : Nat) (rows : List Row) : Result Bool :=
  if precedes then
    match scan markers before after rows with
    | .error fault => .error fault
    | .ok rejected => .ok (!rejected)
  else .ok false

theorem false_precedence_returns_without_any_catalogue_premise
    (markers : List RawMarker) (before after : Nat) (rows : List Row) :
    hardEdge false markers before after rows = .ok false := rfl

theorem unchanged_precedence_guard_keeps_the_whole_result
    (precedes : Bool) (markers : List RawMarker) (rows chain : List Row)
    (before after : Nat) (total : TotalRows markers rows)
    (complete : CompleteAncestors rows chain before) :
    hardEdge precedes markers before after rows =
      hardEdge precedes markers before after chain := by
  cases precedes with
  | false => rfl
  | true =>
      simp only [hardEdge, ↓reduceIte,
        total_original_and_ancestor_scans_have_the_same_result
          markers rows chain before after total complete]

theorem sentinel_start_cannot_contain_a_valid_event
    (row : Row) (before count sentinel : Nat)
    (outside : row.first = sentinel) (bounded : count ≤ sentinel)
    (inside : before < count) : ¬ Contains before row := by
  intro contains
  rcases contains with ⟨lower, _⟩
  omega

/-- This finite counting lemma is the opened==present bridge. Only actual
primary openings are distinct; arbitrary marker rows may still be duplicated. -/
theorem distinct_subset_with_equal_count_is_complete
    (opened present : List Nat) (distinct : opened.Nodup)
    (subset : ∀ slot ∈ opened, slot ∈ present)
    (sameCount : opened.length = present.length) : opened.Perm present := by
  induction opened generalizing present with
  | nil =>
      have empty : present = [] := List.length_eq_zero_iff.mp sameCount.symm
      subst present
      exact List.Perm.nil
  | cons slot rest ih =>
      have member : slot ∈ present := subset slot (by simp)
      obtain ⟨left, right, shape⟩ := List.append_of_mem member
      subst present
      have moved : (left ++ slot :: right).Perm (slot :: (left ++ right)) :=
        List.perm_middle
      have parts := List.nodup_cons.mp distinct
      have tailSubset : ∀ other ∈ rest, other ∈ left ++ right := by
        intro other member
        have inPresent := moved.mem_iff.mp (subset other (List.Mem.tail slot member))
        rcases List.mem_cons.mp inPresent with equal | later
        · subst other
          exact False.elim (parts.1 member)
        · exact later
      have tailCount : rest.length = (left ++ right).length := by
        simp only [List.length_cons, List.length_append] at sameCount ⊢
        omega
      exact (List.Perm.cons slot (ih (left ++ right) parts.2 tailSubset tailCount)).trans
        moved.symm

theorem aggregate_open_count_cannot_hide_a_missing_present_slot
    (opened present : List Nat) (distinct : opened.Nodup)
    (subset : ∀ slot ∈ opened, slot ∈ present)
    (sameCount : opened.length = present.length) (slot : Nat) :
    slot ∈ opened ↔ slot ∈ present :=
  (distinct_subset_with_equal_count_is_complete opened present distinct subset sameCount).mem_iff

/-! Literal per-slot first-pass transitions. Unrelated slots are independent;
the global constructor also rejects a change of kind for an existing slot.
Repeated sentinel enters and overwritten exits remain admitted here. -/

inductive CtorKind where
  | route | roll | parallel
  deriving DecidableEq, Repr

inductive CtorTag where
  | enter | split | exit | invalid
  deriving DecidableEq, Repr

structure CtorMarker where
  point : Nat
  tag : CtorTag
  deriving DecidableEq, Repr

structure RangeState where
  first : Nat
  split : Nat
  stop : Nat
  deriving DecidableEq, Repr

def absent : Nat := 65535

def rangeStep (kind : CtorKind) (row : RangeState) (marker : CtorMarker) :
    Option RangeState :=
  match marker.tag with
  | .enter =>
      if row.first = absent then some { row with first := marker.point }
      else if kind = .route ∧ row.split = marker.point then some row else none
  | .split =>
      if kind = .parallel then some { row with split := marker.point } else none
  | .exit =>
      if kind = .route ∧ row.split = absent then some { row with split := marker.point }
      else some { row with stop := marker.point }
  | .invalid => none

def rangeRun (kind : CtorKind) : RangeState → List CtorMarker → Option RangeState
  | row, [] => some row
  | row, marker :: rest =>
    match rangeStep kind row marker with
    | none => none
    | some next => rangeRun kind next rest

def Primary (point : Nat) (marker : CtorMarker) : Prop :=
  marker.tag = .enter ∧ marker.point = point

instance (point : Nat) (marker : CtorMarker) : Decidable (Primary point marker) :=
  inferInstanceAs (Decidable (marker.tag = .enter ∧ marker.point = point))

theorem finite_filter_is_empty_from_no_hit
    {α : Type} (items : List α) (test : α → Bool)
    (misses : ∀ item ∈ items, test item = false) : items.filter test = [] := by
  induction items with
  | nil => rfl
  | cons item tail ih =>
    have headMiss := misses item (List.Mem.head _)
    have tailMiss := ih (fun selected member => misses selected (List.Mem.tail item member))
    simp only [List.filter_cons, headMiss, Bool.false_eq_true, ↓reduceIte, tailMiss]

theorem accepted_step_keeps_an_already_real_start
    (kind : CtorKind) (row next : RangeState) (marker : CtorMarker)
    (real : row.first ≠ absent) (accepted : rangeStep kind row marker = some next) :
    next.first = row.first := by
  rcases marker with ⟨point, tag⟩
  cases kind <;> cases tag <;> simp_all [rangeStep] <;>
    (try split at accepted) <;> cases accepted <;> rfl

theorem accepted_route_step_keeps_an_already_real_split
    (row next : RangeState) (marker : CtorMarker)
    (real : row.split ≠ absent) (accepted : rangeStep .route row marker = some next) :
    next.split = row.split := by
  rcases marker with ⟨point, tag⟩
  cases tag with
  | enter =>
    by_cases missing : row.first = absent
    · have equal : { row with first := point } = next := by
        simpa [rangeStep, missing] using accepted
      cases equal
      rfl
    · by_cases same : row.split = point
      · have equal : row = next := by simpa [rangeStep, missing, same] using accepted
        cases equal
        rfl
      · simp [rangeStep, missing, same] at accepted
  | split => simp [rangeStep] at accepted
  | exit =>
    have equal : { row with stop := point } = next := by
      simpa [rangeStep, real] using accepted
    cases equal
    rfl
  | invalid => simp [rangeStep] at accepted

theorem accepted_run_keeps_an_already_real_start
    (kind : CtorKind) (row final : RangeState) (markers : List CtorMarker)
    (real : row.first ≠ absent) (accepted : rangeRun kind row markers = some final) :
    final.first = row.first := by
  induction markers generalizing row with
  | nil => simpa [rangeRun] using congrArg RangeState.first (Option.some.inj accepted).symm
  | cons marker rest ih =>
    cases nextResult : rangeStep kind row marker with
    | none => simp [rangeRun, nextResult] at accepted
    | some next =>
      have same := accepted_step_keeps_an_already_real_start kind row next marker real nextResult
      have nextReal : next.first ≠ absent := by simpa [same] using real
      have suffix : rangeRun kind next rest = some final := by
        simpa [rangeRun, nextResult] using accepted
      exact (ih next nextReal suffix).trans same

theorem accepted_route_run_keeps_an_already_real_split
    (row final : RangeState) (markers : List CtorMarker)
    (real : row.split ≠ absent) (accepted : rangeRun .route row markers = some final) :
    final.split = row.split := by
  induction markers generalizing row with
  | nil => simpa [rangeRun] using congrArg RangeState.split (Option.some.inj accepted).symm
  | cons marker rest ih =>
    cases nextResult : rangeStep .route row marker with
    | none => simp [rangeRun, nextResult] at accepted
    | some next =>
      have same := accepted_route_step_keeps_an_already_real_split row next marker real nextResult
      have nextReal : next.split ≠ absent := by simpa [same] using real
      have suffix : rangeRun .route next rest = some final := by
        simpa [rangeRun, nextResult] using accepted
      exact (ih next nextReal suffix).trans same

theorem an_enter_after_a_real_start_is_only_route_continuation
    (kind : CtorKind) (row next : RangeState) (point : Nat)
    (real : row.first ≠ absent)
    (accepted : rangeStep kind row ⟨point, .enter⟩ = some next) :
    kind = .route ∧ row.split = point ∧ next = row := by
  simp only [rangeStep, real, ↓reduceIte] at accepted
  split at accepted
  next allowed => exact ⟨allowed.1, allowed.2, (Option.some.inj accepted).symm⟩
  next => cases accepted

theorem changing_an_absent_start_requires_that_exact_enter
    (kind : CtorKind) (row next : RangeState) (marker : CtorMarker)
    (missing : row.first = absent) (real : next.first ≠ absent)
    (accepted : rangeStep kind row marker = some next) : Primary next.first marker := by
  rcases marker with ⟨point, tag⟩
  cases kind <;> cases tag <;> simp_all [rangeStep, Primary] <;>
    (try split at accepted) <;> cases accepted <;> simp_all

/-- Once the real start has been assigned, no later marker can be another
primary opening at that start. Route continuation remains accepted at split. -/
theorem accepted_real_start_has_no_later_primary_enter
    (kind : CtorKind) (row final : RangeState) (markers : List CtorMarker)
    (point : Nat) (start : row.first = point) (real : point ≠ absent)
    (routeSeparated : kind = .route → final.split ≠ point)
    (accepted : rangeRun kind row markers = some final) :
    ∀ marker ∈ markers, ¬ Primary point marker := by
  induction markers generalizing row with
  | nil => simp
  | cons marker rest ih =>
    cases nextResult : rangeStep kind row marker with
    | none => simp [rangeRun, nextResult] at accepted
    | some next =>
      have rowReal : row.first ≠ absent := by simpa [start] using real
      have nextStart : next.first = point :=
        (accepted_step_keeps_an_already_real_start kind row next marker rowReal nextResult).trans start
      have suffix : rangeRun kind next rest = some final := by
        simpa [rangeRun, nextResult] using accepted
      have noHead : ¬ Primary point marker := by
        intro primary
        rcases marker with ⟨position, tag⟩
        rcases primary with ⟨tagEq, pointEq⟩
        change tag = .enter at tagEq
        change position = point at pointEq
        subst tag
        subst position
        have continuation := an_enter_after_a_real_start_is_only_route_continuation
          kind row next point rowReal nextResult
        rcases continuation with ⟨kindEq, splitEq, nextEq⟩
        subst kind
        subst next
        have splitReal : row.split ≠ absent := by simpa [splitEq] using real
        have finalSplit := accepted_route_run_keeps_an_already_real_split row final rest splitReal suffix
        exact routeSeparated rfl (finalSplit.trans splitEq)
      intro selected member
      rcases List.mem_cons.mp member with same | later
      · subst selected
        exact noHead
      · exact ih next nextStart suffix selected later

/-- The accepted per-slot first pass has exactly one real primary enter.
Sentinel enters and repeated/overwritten exits are not excluded from input. -/
theorem accepted_present_slot_has_exactly_one_primary_enter
    (kind : CtorKind) (row final : RangeState) (markers : List CtorMarker)
    (missing : row.first = absent) (real : final.first ≠ absent)
    (routeSeparated : kind = .route → final.split ≠ final.first)
    (accepted : rangeRun kind row markers = some final) :
    (markers.filter (fun marker => decide (Primary final.first marker))).length = 1 := by
  induction markers generalizing row with
  | nil =>
    have equal : row = final := Option.some.inj accepted
    subst row
    exact False.elim (real missing)
  | cons marker rest ih =>
    cases nextResult : rangeStep kind row marker with
    | none => simp [rangeRun, nextResult] at accepted
    | some next =>
      have suffix : rangeRun kind next rest = some final := by
        simpa [rangeRun, nextResult] using accepted
      by_cases stillAbsent : next.first = absent
      · have noHead : ¬ Primary final.first marker := by
          intro primary
          rcases marker with ⟨point, tag⟩
          rcases primary with ⟨tagEq, pointEq⟩
          change tag = .enter at tagEq
          change point = final.first at pointEq
          subst tag
          subst point
          have equal : { row with first := final.first } = next := by
            simpa [rangeStep, missing] using nextResult
          have firstEq := congrArg RangeState.first equal
          exact real (firstEq.trans stillAbsent)
        simpa [List.filter_cons, noHead] using ih next stillAbsent suffix
      · have finalFirst := accepted_run_keeps_an_already_real_start kind next final rest stillAbsent suffix
        have primary := changing_an_absent_start_requires_that_exact_enter
          kind row next marker missing stillAbsent nextResult
        have headPrimary : Primary final.first marker := by simpa [finalFirst] using primary
        have noneLater := accepted_real_start_has_no_later_primary_enter
          kind next final rest final.first finalFirst.symm real routeSeparated suffix
        have empty : rest.filter (fun item => decide (Primary final.first item)) = [] := by
          exact finite_filter_is_empty_from_no_hit rest _
            (fun item member => decide_eq_false (noneLater item member))
        simp [headPrimary, empty]

/-! Complete active-stack membership from the existing checked mixed sweep.
This strengthens its old head-presence theorem to every row's membership. -/

abbrev Frame := PositiveEntryRollIndex.Frame

def PositiveFrames (frames : List Frame) : Prop :=
  ∀ frame ∈ frames, frame.span.start < frame.span.stop

def MemberInvariant (frames stack : List Frame) (cursor : Nat) : Prop :=
  ∀ frame future, cursor ≤ future →
    ((frame ∈ stack ∧ future < frame.span.stop) ↔
      (frame ∈ frames ∧ frame.span.start < cursor ∧ future < frame.span.stop))

theorem empty_stack_has_the_member_invariant (frames : List Frame) :
    MemberInvariant frames [] 0 := by
  intro frame future forward
  simp

theorem checked_mixed_pop_has_exact_live_members
    (stack : List Frame) (cursor : Nat)
    (nested : PositiveEntryRollIndex.EndNested stack) (frame : Frame) :
    frame ∈ PositiveEntryRollIndex.popMixed cursor stack ↔
      frame ∈ stack ∧ cursor < frame.span.stop := by
  induction stack with
  | nil => simp [PositiveEntryRollIndex.popMixed]
  | cons top rest ih =>
    have parts := List.pairwise_cons.mp nested
    by_cases expired : top.span.stop ≤ cursor
    · simp only [PositiveEntryRollIndex.popMixed, expired, ↓reduceIte]
      rw [ih parts.2]
      constructor
      · intro live
        exact ⟨List.Mem.tail top live.1, live.2⟩
      · intro live
        rcases List.mem_cons.mp live.1 with same | later
        · subst frame
          omega
        · exact ⟨later, live.2⟩
    · simp only [PositiveEntryRollIndex.popMixed, expired, ↓reduceIte]
      constructor
      · intro member
        refine ⟨member, ?_⟩
        rcases List.mem_cons.mp member with same | later
        · subst frame
          omega
        · have contains := parts.1 frame later
          omega
      · exact fun live => live.1

theorem accepted_mixed_step_constructs_complete_membership
    (frames stack next : List Frame) (cursor : Nat)
    (positive : PositiveFrames frames)
    (nested : PositiveEntryRollIndex.EndNested stack)
    (invariant : MemberInvariant frames stack cursor)
    (accepted : PositiveEntryRollIndex.mixedStep frames cursor stack = some next)
    (frame : Frame) :
    frame ∈ next ↔ frame ∈ frames ∧ frame.span.start ≤ cursor ∧ cursor < frame.span.stop := by
  have formed := PositiveEntryRollIndex.pushed_frames_result
    (PositiveEntryRollIndex.mixedOpenings frames cursor)
    (PositiveEntryRollIndex.popMixed cursor stack) next accepted
  rw [formed]
  constructor
  · intro member
    rcases List.mem_append.mp member with opened | retained
    · have selected : frame ∈ frames ∧ frame.span.start = cursor := by
        simpa [PositiveEntryRollIndex.mixedOpenings] using List.mem_reverse.mp opened
      refine ⟨selected.1, by omega, ?_⟩
      have live := positive frame selected.1
      omega
    · have live := (checked_mixed_pop_has_exact_live_members stack cursor nested frame).mp retained
      have earlier := (invariant frame cursor (Nat.le_refl _)).mp live
      exact ⟨earlier.1, Nat.le_of_lt earlier.2.1, earlier.2.2⟩
  · intro live
    by_cases atCursor : frame.span.start = cursor
    · apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_reverse.mpr
      simpa [PositiveEntryRollIndex.mixedOpenings] using And.intro live.1 atCursor
    · have earlier : frame.span.start < cursor := by omega
      have old := (invariant frame cursor (Nat.le_refl _)).mpr
        ⟨live.1, earlier, live.2.2⟩
      exact List.mem_append.mpr (Or.inr
        ((checked_mixed_pop_has_exact_live_members stack cursor nested frame).mpr old))

theorem accepted_mixed_step_preserves_the_member_invariant
    (frames stack next : List Frame) (cursor : Nat)
    (positive : PositiveFrames frames)
    (nested : PositiveEntryRollIndex.EndNested stack)
    (invariant : MemberInvariant frames stack cursor)
    (accepted : PositiveEntryRollIndex.mixedStep frames cursor stack = some next) :
    MemberInvariant frames next (cursor + 1) := by
  intro frame future forward
  have membership := accepted_mixed_step_constructs_complete_membership
    frames stack next cursor positive nested invariant accepted frame
  constructor
  · intro live
    have current := membership.mp live.1
    exact ⟨current.1, by omega, live.2⟩
  · intro live
    exact ⟨membership.mpr ⟨live.1, by omega, by omega⟩, live.2.2⟩

/-- Store the complete stack for proof purposes. Rust stores only the checked
heads/parents; the immutable pointer bridge relates them to these same stacks. -/
def buildMixedStacks (frames : List Frame) (cursor : Nat) :
    Nat → List Frame → Option (List (List Frame))
  | 0, _ => some []
  | count + 1, stack =>
    match PositiveEntryRollIndex.mixedStep frames cursor stack with
    | none => none
    | some next =>
      match buildMixedStacks frames (cursor + 1) count next with
      | none => none
      | some suffix => some (next :: suffix)

theorem accepted_sweep_constructs_every_event_membership
    (frames stack : List Frame) (cursor count index : Nat)
    (stacks : List (List Frame)) (positive : PositiveFrames frames)
    (nested : PositiveEntryRollIndex.EndNested stack)
    (invariant : MemberInvariant frames stack cursor)
    (accepted : buildMixedStacks frames cursor count stack = some stacks)
    (within : index < count) (frame : Frame) :
    frame ∈ stacks.getD index [] ↔
      frame ∈ frames ∧ frame.span.start ≤ cursor + index ∧ cursor + index < frame.span.stop := by
  induction count generalizing cursor stack index stacks with
  | zero => omega
  | succ count ih =>
    cases nextResult : PositiveEntryRollIndex.mixedStep frames cursor stack with
    | none => simp [buildMixedStacks, nextResult] at accepted
    | some next =>
      cases suffixResult : buildMixedStacks frames (cursor + 1) count next with
      | none => simp [buildMixedStacks, nextResult, suffixResult] at accepted
      | some suffix =>
        have output : next :: suffix = stacks := by
          simpa [buildMixedStacks, nextResult, suffixResult] using accepted
        rw [← output]
        cases index with
        | zero =>
          simpa using accepted_mixed_step_constructs_complete_membership
            frames stack next cursor positive nested invariant nextResult frame
        | succ index =>
          have tail := ih next (cursor + 1) index suffix
            (PositiveEntryRollIndex.mixed_step_nested frames stack next cursor nested nextResult)
            (accepted_mixed_step_preserves_the_member_invariant
              frames stack next cursor positive nested invariant nextResult)
            suffixResult (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail

def rowOfFrame (frame : Frame) : Row :=
  ⟨UInt16.ofNat frame.span.id, frame.span.start, frame.span.stop⟩

def rollRows (frames : List Frame) : List Row :=
  (frames.filter (·.isRoll)).map rowOfFrame

theorem complete_frame_membership_gives_complete_roll_membership
    (frames stack : List Frame) (before : Nat)
    (membership : ∀ frame, frame ∈ stack ↔
      frame ∈ frames ∧ frame.span.start ≤ before ∧ before < frame.span.stop) :
    CompleteAncestors (rollRows frames) (rollRows stack) before := by
  intro row
  constructor
  · intro member
    obtain ⟨frame, selected, same⟩ := List.mem_map.mp member
    have chosen := List.mem_filter.mp selected
    have active := (membership frame).mp chosen.1
    refine ⟨List.mem_map.mpr ⟨frame, List.mem_filter.mpr ⟨active.1, chosen.2⟩, same⟩, ?_⟩
    rw [← same]
    exact ⟨active.2.1, active.2.2⟩
  · intro live
    obtain ⟨frame, selected, same⟩ := List.mem_map.mp live.1
    have chosen := List.mem_filter.mp selected
    have bounds : frame.span.start ≤ before ∧ before < frame.span.stop := by
      simpa [← same, Contains, rowOfFrame] using live.2
    exact List.mem_map.mpr ⟨frame,
      List.mem_filter.mpr ⟨(membership frame).mpr ⟨chosen.1, bounds⟩, chosen.2⟩, same⟩

theorem accepted_empty_start_sweep_constructs_complete_roll_membership
    (frames : List Frame) (count before : Nat) (stacks : List (List Frame))
    (positive : PositiveFrames frames)
    (accepted : buildMixedStacks frames 0 count [] = some stacks)
    (inside : before < count) :
    CompleteAncestors (rollRows frames) (rollRows (stacks.getD before [])) before := by
  apply complete_frame_membership_gives_complete_roll_membership
  intro frame
  simpa using accepted_sweep_constructs_every_event_membership
    frames [] 0 count before stacks positive (by simp [PositiveEntryRollIndex.EndNested])
    (empty_stack_has_the_member_invariant frames) accepted inside frame

/-! Immutable parent words. The ghost used/recorded lists are proof witnesses,
not additional runtime fields. Freshness comes from primary-opening uniqueness.
Neither ordering of numeric scope IDs nor distinct interval bounds is needed. -/

def ParentLinks (parent : UInt16 → Option UInt16) : List Row → Prop
  | [] => True
  | row :: rest =>
    parent row.rawScope = rest.head?.map Row.rawScope ∧ ParentLinks parent rest

def ChainCertificate (parent : UInt16 → Option UInt16) (used : List UInt16)
    (chain : List Row) : Prop :=
  ParentLinks parent chain ∧ (chain.map Row.rawScope).Nodup ∧
    ∀ row ∈ chain, row.rawScope ∈ used

def writeParent (parent : UInt16 → Option UInt16) (key : UInt16)
    (outer : Option UInt16) : UInt16 → Option UInt16 :=
  fun other => if other = key then outer else parent other

theorem parent_links_use_only_their_own_immutable_words
    (one two : UInt16 → Option UInt16) (chain : List Row)
    (agreement : ∀ row ∈ chain, one row.rawScope = two row.rawScope)
    (links : ParentLinks one chain) : ParentLinks two chain := by
  induction chain with
  | nil => trivial
  | cons row rest ih =>
    refine ⟨?_, ih (fun next member => agreement next (List.Mem.tail row member)) links.2⟩
    exact (agreement row (by simp)).symm.trans links.1

theorem a_fresh_future_parent_write_preserves_a_recorded_chain
    (parent : UInt16 → Option UInt16) (used : List UInt16) (chain : List Row)
    (key : UInt16) (outer : Option UInt16) (fresh : key ∉ used)
    (certificate : ChainCertificate parent used chain) :
    ChainCertificate (writeParent parent key outer) (key :: used) chain := by
  refine ⟨?_, certificate.2.1, ?_⟩
  · apply parent_links_use_only_their_own_immutable_words parent
      (writeParent parent key outer) chain
    · intro row member
      have different : row.rawScope ≠ key := by
        intro same
        exact fresh (same ▸ certificate.2.2 row member)
      simp only [writeParent, different, ↓reduceIte]
    · exact certificate.1
  · intro row member
    exact List.Mem.tail key (certificate.2.2 row member)

theorem a_fresh_roll_push_constructs_its_full_parent_chain
    (parent : UInt16 → Option UInt16) (used : List UInt16)
    (row : Row) (chain : List Row) (fresh : row.rawScope ∉ used)
    (certificate : ChainCertificate parent used chain) :
    ChainCertificate
      (writeParent parent row.rawScope (chain.head?.map Row.rawScope))
      (row.rawScope :: used) (row :: chain) := by
  have retained := a_fresh_future_parent_write_preserves_a_recorded_chain parent used chain
    row.rawScope (chain.head?.map Row.rawScope) fresh certificate
  refine ⟨⟨?_, retained.1⟩, ?_, ?_⟩
  · simp only [writeParent, ↓reduceIte]
  · apply List.nodup_cons.mpr
    refine ⟨?_, retained.2.1⟩
    intro member
    obtain ⟨old, oldMember, same⟩ := List.mem_map.mp member
    exact fresh (same ▸ certificate.2.2 old oldMember)
  · intro selected member
    rcases List.mem_cons.mp member with same | later
    · subst selected
      simp
    · exact retained.2.2 selected later

theorem popping_a_roll_restores_its_existing_parent_chain
    (parent : UInt16 → Option UInt16) (used : List UInt16)
    (row : Row) (rest : List Row)
    (certificate : ChainCertificate parent used (row :: rest)) :
    parent row.rawScope = rest.head?.map Row.rawScope ∧
      ChainCertificate parent used rest := by
  refine ⟨certificate.1.1, certificate.1.2, ?_, ?_⟩
  · exact (List.nodup_cons.mp certificate.2.1).2
  · intro selected member
    exact certificate.2.2 selected (List.Mem.tail row member)

structure LinkState where
  parents : UInt16 → Option UInt16
  used : List UInt16
  active : List Row
  recorded : List (List Row)

def initialLinks : LinkState := ⟨fun _ => none, [], [], []⟩

def pushLink (state : LinkState) (row : Row) : LinkState := {
  parents := writeParent state.parents row.rawScope (state.active.head?.map Row.rawScope)
  used := row.rawScope :: state.used
  active := row :: state.active
  recorded := state.recorded
}

def popLink (state : LinkState) (rest : List Row) : LinkState :=
  { state with active := rest }

def recordLinks (state : LinkState) : LinkState :=
  { state with recorded := state.active :: state.recorded }

/-- These are the actual Roll-link effects of the constructor walk. Binary
pushes/pops have no Roll-link effect; mixed-pop projection was proved above
and in PositiveEntryRollIndex. Fresh is a proved primary-entry fact, not an
extra runtime check or a new restriction on accepted marker bytes. -/
inductive LinkConstruction : LinkState → Prop
  | initial : LinkConstruction initialLinks
  | push (state : LinkState) (past : LinkConstruction state)
      (row : Row) (fresh : row.rawScope ∉ state.used) :
      LinkConstruction (pushLink state row)
  | pop (state : LinkState) (past : LinkConstruction state)
      (row : Row) (rest : List Row) (shape : state.active = row :: rest) :
      LinkConstruction (popLink state rest)
  | record (state : LinkState) (past : LinkConstruction state) :
      LinkConstruction (recordLinks state)

def ValidLinkState (state : LinkState) : Prop :=
  ChainCertificate state.parents state.used state.active ∧
    ∀ chain ∈ state.recorded, ChainCertificate state.parents state.used chain

theorem actual_link_effects_preserve_every_recorded_event_chain
    (state : LinkState) (constructed : LinkConstruction state) : ValidLinkState state := by
  induction constructed with
  | initial => simp [ValidLinkState, ChainCertificate, ParentLinks, initialLinks]
  | push state past row fresh ih =>
    refine ⟨a_fresh_roll_push_constructs_its_full_parent_chain
      state.parents state.used row state.active fresh ih.1, ?_⟩
    intro chain member
    exact a_fresh_future_parent_write_preserves_a_recorded_chain
      state.parents state.used chain row.rawScope (state.active.head?.map Row.rawScope)
      fresh (ih.2 chain member)
  | pop state past row rest shape ih =>
    have current := ih.1
    rw [shape] at current
    exact ⟨(popping_a_roll_restores_its_existing_parent_chain
      state.parents state.used row rest current).2, ih.2⟩
  | record state past ih =>
    refine ⟨ih.1, ?_⟩
    intro chain member
    rcases List.mem_cons.mp member with same | earlier
    · subst chain
      exact ih.1
    · exact ih.2 chain earlier

/-- Fuel is a finite mathematical termination witness. It is not a new Rust
loop budget: the actual source_roll_chain stops at its sentinel as before. -/
def follow (parent : UInt16 → Option UInt16) : Nat → Option UInt16 → Option (List UInt16)
  | 0, none => some []
  | 0, some _ => none
  | _ + 1, none => some []
  | fuel + 1, some key =>
    match follow parent fuel (parent key) with
    | none => none
    | some tail => some (key :: tail)

theorem finite_parent_readback_is_the_constructed_chain
    (parent : UInt16 → Option UInt16) (chain : List Row)
    (links : ParentLinks parent chain) :
    follow parent chain.length (chain.head?.map Row.rawScope) =
      some (chain.map Row.rawScope) := by
  induction chain with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.length_cons, List.head?_cons, Option.map_some, follow]
    rw [links.1, ih links.2]
    rfl

theorem final_immutable_table_preserves_every_saved_chain_readback
    (state : LinkState) (constructed : LinkConstruction state)
    (chain : List Row) (saved : chain ∈ state.recorded) :
    follow state.parents chain.length (chain.head?.map Row.rawScope) =
      some (chain.map Row.rawScope) := by
  exact finite_parent_readback_is_the_constructed_chain state.parents chain
    ((actual_link_effects_preserve_every_recorded_event_chain state constructed).2 chain saved).1


/-! Actual marker-prefix projection. The per-slot pass uses every raw row;
the event cursor may consume only a prefix. Phantom/sentinel rows do not become
primary openings merely by being assigned to a sparse table slot. -/

def ctorTag (tag : UInt8) : CtorTag :=
  if enterBit tag then .enter
  else if (tag.toNat &&& 3) == 1 then .split
  else if (tag.toNat &&& 3) == 2 then .exit else .invalid

def ctorMarker (marker : RawMarker) : CtorMarker :=
  ⟨marker.position.toNat, ctorTag marker.tag⟩

theorem raw_enter_and_constructor_enter_are_the_same
    (marker : RawMarker) (point : Nat) :
    Primary point (ctorMarker marker) ↔
      enterBit marker.tag = true ∧ marker.position.toNat = point := by
  cases enter : enterBit marker.tag <;>
    cases split : (marker.tag.toNat &&& 3) == 1 <;>
    cases exit : (marker.tag.toNat &&& 3) == 2 <;>
    simp [Primary, ctorMarker, ctorTag, enter, split, exit]

def slotMarkers (markers : List RawMarker) (slotOf : UInt16 → Option Nat)
    (slot : Nat) : List CtorMarker :=
  (markers.filter (fun marker => decide (slotOf marker.rawScope = some slot))).map ctorMarker

def primarySlot (slotOf : UInt16 → Option Nat) (ranges : Nat → RangeState)
    (marker : RawMarker) : Option Nat :=
  match slotOf marker.rawScope with
  | none => none
  | some slot =>
    if (ranges slot).first ≠ absent ∧ Primary (ranges slot).first (ctorMarker marker)
    then some slot else none

theorem primary_selection_reads_the_final_slot_start
    (slotOf : UInt16 → Option Nat) (ranges : Nat → RangeState)
    (marker : RawMarker) (slot : Nat) :
    primarySlot slotOf ranges marker = some slot ↔
      slotOf marker.rawScope = some slot ∧ (ranges slot).first ≠ absent ∧
        Primary (ranges slot).first (ctorMarker marker) := by
  cases found : slotOf marker.rawScope with
  | none => simp [primarySlot, found]
  | some selected =>
    by_cases active : (ranges selected).first ≠ absent ∧
        Primary (ranges selected).first (ctorMarker marker)
    · simp only [primarySlot, found]
      rw [if_pos active]
      simp only [Option.some.injEq]
      constructor
      · intro equal
        subst selected
        exact ⟨rfl, active⟩
      · intro fields
        exact fields.1
    · simp only [primarySlot, found]
      rw [if_neg active]
      constructor
      · intro impossible
        cases impossible
      · intro fields
        have equal : selected = slot := Option.some.inj fields.1
        subst selected
        exact False.elim (active fields.2)

theorem selection_fibre_is_the_whole_slot_primary_filter
    (markers : List RawMarker) (slotOf : UInt16 → Option Nat)
    (ranges : Nat → RangeState) (slot : Nat)
    (real : (ranges slot).first ≠ absent) :
    (markers.filter (fun marker => decide (primarySlot slotOf ranges marker = some slot))).length =
      ((slotMarkers markers slotOf slot).filter
        (fun marker => decide (Primary (ranges slot).first marker))).length := by
  unfold slotMarkers
  rw [List.filter_map, List.length_map, List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro marker member
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq, Bool.and_eq_true]
  rw [primary_selection_reads_the_final_slot_start]
  constructor
  · intro fields
    exact ⟨fields.2.2, fields.1⟩
  · intro fields
    exact ⟨fields.2, real, fields.1⟩

theorem finite_selection_is_distinct_when_each_fibre_is_at_most_one
    {α : Type} (items : List α) (select : α → Option Nat)
    (single : ∀ slot, (items.filter (fun item => decide (select item = some slot))).length ≤ 1) :
    (items.filterMap select).Nodup := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    have tailSingle : ∀ slot,
        (rest.filter (fun next => decide (select next = some slot))).length ≤ 1 := by
      intro slot
      have bound := single slot
      rw [List.filter_cons] at bound
      cases hit : decide (select item = some slot) with
      | false =>
        simpa only [hit, Bool.false_eq_true, ↓reduceIte] using bound
      | true =>
        simp only [hit, ↓reduceIte, List.length_cons] at bound
        omega
    have tailDistinct := ih tailSingle
    cases selected : select item with
    | none => simpa only [List.filterMap_cons, selected] using tailDistinct
    | some slot =>
      have notAgain : slot ∉ rest.filterMap select := by
        intro duplicate
        obtain ⟨other, member, equal⟩ := List.mem_filterMap.mp duplicate
        have positive : 0 < (rest.filter (fun next => decide (select next = some slot))).length :=
          List.length_pos_iff_exists_mem.mpr
            ⟨other, List.mem_filter.mpr ⟨member, decide_eq_true equal⟩⟩
        have bound := single slot
        simp only [List.filter_cons, selected, decide_true, ↓reduceIte,
          List.length_cons] at bound
        omega
      simpa only [List.filterMap_cons, selected] using List.nodup_cons.mpr ⟨notAgain, tailDistinct⟩

/-- Only real final starts require exactly one primary. Assigned phantom rows
remain arbitrary and may have several sentinel enters or only exit markers. -/
def RealSlotPasses (markers : List RawMarker) (slotOf : UInt16 → Option Nat)
    (kinds : Nat → CtorKind) (ranges : Nat → RangeState) : Prop :=
  ∀ slot, (ranges slot).first ≠ absent →
    rangeRun (kinds slot) ⟨absent, absent, absent⟩
      (slotMarkers markers slotOf slot) = some (ranges slot) ∧
      (kinds slot = .route → (ranges slot).split ≠ (ranges slot).first)

theorem full_range_passes_make_all_real_primary_selections_distinct
    (markers : List RawMarker) (slotOf : UInt16 → Option Nat)
    (kinds : Nat → CtorKind) (ranges : Nat → RangeState)
    (passes : RealSlotPasses markers slotOf kinds ranges) :
    (markers.filterMap (primarySlot slotOf ranges)).Nodup := by
  apply finite_selection_is_distinct_when_each_fibre_is_at_most_one
  intro slot
  by_cases real : (ranges slot).first ≠ absent
  · rw [selection_fibre_is_the_whole_slot_primary_filter markers slotOf ranges slot real]
    have accepted := passes slot real
    have one := accepted_present_slot_has_exactly_one_primary_enter
      (kinds slot) ⟨absent, absent, absent⟩ (ranges slot)
      (slotMarkers markers slotOf slot) rfl real accepted.2 accepted.1
    omega
  · have empty : markers.filter
        (fun marker => decide (primarySlot slotOf ranges marker = some slot)) = [] := by
      apply finite_filter_is_empty_from_no_hit
      intro marker member
      apply decide_eq_false
      intro selected
      exact real ((primary_selection_reads_the_final_slot_start slotOf ranges marker slot).mp selected).2.1
    rw [empty]
    exact Nat.zero_le _

theorem actual_consumed_prefix_keeps_primary_openings_distinct
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (kinds : Nat → CtorKind) (ranges : Nat → RangeState)
    (passes : RealSlotPasses (consumed ++ tail) slotOf kinds ranges) :
    (consumed.filterMap (primarySlot slotOf ranges)).Nodup := by
  have distinct := full_range_passes_make_all_real_primary_selections_distinct
    (consumed ++ tail) slotOf kinds ranges passes
  rw [List.filterMap_append] at distinct
  exact (List.nodup_append.mp distinct).1

theorem accepted_prefix_and_original_open_count_cover_every_present_slot
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (kinds : Nat → CtorKind) (ranges : Nat → RangeState) (present : List Nat)
    (passes : RealSlotPasses (consumed ++ tail) slotOf kinds ranges)
    (assigned : ∀ marker ∈ consumed, ∀ slot, slotOf marker.rawScope = some slot →
      (ranges slot).first ≠ absent → slot ∈ present)
    (sameCount : (consumed.filterMap (primarySlot slotOf ranges)).length = present.length)
    (slot : Nat) :
    slot ∈ consumed.filterMap (primarySlot slotOf ranges) ↔ slot ∈ present := by
  apply aggregate_open_count_cannot_hide_a_missing_present_slot _ present
    (actual_consumed_prefix_keeps_primary_openings_distinct consumed tail slotOf kinds ranges passes)
  · intro selected member
    obtain ⟨marker, consumed, picked⟩ := List.mem_filterMap.mp member
    have fields := (primary_selection_reads_the_final_slot_start slotOf ranges marker selected).mp picked
    exact assigned marker consumed selected fields.1 fields.2.1
  · exact sameCount


/-! The actual marker cursor supplies chronological event batches. Its point
check supplies AtStartBatches; no assumption is made about ignored or unconsumed
marker order. Filtering the finite concatenation reconstructs every batch. -/

def AtStartBatches : Nat → List (List Frame) → Prop
  | _, [] => True
  | cursor, batch :: rest =>
    (∀ frame ∈ batch, frame.span.start = cursor) ∧ AtStartBatches (cursor + 1) rest

theorem chronological_batches_have_no_earlier_opening
    (cursor : Nat) (batches : List (List Frame))
    (ordered : AtStartBatches cursor batches) (frame : Frame)
    (member : frame ∈ batches.flatten) : cursor ≤ frame.span.start := by
  induction batches generalizing cursor with
  | nil => simp at member
  | cons batch rest ih =>
    rcases List.mem_append.mp member with here | later
    · exact Nat.le_of_eq (ordered.1 frame here).symm
    · have lower := ih (cursor + 1) ordered.2 later
      omega

theorem filtering_chronological_openings_recovers_the_exact_batch
    (cursor : Nat) (batches : List (List Frame))
    (ordered : AtStartBatches cursor batches) (index : Nat) (inside : index < batches.length) :
    PositiveEntryRollIndex.mixedOpenings batches.flatten (cursor + index) =
      batches.getD index [] := by
  induction batches generalizing cursor index with
  | nil => simp at inside
  | cons batch rest ih =>
    cases index with
    | zero =>
      have current : batch.filter (fun frame => decide (frame.span.start = cursor)) = batch := by
        apply List.filter_eq_self.mpr
        intro frame member
        exact decide_eq_true (ordered.1 frame member)
      have future : rest.flatten.filter (fun frame => decide (frame.span.start = cursor)) = [] := by
        apply finite_filter_is_empty_from_no_hit
        intro frame member
        have lower := chronological_batches_have_no_earlier_opening
          (cursor + 1) rest ordered.2 frame member
        exact decide_eq_false (by omega)
      simp only [Nat.add_zero, PositiveEntryRollIndex.mixedOpenings, List.flatten_cons,
        List.filter_append, current, future, List.append_nil, List.getD_cons_zero]
    | succ index =>
      have earlier : batch.filter
          (fun frame => decide (frame.span.start = cursor + (index + 1))) = [] := by
        apply finite_filter_is_empty_from_no_hit
        intro frame member
        have start := ordered.1 frame member
        exact decide_eq_false (by omega)
      have later := ih (cursor + 1) ordered.2 index (by simpa using inside)
      simpa only [PositiveEntryRollIndex.mixedOpenings, List.flatten_cons, List.filter_append,
        earlier, List.nil_append, List.getD_cons_succ, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using later

def buildBatchStacks (cursor : Nat) : List (List Frame) → List Frame → Option (List (List Frame))
  | [], _ => some []
  | batch :: rest, stack =>
    match PositiveEntryRollIndex.pushFrames batch (PositiveEntryRollIndex.popMixed cursor stack) with
    | none => none
    | some next =>
      match buildBatchStacks (cursor + 1) rest next with
      | none => none
      | some suffix => some (next :: suffix)

theorem actual_batch_walk_equals_the_filtered_sweep
    (frames : List Frame) (cursor : Nat) (batches : List (List Frame)) (stack : List Frame)
    (schedule : ∀ index, index < batches.length →
      PositiveEntryRollIndex.mixedOpenings frames (cursor + index) = batches.getD index []) :
    buildBatchStacks cursor batches stack = buildMixedStacks frames cursor batches.length stack := by
  induction batches generalizing cursor stack with
  | nil => rfl
  | cons batch rest ih =>
    have current : PositiveEntryRollIndex.mixedOpenings frames cursor = batch := by
      simpa only [Nat.add_zero, List.getD_cons_zero] using schedule 0 (by simp)
    have remaining : ∀ index, index < rest.length →
        PositiveEntryRollIndex.mixedOpenings frames ((cursor + 1) + index) = rest.getD index [] := by
      intro index inside
      simpa only [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        schedule (index + 1) (by simpa using inside)
    simp only [buildBatchStacks, buildMixedStacks,
      PositiveEntryRollIndex.mixedStep, current]
    cases stepped : PositiveEntryRollIndex.pushFrames batch
        (PositiveEntryRollIndex.popMixed cursor stack) with
    | none => rfl
    | some next => simp only [ih (cursor + 1) next remaining]

theorem normal_event_batches_derive_the_complete_roll_membership
    (batches : List (List Frame)) (stacks : List (List Frame)) (before : Nat)
    (ordered : AtStartBatches 0 batches) (positive : PositiveFrames batches.flatten)
    (accepted : buildBatchStacks 0 batches [] = some stacks)
    (inside : before < batches.length) :
    CompleteAncestors (rollRows batches.flatten) (rollRows (stacks.getD before [])) before := by
  have schedule := filtering_chronological_openings_recovers_the_exact_batch 0 batches ordered
  have sweep : buildMixedStacks batches.flatten 0 batches.length [] = some stacks := by
    rw [← actual_batch_walk_equals_the_filtered_sweep batches.flatten 0 batches [] schedule]
    exact accepted
  exact accepted_empty_start_sweep_constructs_complete_roll_membership
    batches.flatten batches.length before stacks positive sweep inside


/-! The runtime table stores local ordinals; query keys retain the Roll kind
bits. Frame.span.id is the full key's Nat value, never the local table slot. -/

def rollEncode (slot : Nat) : UInt16 := UInt16.ofNat (8192 + slot)
def rollDecode (raw : UInt16) : Nat := raw.toNat % 8192

theorem mask_bits_constructively (width bit : Nat) :
    (2 ^ width - 1).testBit bit = decide (bit < width) := by
  induction width generalizing bit with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_testBit, Nat.not_lt_zero, decide_false]
  | succ width inductionHypothesis =>
    have positive : 0 < 2 ^ width := Nat.two_pow_pos width
    cases bit with
    | zero =>
      rw [Nat.testBit_zero]
      have low : (2 ^ (width + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]
        omega
      simp only [low, Nat.zero_lt_succ, decide_true]
    | succ bit =>
      rw [Nat.testBit_succ]
      have rest : (2 ^ (width + 1) - 1) / 2 = 2 ^ width - 1 := by
        rw [Nat.pow_succ]
        omega
      rw [rest, inductionHypothesis]
      simp only [Nat.succ_lt_succ_iff]

theorem mask_by_explicit_bits (value width : Nat) :
    value &&& (2 ^ width - 1) = value % 2 ^ width := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, mask_bits_constructively]
  exact Bool.and_comm _ _

theorem low_thirteen_bits_are_the_original_local_ordinal (raw : UInt16) :
    raw.toNat &&& 8191 = rollDecode raw := by
  exact mask_by_explicit_bits raw.toNat 13

theorem bounded_roll_ordinal_round_trips_without_losing_kind (slot : Nat) (small : slot < 8192) :
    rollDecode (rollEncode slot) = slot := by
  have capacity : 8192 + slot < UInt16.size := by
    change 8192 + slot < 65536
    omega
  simp only [rollDecode, rollEncode, UInt16.toNat_ofNat_of_lt' capacity]
  omega

theorem bounded_roll_keys_are_injective
    (one two : Nat) (oneSmall : one < 8192) (twoSmall : two < 8192)
    (equal : rollEncode one = rollEncode two) : one = two := by
  have decoded := congrArg rollDecode equal
  simpa only [bounded_roll_ordinal_round_trips_without_losing_kind one oneSmall,
    bounded_roll_ordinal_round_trips_without_losing_kind two twoSmall] using decoded

theorem accepted_roll_bit_fields_reconstruct_the_full_original_key
    (raw : UInt16) (clear : raw.toNat &&& 32768 = 0) (kind : packedKind raw = 1) :
    rollEncode (rollDecode raw) = raw := by
  have bounded : raw.toNat < 65536 := raw.toNat_lt_size
  have highWord := Nat.and_div_two_pow (a := raw.toNat) (b := 32768) (n := 15)
  have high : raw.toNat / 32768 % 2 = 0 := by
    simpa only [show 2 ^ 15 = 32768 from rfl, clear, Nat.zero_div,
      show 32768 / 32768 = 1 from rfl, Nat.and_one_is_mod] using highWord.symm
  have belowReserved : raw.toNat < 32768 := by omega
  have kindField : packedKind raw = raw.toNat / 8192 % 4 := by
    unfold packedKind
    rw [Nat.shiftRight_eq_div_pow]
    exact mask_by_explicit_bits (raw.toNat / 2 ^ 13) 2
  have quotient : raw.toNat / 8192 = 1 := by omega
  have same : 8192 + rollDecode raw = raw.toNat := by
    unfold rollDecode
    omega
  simp only [rollEncode, same, UInt16.ofNat_toNat]

theorem original_decoder_and_roll_gate_supply_the_codec_fields
    (raw : UInt16) (scope : ScopeId)
    (decoded : decodeScope raw = some scope) (roll : rollGate scope = .ok true) :
    raw.toNat &&& 32768 = 0 ∧ packedKind raw = 1 := by
  have same := decoded_scope_keeps_full_raw raw scope decoded
  have nonAbsent : raw.toNat ≠ 65535 := by
    intro absentRaw
    simp only [rollGate, same, absentRaw, ↓reduceIte] at roll
    cases roll
  have kind : packedKind raw = 1 := by
    simp only [rollGate, same, nonAbsent, ↓reduceIte] at roll
    split at roll <;> first | assumption | cases roll
  have clear : raw.toNat &&& 32768 = 0 := by
    cases reserved : (raw.toNat &&& 32768) != 0 with
    | true =>
      simp only [decodeScope, nonAbsent, reserved, ↓reduceIte] at decoded
      cases decoded
    | false => simpa only [bne_eq_false_iff_eq] using reserved
  exact ⟨clear, kind⟩

theorem a_decoded_roll_reconstructs_its_exact_query_key
    (raw : UInt16) (scope : ScopeId)
    (decoded : decodeScope raw = some scope) (roll : rollGate scope = .ok true) :
    rollEncode (rollDecode raw) = raw := by
  have fields := original_decoder_and_roll_gate_supply_the_codec_fields raw scope decoded roll
  exact accepted_roll_bit_fields_reconstruct_the_full_original_key raw fields.1 fields.2

def ordinalWrite (parent : Nat → Option Nat) (slot : Nat) (outer : Option Nat) : Nat → Option Nat :=
  fun other => if other = slot then outer else parent other

def liftedParents (parent : Nat → Option Nat) (raw : UInt16) : Option UInt16 :=
  (parent (rollDecode raw)).map rollEncode

theorem literal_ordinal_parent_write_is_the_full_key_parent_write
    (parent : Nat → Option Nat) (slot other : Nat) (outer : Option Nat)
    (small : slot < 8192) (otherSmall : other < 8192) :
    liftedParents (ordinalWrite parent slot outer) (rollEncode other) =
      writeParent (liftedParents parent) (rollEncode slot) (outer.map rollEncode) (rollEncode other) := by
  by_cases same : other = slot
  · subst other
    simp only [liftedParents, ordinalWrite,
      bounded_roll_ordinal_round_trips_without_losing_kind slot small,
      writeParent, ↓reduceIte]
  · have different : rollEncode other ≠ rollEncode slot := by
      intro equal
      exact same (bounded_roll_keys_are_injective other slot otherSmall small equal)
    simp only [liftedParents, ordinalWrite,
      bounded_roll_ordinal_round_trips_without_losing_kind other otherSmall,
      writeParent, same, different, ↓reduceIte]


/-! Same immutable slot table on both sides. Slot bounds are from the whole
first pass, so an exit beyond the consumed cursor may still determine stop. -/

def tableBounds (slotOf : UInt16 → Option Nat) (ranges : Nat → RangeState)
    (raw : UInt16) : Option (Nat × Nat) :=
  (slotOf raw).map (fun slot => ((ranges slot).first, (ranges slot).stop))

def slotRow (keys : Nat → UInt16) (ranges : Nat → RangeState) (slot : Nat) : Row :=
  ⟨keys slot, (ranges slot).first, (ranges slot).stop⟩

def slotFrame (keys : Nat → UInt16) (rolls : Nat → Bool)
    (ranges : Nat → RangeState) (slot : Nat) : Frame :=
  ⟨rolls slot, ⟨(keys slot).toNat, (ranges slot).first, (ranges slot).stop⟩⟩

theorem actual_full_key_slot_frame_projects_to_the_same_query_row
    (keys : Nat → UInt16) (rolls : Nat → Bool) (ranges : Nat → RangeState) (slot : Nat) :
    rowOfFrame (slotFrame keys rolls ranges slot) = slotRow keys ranges slot := by
  simp only [rowOfFrame, slotFrame, slotRow, UInt16.ofNat_toNat]

theorem mapped_slot_roll_membership_is_literal
    (keys : Nat → UInt16) (rolls : Nat → Bool) (ranges : Nat → RangeState)
    (slots : List Nat) (row : Row) :
    row ∈ rollRows (slots.map (slotFrame keys rolls ranges)) ↔
      ∃ slot ∈ slots, rolls slot = true ∧ slotRow keys ranges slot = row := by
  constructor
  · intro member
    obtain ⟨frame, selected, rowSame⟩ := List.mem_map.mp member
    have fields := List.mem_filter.mp selected
    obtain ⟨slot, present, frameSame⟩ := List.mem_map.mp fields.1
    subst frame
    refine ⟨slot, present, fields.2, ?_⟩
    exact (actual_full_key_slot_frame_projects_to_the_same_query_row
      keys rolls ranges slot).symm.trans rowSame
  · intro selected
    obtain ⟨slot, present, roll, rowSame⟩ := selected
    apply List.mem_map.mpr
    refine ⟨slotFrame keys rolls ranges slot, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨slot, present, rfl⟩, roll⟩
    · exact (actual_full_key_slot_frame_projects_to_the_same_query_row
        keys rolls ranges slot).trans rowSame

theorem original_catalogue_rows_come_from_the_same_final_bounds
    (markers : List RawMarker) (slotOf : UInt16 → Option Nat)
    (ranges : Nat → RangeState) (row : Row)
    (member : row ∈ catalogue markers (tableBounds slotOf ranges)) :
    ∃ marker ∈ markers, ∃ slot, slotOf marker.rawScope = some slot ∧
      enterBit marker.tag = true ∧ rollGate ⟨marker.rawScope⟩ = .ok true ∧
      (⟨marker.rawScope, (ranges slot).first, (ranges slot).stop⟩ : Row) = row := by
  obtain ⟨marker, present, selected⟩ := List.mem_filterMap.mp member
  by_cases gate : enterBit marker.tag = true ∧ rollGate ⟨marker.rawScope⟩ = .ok true
  · cases found : slotOf marker.rawScope with
    | none => simp [markerRow, gate, tableBounds, found] at selected
    | some slot =>
      have same : (⟨marker.rawScope, (ranges slot).first, (ranges slot).stop⟩ : Row) = row := by
        simpa [markerRow, gate, tableBounds, found] using selected
      exact ⟨marker, present, slot, found, gate.1, gate.2, same⟩
  · simp [markerRow, gate] at selected

theorem a_selected_real_opening_supplies_the_original_catalogue_row
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (keys : Nat → UInt16) (rolls : Nat → Bool) (ranges : Nat → RangeState)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (slot : Nat) (opened : slot ∈ consumed.filterMap (primarySlot slotOf ranges))
    (roll : rolls slot = true) :
    slotRow keys ranges slot ∈ catalogue (consumed ++ tail) (tableBounds slotOf ranges) := by
  obtain ⟨marker, member, selected⟩ := List.mem_filterMap.mp opened
  have whole : marker ∈ consumed ++ tail := List.mem_append.mpr (Or.inl member)
  have fields := (primary_selection_reads_the_final_slot_start slotOf ranges marker slot).mp selected
  have enter := (raw_enter_and_constructor_enter_are_the_same marker (ranges slot).first).mp fields.2.2
  have kind : rollGate ⟨marker.rawScope⟩ = .ok true := by
    simpa only [roll] using sameKind marker whole slot fields.1
  apply List.mem_filterMap.mpr
  refine ⟨marker, whole, ?_⟩
  have selectedRow : markerRow (tableBounds slotOf ranges) marker =
      some ⟨marker.rawScope, (ranges slot).first, (ranges slot).stop⟩ := by
    simp [markerRow, enter.1, kind, tableBounds, fields.1]
  simpa only [slotRow, sameKey marker whole slot fields.1] using selectedRow


theorem real_prefix_coverage_equates_all_relevant_catalogue_members
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (keys : Nat → UInt16) (rolls : Nat → Bool) (kinds : Nat → CtorKind)
    (ranges : Nat → RangeState) (present : List Nat) (before count : Nat)
    (passes : RealSlotPasses (consumed ++ tail) slotOf kinds ranges)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (assigned : ∀ marker ∈ consumed ++ tail, ∀ slot, slotOf marker.rawScope = some slot →
      (ranges slot).first ≠ absent → slot ∈ present)
    (sameCount : (consumed.filterMap (primarySlot slotOf ranges)).length = present.length)
    (inside : before < count) (bounded : count ≤ absent) (row : Row) :
    (row ∈ catalogue (consumed ++ tail) (tableBounds slotOf ranges) ∧ Contains before row) ↔
      (row ∈ rollRows ((consumed.filterMap (primarySlot slotOf ranges)).map
        (slotFrame keys rolls ranges)) ∧ Contains before row) := by
  have cover := accepted_prefix_and_original_open_count_cover_every_present_slot
    consumed tail slotOf kinds ranges present passes
    (fun marker member slot found real =>
      assigned marker (List.mem_append.mpr (Or.inl member)) slot found real) sameCount
  constructor
  · intro selected
    obtain ⟨marker, member, slot, found, enter, kind, same⟩ :=
      original_catalogue_rows_come_from_the_same_final_bounds
        (consumed ++ tail) slotOf ranges row selected.1
    have real : (ranges slot).first ≠ absent := by
      intro missing
      have outside : row.first = absent := by rw [← same]; exact missing
      exact sentinel_start_cannot_contain_a_valid_event row before count absent
        outside bounded inside selected.2
    have inPresent := assigned marker member slot found real
    have isRoll : rolls slot = true := Except.ok.inj ((sameKind marker member slot found).symm.trans kind)
    refine ⟨(mapped_slot_roll_membership_is_literal keys rolls ranges _ row).mpr
      ⟨slot, (cover slot).mpr inPresent, isRoll, ?_⟩, selected.2⟩
    simpa only [slotRow, ← sameKey marker member slot found] using same
  · intro selected
    obtain ⟨slot, opened, roll, same⟩ :=
      (mapped_slot_roll_membership_is_literal keys rolls ranges _ row).mp selected.1
    refine ⟨?_, selected.2⟩
    rw [← same]
    exact a_selected_real_opening_supplies_the_original_catalogue_row
      consumed tail slotOf keys rolls ranges sameKey sameKind slot opened roll


/-! Actual mixed push/pop/save effects, including the unchanged binary no-op
on Roll links. The action list is a ghost log of the successful constructor;
no action, state or list is introduced in Rust. -/

inductive TraceAction where
  | push : Frame → TraceAction
  | pop : TraceAction
  | save : TraceAction

structure TraceState where
  stack : List Frame
  links : LinkState
  savedStacks : List (List Frame)

def initialTrace : TraceState := ⟨[], initialLinks, []⟩

def traceStep (state : TraceState) : TraceAction → Option TraceState
  | .push frame => some {
      state with
      stack := frame :: state.stack
      links := if frame.isRoll then pushLink state.links (rowOfFrame frame) else state.links
    }
  | .pop =>
    match state.stack with
    | [] => none
    | frame :: rest => some {
        state with
        stack := rest
        links := if frame.isRoll then popLink state.links state.links.active.tail else state.links
      }
  | .save => some {
      state with
      links := recordLinks state.links
      savedStacks := state.stack :: state.savedStacks
    }

def runTrace : TraceState → List TraceAction → Option TraceState
  | state, [] => some state
  | state, action :: rest =>
    match traceStep state action with
    | none => none
    | some next => runTrace next rest

def traceKeys : List TraceAction → List UInt16
  | [] => []
  | .push frame :: rest =>
    if frame.isRoll then (rowOfFrame frame).rawScope :: traceKeys rest else traceKeys rest
  | .pop :: rest => traceKeys rest
  | .save :: rest => traceKeys rest

def TraceProjection (state : TraceState) : Prop :=
  state.links.active = rollRows state.stack ∧
    state.links.recorded = state.savedStacks.map rollRows

theorem initial_trace_projects_the_actual_empty_stack : TraceProjection initialTrace := by
  simp [TraceProjection, initialTrace, initialLinks, rollRows]

theorem roll_projection_of_a_mixed_cons (frame : Frame) (rest : List Frame) :
    rollRows (frame :: rest) =
      if frame.isRoll then rowOfFrame frame :: rollRows rest else rollRows rest := by
  cases kind : frame.isRoll <;> simp [rollRows, kind]

theorem each_literal_trace_step_preserves_stack_and_saved_projection
    (state next : TraceState) (action : TraceAction)
    (projection : TraceProjection state) (accepted : traceStep state action = some next) :
    TraceProjection next := by
  cases action with
  | push frame =>
    cases kind : frame.isRoll <;>
      simp only [traceStep, kind, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at accepted <;>
      subst next <;>
      simp only [TraceProjection, pushLink, roll_projection_of_a_mixed_cons, kind,
        Bool.false_eq_true, ↓reduceIte, projection.1, projection.2, and_self]
  | pop =>
    cases stack : state.stack with
    | nil => simp [traceStep, stack] at accepted
    | cons frame rest =>
      have active : state.links.active =
          if frame.isRoll then rowOfFrame frame :: rollRows rest else rollRows rest := by
        rw [projection.1, stack, roll_projection_of_a_mixed_cons]
      cases kind : frame.isRoll <;>
        simp only [traceStep, stack, kind, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at accepted <;>
        subst next <;>
        simp only [TraceProjection, popLink, active, kind, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, projection.2, and_self]
  | save =>
    have same : { state with links := recordLinks state.links, savedStacks := state.stack :: state.savedStacks } = next := Option.some.inj accepted
    subst next
    simp only [TraceProjection, recordLinks, List.map_cons, projection.1, projection.2, and_self]

theorem accepted_trace_preserves_every_recorded_stack_projection
    (state result : TraceState) (actions : List TraceAction)
    (projection : TraceProjection state) (accepted : runTrace state actions = some result) :
    TraceProjection result := by
  induction actions generalizing state with
  | nil =>
    have same : state = result := Option.some.inj accepted
    subst result
    exact projection
  | cons action rest ih =>
    cases stepped : traceStep state action with
    | none => simp [runTrace, stepped] at accepted
    | some next =>
      have suffix : runTrace next rest = some result := by
        simpa only [runTrace, stepped] using accepted
      exact ih next (each_literal_trace_step_preserves_stack_and_saved_projection
        state next action projection stepped) suffix


/-- Distinct actual Roll openings supply every fresh-write premise. Freshness
is derived from the whole finite action list, never dynamically rechecked. -/
theorem distinct_actual_openings_construct_the_immutable_parent_trace
    (state result : TraceState) (actions : List TraceAction)
    (projection : TraceProjection state) (past : LinkConstruction state.links)
    (distinct : (traceKeys actions).Nodup)
    (fresh : ∀ key ∈ traceKeys actions, key ∉ state.links.used)
    (accepted : runTrace state actions = some result) : LinkConstruction result.links := by
  induction actions generalizing state with
  | nil =>
    have same : state = result := Option.some.inj accepted
    subst result
    exact past
  | cons action rest ih =>
    cases action with
    | push frame =>
      cases kind : frame.isRoll with
      | false =>
        let next : TraceState := { state with stack := frame :: state.stack }
        have stepped : traceStep state (.push frame) = some next := by
          simp only [traceStep, kind, Bool.false_eq_true, ↓reduceIte, next]
        have suffix : runTrace next rest = some result := by
          simpa only [runTrace, stepped] using accepted
        have tailDistinct : (traceKeys rest).Nodup := by
          simpa only [traceKeys, kind, Bool.false_eq_true, ↓reduceIte] using distinct
        have tailFresh : ∀ key ∈ traceKeys rest, key ∉ next.links.used := by
          simpa only [traceKeys, kind, Bool.false_eq_true, ↓reduceIte, next] using fresh
        exact ih next (each_literal_trace_step_preserves_stack_and_saved_projection
          state next (.push frame) projection stepped) past tailDistinct tailFresh suffix
      | true =>
        let row := rowOfFrame frame
        let next : TraceState := {
          state with stack := frame :: state.stack, links := pushLink state.links row }
        have stepped : traceStep state (.push frame) = some next := by
          simp only [traceStep, kind, ↓reduceIte, next, row]
        have suffix : runTrace next rest = some result := by
          simpa only [runTrace, stepped] using accepted
        have separated : row.rawScope ∉ traceKeys rest ∧ (traceKeys rest).Nodup := by
          exact List.nodup_cons.mp (by simpa only [traceKeys, kind, ↓reduceIte, row] using distinct)
        have headFresh : row.rawScope ∉ state.links.used :=
          fresh row.rawScope (by simp only [traceKeys, kind, ↓reduceIte, row]; exact List.Mem.head _)
        have tailFresh : ∀ key ∈ traceKeys rest, key ∉ next.links.used := by
          intro key member reused
          rcases List.mem_cons.mp reused with same | old
          · subst key
            exact separated.1 member
          · exact fresh key (by
              simp only [traceKeys, kind, ↓reduceIte]
              exact List.Mem.tail _ member) old
        exact ih next (each_literal_trace_step_preserves_stack_and_saved_projection
          state next (.push frame) projection stepped)
          (.push state.links past row headFresh) separated.2 tailFresh suffix
    | pop =>
      cases stack : state.stack with
      | nil => simp [runTrace, traceStep, stack] at accepted
      | cons frame remaining =>
        have active : state.links.active =
            if frame.isRoll then rowOfFrame frame :: rollRows remaining else rollRows remaining := by
          rw [projection.1, stack, roll_projection_of_a_mixed_cons]
        cases kind : frame.isRoll with
        | false =>
          let next : TraceState := { state with stack := remaining }
          have stepped : traceStep state .pop = some next := by
            simp only [traceStep, stack, kind, Bool.false_eq_true, ↓reduceIte, next]
          have suffix : runTrace next rest = some result := by
            simpa only [runTrace, stepped] using accepted
          exact ih next (each_literal_trace_step_preserves_stack_and_saved_projection
            state next .pop projection stepped) past distinct fresh suffix
        | true =>
          have shape : state.links.active = rowOfFrame frame :: rollRows remaining := by
            simpa only [kind, ↓reduceIte] using active
          let next : TraceState := {
            state with stack := remaining, links := popLink state.links (rollRows remaining) }
          have stepped : traceStep state .pop = some next := by
            simp only [traceStep, stack, kind, ↓reduceIte, shape, List.tail_cons, next]
          have suffix : runTrace next rest = some result := by
            simpa only [runTrace, stepped] using accepted
          exact ih next (each_literal_trace_step_preserves_stack_and_saved_projection
            state next .pop projection stepped)
            (.pop state.links past (rowOfFrame frame) (rollRows remaining) shape)
            distinct fresh suffix
    | save =>
      let next : TraceState := { state with links := recordLinks state.links, savedStacks := state.stack :: state.savedStacks }
      have stepped : traceStep state .save = some next := rfl
      have suffix : runTrace next rest = some result := by
        simpa only [runTrace, stepped] using accepted
      exact ih next (each_literal_trace_step_preserves_stack_and_saved_projection
        state next .save projection stepped) (.record state.links past) distinct fresh suffix

theorem final_actual_trace_readback_is_every_saved_roll_stack
    (actions : List TraceAction) (result : TraceState)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runTrace initialTrace actions = some result)
    (stack : List Frame) (saved : stack ∈ result.savedStacks) :
    follow result.links.parents (rollRows stack).length
      ((rollRows stack).head?.map Row.rawScope) = some ((rollRows stack).map Row.rawScope) := by
  have projection := accepted_trace_preserves_every_recorded_stack_projection
    initialTrace result actions initial_trace_projects_the_actual_empty_stack accepted
  have constructed := distinct_actual_openings_construct_the_immutable_parent_trace
    initialTrace result actions initial_trace_projects_the_actual_empty_stack .initial distinct
    (by simp [initialTrace, initialLinks]) accepted
  apply final_immutable_table_preserves_every_saved_chain_readback result.links constructed (rollRows stack)
  rw [projection.2]
  exact List.mem_map.mpr ⟨stack, saved, rfl⟩


theorem every_actual_opened_slot_has_the_same_full_key_lookup
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (keys : Nat → UInt16) (ranges : Nat → RangeState)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (slot : Nat) (opened : slot ∈ consumed.filterMap (primarySlot slotOf ranges)) :
    slotOf (keys slot) = some slot := by
  obtain ⟨marker, member, selected⟩ := List.mem_filterMap.mp opened
  have found := ((primary_selection_reads_the_final_slot_start slotOf ranges marker slot).mp selected).1
  have equal := sameKey marker (List.mem_append.mpr (Or.inl member)) slot found
  simpa only [equal] using found

theorem checked_full_key_projection_preserves_primary_slot_distinctness
    (slots : List Nat) (keys : Nat → UInt16) (slotOf : UInt16 → Option Nat)
    (distinct : slots.Nodup) (lookup : ∀ slot ∈ slots, slotOf (keys slot) = some slot) :
    (slots.map keys).Nodup := by
  induction slots with
  | nil => simp
  | cons slot rest ih =>
    have separated := List.nodup_cons.mp distinct
    apply List.nodup_cons.mpr
    constructor
    · intro repeated
      obtain ⟨other, member, same⟩ := List.mem_map.mp repeated
      have equal := congrArg slotOf same
      rw [lookup other (List.Mem.tail slot member), lookup slot (List.Mem.head _)] at equal
      have slotsEqual : other = slot := Option.some.inj equal
      subst other
      exact separated.1 member
    · exact ih separated.2 (fun other member => lookup other (List.Mem.tail slot member))

theorem actual_roll_push_trace_inherits_primary_distinctness
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (keys : Nat → UInt16) (rolls : Nat → Bool) (kinds : Nat → CtorKind)
    (ranges : Nat → RangeState) (actions : List TraceAction)
    (passes : RealSlotPasses (consumed ++ tail) slotOf kinds ranges)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (pushes : traceKeys actions =
      ((consumed.filterMap (primarySlot slotOf ranges)).filter rolls).map keys) :
    (traceKeys actions).Nodup := by
  rw [pushes]
  apply checked_full_key_projection_preserves_primary_slot_distinctness _ keys slotOf
  · exact (actual_consumed_prefix_keeps_primary_openings_distinct
      consumed tail slotOf kinds ranges passes).filter rolls
  · intro slot member
    exact every_actual_opened_slot_has_the_same_full_key_lookup
      consumed tail slotOf keys ranges sameKey slot (List.mem_filter.mp member).1


/-! Pointer keys are converted back to rows by the same immutable bounds
lookup; no local marker bit or alternate first match is introduced. -/

def restoreRows (bounds : UInt16 → Option (Nat × Nat)) : List UInt16 → Option (List Row)
  | [] => some []
  | key :: rest =>
    match bounds key, restoreRows bounds rest with
    | some (first, stop), some suffix => some (⟨key, first, stop⟩ :: suffix)
    | _, _ => none

theorem selected_catalogue_rows_keep_their_exact_bounds_lookup
    (markers : List RawMarker) (bounds : UInt16 → Option (Nat × Nat))
    (row : Row) (member : row ∈ catalogue markers bounds) :
    bounds row.rawScope = some (row.first, row.stop) := by
  obtain ⟨marker, present, selected⟩ := List.mem_filterMap.mp member
  by_cases gate : enterBit marker.tag = true ∧ rollGate ⟨marker.rawScope⟩ = .ok true
  · cases found : bounds marker.rawScope with
    | none => simp [markerRow, gate, found] at selected
    | some pair =>
      rcases pair with ⟨first, stop⟩
      have same : (⟨marker.rawScope, first, stop⟩ : Row) = row := by
        simpa [markerRow, gate, found] using selected
      subst row
      exact found
  · simp [markerRow, gate] at selected

theorem restoring_the_same_indexed_bounds_recovers_every_chain_row
    (bounds : UInt16 → Option (Nat × Nat)) (rows : List Row)
    (lookup : ∀ row ∈ rows, bounds row.rawScope = some (row.first, row.stop)) :
    restoreRows bounds (rows.map Row.rawScope) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have current := lookup row (List.Mem.head _)
    have suffix := ih (fun selected member => lookup selected (List.Mem.tail row member))
    cases row
    simp only [List.map_cons, restoreRows, current, suffix]

def indexedHardEdge (precedes : Bool) (markers : List RawMarker) (before after : Nat)
    (parent : UInt16 → Option UInt16) (fuel : Nat) (head : Option UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) : Result Bool :=
  if precedes then
    match follow parent fuel head with
    | none => .error .invariant
    | some keys =>
      match restoreRows bounds keys with
      | none => .error .invariant
      | some rows => hardEdge true markers before after rows
  else .ok false

theorem false_precedence_keeps_both_complete_paths_unconditional
    (markers : List RawMarker) (before after : Nat) (rows : List Row)
    (parent : UInt16 → Option UInt16) (fuel : Nat) (head : Option UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) :
    hardEdge false markers before after rows =
      indexedHardEdge false markers before after parent fuel head bounds := rfl


theorem normal_batch_walk_records_one_stack_per_actual_event
    (cursor : Nat) (batches : List (List Frame)) (initial : List Frame)
    (stacks : List (List Frame))
    (accepted : buildBatchStacks cursor batches initial = some stacks) :
    stacks.length = batches.length := by
  induction batches generalizing cursor initial stacks with
  | nil =>
    have same : ([] : List (List Frame)) = stacks := Option.some.inj accepted
    rw [← same]
  | cons batch rest ih =>
    cases stepped : PositiveEntryRollIndex.pushFrames batch
        (PositiveEntryRollIndex.popMixed cursor initial) with
    | none => simp [buildBatchStacks, stepped] at accepted
    | some next =>
      cases suffixResult : buildBatchStacks (cursor + 1) rest next with
      | none => simp [buildBatchStacks, stepped, suffixResult] at accepted
      | some suffix =>
        have same : next :: suffix = stacks := by
          simpa only [buildBatchStacks, stepped, suffixResult, Option.some.injEq] using accepted
        rw [← same]
        simp only [List.length_cons, ih (cursor + 1) next suffix suffixResult]

theorem bounded_finite_lookup_is_a_member
    {α : Type} (items : List α) (index : Nat) (fallback : α) (inside : index < items.length) :
    items.getD index fallback ∈ items := by
  induction items generalizing index with
  | nil => simp at inside
  | cons item rest ih =>
    cases index with
    | zero => exact List.Mem.head _
    | succ index => exact List.Mem.tail item (ih index (by simp only [List.length_cons] at inside; omega))

/-- Every premise here is a literal first-pass or successful event-trace fact:
no ancestor completeness, query totality, unique marker, unique exit, sorted
ordinal or result equality is assumed. The frame and action lists are ghost
projections of the one successful constructor walk. -/
theorem accepted_constructor_execution_derives_the_actual_ancestor_result
    (consumed tail : List RawMarker) (slotOf : UInt16 → Option Nat)
    (keys : Nat → UInt16) (rolls : Nat → Bool) (kinds : Nat → CtorKind)
    (ranges : Nat → RangeState) (present : List Nat)
    (batches : List (List Frame)) (actions : List TraceAction) (final : TraceState)
    (before after : Nat)
    (passes : RealSlotPasses (consumed ++ tail) slotOf kinds ranges)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      slotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (assigned : ∀ marker ∈ consumed ++ tail, ∀ slot, slotOf marker.rawScope = some slot →
      (ranges slot).first ≠ absent → slot ∈ present)
    (sameCount : (consumed.filterMap (primarySlot slotOf ranges)).length = present.length)
    (partition : batches.flatten =
      (consumed.filterMap (primarySlot slotOf ranges)).map (slotFrame keys rolls ranges))
    (ordered : AtStartBatches 0 batches) (positive : PositiveFrames batches.flatten)
    (batchRun : buildBatchStacks 0 batches [] = some final.savedStacks.reverse)
    (pushes : traceKeys actions =
      ((consumed.filterMap (primarySlot slotOf ranges)).filter rolls).map keys)
    (traceRun : runTrace initialTrace actions = some final)
    (inside : before < batches.length) (bounded : batches.length ≤ absent) :
    let chain := rollRows (final.savedStacks.reverse.getD before [])
    hardEdge true (consumed ++ tail) before after
        (catalogue (consumed ++ tail) (tableBounds slotOf ranges)) =
      indexedHardEdge true (consumed ++ tail) before after final.links.parents chain.length
        (chain.head?.map Row.rawScope) (tableBounds slotOf ranges) := by
  let chain := rollRows (final.savedStacks.reverse.getD before [])
  have counted := real_prefix_coverage_equates_all_relevant_catalogue_members
    consumed tail slotOf keys rolls kinds ranges present before batches.length passes
    sameKey sameKind assigned sameCount inside bounded
  have swept := normal_event_batches_derive_the_complete_roll_membership
    batches final.savedStacks.reverse before ordered positive batchRun inside
  have complete : CompleteAncestors
      (catalogue (consumed ++ tail) (tableBounds slotOf ranges)) chain before := by
    intro row
    have membership := swept row
    rw [partition] at membership
    exact membership.trans (counted row).symm
  have total := extracted_catalogue_has_total_original_queries
    (consumed ++ tail) (tableBounds slotOf ranges)
  have equal := unchanged_precedence_guard_keeps_the_whole_result true
    (consumed ++ tail) _ chain before after total complete
  have distinct := actual_roll_push_trace_inherits_primary_distinctness
    consumed tail slotOf keys rolls kinds ranges actions passes sameKey pushes
  have count := normal_batch_walk_records_one_stack_per_actual_event
    0 batches [] final.savedStacks.reverse batchRun
  have saved : final.savedStacks.reverse.getD before [] ∈ final.savedStacks := by
    apply List.mem_reverse.mp
    exact bounded_finite_lookup_is_a_member final.savedStacks.reverse before [] (by omega)
  have pointers := final_actual_trace_readback_is_every_saved_roll_stack
    actions final distinct traceRun (final.savedStacks.reverse.getD before []) saved
  change follow final.links.parents chain.length (chain.head?.map Row.rawScope) =
    some (chain.map Row.rawScope) at pointers
  have restored : restoreRows (tableBounds slotOf ranges) (chain.map Row.rawScope) = some chain := by
    apply restoring_the_same_indexed_bounds_recovers_every_chain_row
    intro row member
    exact selected_catalogue_rows_keep_their_exact_bounds_lookup (consumed ++ tail)
      (tableBounds slotOf ranges) row ((complete row).mp member).1
  change _ = indexedHardEdge true _ _ _ _ chain.length (chain.head?.map Row.rawScope) _
  simp only [indexedHardEdge, ↓reduceIte]
  simp only [pointers, restored]
  exact equal


/-! Zero source extent is an actual early return. No event walk or populated
head table is invented: the runtime's source_scopes==0 guard yields no head. -/

theorem literal_layout_extent_never_decreases
    (markers : List RawMarker) (initial result : LayoutSummary)
    (accepted : layoutLoop initial markers = some result) : initial.extent ≤ result.extent := by
  induction markers generalizing initial with
  | nil =>
    have same : initial = result := Option.some.inj accepted
    rw [same]
    exact Nat.le_refl _
  | cons marker rest ih =>
    cases decoded : decodeScope marker.rawScope with
    | none => simp [layoutLoop, decoded] at accepted
    | some scope =>
      have suffix : layoutLoop (advanceLayout initial scope) rest = some result := by
        simpa only [layoutLoop, decoded] using accepted
      have next := ih (advanceLayout initial scope) suffix
      have step : initial.extent ≤ (advanceLayout initial scope).extent := by
        by_cases absentScope : scope.raw.toNat = 65535
        · simp only [advanceLayout, absentScope, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [advanceLayout, absentScope, ↓reduceIte]
          exact Nat.le_max_left _ _
      exact Nat.le_trans step next

theorem zero_extent_layout_has_only_absent_raw_scopes
    (markers : List RawMarker) (initial result : LayoutSummary)
    (accepted : layoutLoop initial markers = some result) (zero : result.extent = 0) :
    ∀ marker ∈ markers, marker.rawScope.toNat = 65535 := by
  induction markers generalizing initial with
  | nil => simp
  | cons head tail ih =>
    cases decoded : decodeScope head.rawScope with
    | none => simp [layoutLoop, decoded] at accepted
    | some scope =>
      have suffix : layoutLoop (advanceLayout initial scope) tail = some result := by
        simpa only [layoutLoop, decoded] using accepted
      have extent := literal_layout_extent_never_decreases tail (advanceLayout initial scope) result suffix
      have rawSame := decoded_scope_keeps_full_raw head.rawScope scope decoded
      have headAbsent : head.rawScope.toNat = 65535 := by
        by_cases absentScope : scope.raw.toNat = 65535
        · simpa only [rawSame] using absentScope
        · simp only [advanceLayout, absentScope, ↓reduceIte, zero] at extent
          have positive : 1 ≤ max initial.extent ((scope.raw.toNat &&& 8191) + 1) :=
            Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_max_right _ _)
          omega
      intro marker member
      rcases List.mem_cons.mp member with same | later
      · subst marker
        exact headAbsent
      · exact ih (advanceLayout initial scope) suffix marker later

theorem absent_raw_scopes_make_the_original_roll_catalogue_empty
    (markers : List RawMarker) (bounds : UInt16 → Option (Nat × Nat))
    (absentScopes : ∀ marker ∈ markers, marker.rawScope.toNat = 65535) :
    catalogue markers bounds = [] := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
    have absent := absentScopes marker (List.Mem.head _)
    have remaining := ih (fun selected member => absentScopes selected (List.Mem.tail marker member))
    have missing : markerRow bounds marker = none := by
      simp [markerRow, rollGate, absent]
    simpa only [catalogue, List.filterMap_cons, missing] using remaining

theorem actual_zero_extent_early_return_preserves_the_complete_query
    (columnFits : Bool) (markers : List RawMarker) (summary : LayoutSummary)
    (accepted : layout columnFits markers = some summary) (zero : summary.extent = 0)
    (precedes : Bool) (before after : Nat) (parent : UInt16 → Option UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) :
    hardEdge precedes markers before after (catalogue markers bounds) =
      indexedHardEdge precedes markers before after parent 0 none bounds := by
  cases columnFits with
  | false => simp [layout] at accepted
  | true =>
    have loop : layoutLoop ⟨0, false⟩ markers = some summary := by
      simpa only [layout, ↓reduceIte] using accepted
    have absentScopes := zero_extent_layout_has_only_absent_raw_scopes
      markers ⟨0, false⟩ summary loop zero
    have empty := absent_raw_scopes_make_the_original_roll_catalogue_empty markers bounds absentScopes
    cases precedes <;> simp only [empty, hardEdge, indexedHardEdge, follow,
      restoreRows, scan, Bool.false_eq_true, ↓reduceIte]

/-! An independently stepped current pointer and recorded head table. These
are the existing constructor fields, represented with full keys. They are not
defined from the ghost active stack; their agreement is established below. -/

def actionKeys : TraceAction → List UInt16
  | .push frame => if frame.isRoll then [(rowOfFrame frame).rawScope] else []
  | .pop | .save => []

theorem trace_keys_split_at_the_literal_action (action : TraceAction) (rest : List TraceAction) :
    traceKeys (action :: rest) = actionKeys action ++ traceKeys rest := by
  cases action with
  | push frame => cases roll : frame.isRoll <;> simp [traceKeys, actionKeys, roll]
  | pop => rfl
  | save => rfl

theorem literal_trace_step_records_exactly_its_new_roll_key
    (state next : TraceState) (action : TraceAction)
    (accepted : traceStep state action = some next) :
    next.links.used = actionKeys action ++ state.links.used := by
  cases action with
  | push frame =>
    cases roll : frame.isRoll <;>
      simp only [traceStep, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at accepted <;>
      subst next <;> simp [actionKeys, roll, pushLink]
  | pop =>
    cases stack : state.stack with
    | nil => simp [traceStep, stack] at accepted
    | cons frame rest =>
      cases roll : frame.isRoll <;>
        simp only [traceStep, stack, roll, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at accepted <;>
        subst next <;> rfl
  | save =>
    have same : { state with links := recordLinks state.links, savedStacks := state.stack :: state.savedStacks } = next := Option.some.inj accepted
    subst next
    rfl

theorem one_actual_trace_step_extends_the_constructed_parent_table
    (state next : TraceState) (action : TraceAction)
    (projection : TraceProjection state) (past : LinkConstruction state.links)
    (fresh : ∀ key ∈ actionKeys action, key ∉ state.links.used)
    (accepted : traceStep state action = some next) : LinkConstruction next.links := by
  cases action with
  | push frame =>
    cases roll : frame.isRoll with
    | false =>
      have same : { state with stack := frame :: state.stack } = next := by
        simpa only [traceStep, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] using accepted
      subst next
      exact past
    | true =>
      have same : { state with stack := frame :: state.stack, links := pushLink state.links (rowOfFrame frame) } = next := by
        simpa only [traceStep, roll, ↓reduceIte, Option.some.injEq] using accepted
      subst next
      exact .push state.links past (rowOfFrame frame)
        (fresh _ (by simp [actionKeys, roll]))
  | pop =>
    cases stack : state.stack with
    | nil => simp [traceStep, stack] at accepted
    | cons frame rest =>
      cases roll : frame.isRoll with
      | false =>
        have same : { state with stack := rest } = next := by
          simpa only [traceStep, stack, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] using accepted
        subst next
        exact past
      | true =>
        have shape : state.links.active = rowOfFrame frame :: rollRows rest := by
          simpa only [stack, roll_projection_of_a_mixed_cons, roll, ↓reduceIte] using projection.1
        have same : { state with stack := rest, links := popLink state.links (rollRows rest) } = next := by
          simpa only [traceStep, stack, roll, ↓reduceIte, shape, List.tail_cons, Option.some.injEq] using accepted
        subst next
        exact .pop state.links past (rowOfFrame frame) (rollRows rest) shape
  | save =>
    have same : { state with links := recordLinks state.links, savedStacks := state.stack :: state.savedStacks } = next := Option.some.inj accepted
    subst next
    exact .record state.links past

structure PointerState where
  parents : UInt16 → Option UInt16
  current : Option UInt16
  heads : List (Option UInt16)

structure LiteralTraceState where
  trace : TraceState
  pointers : PointerState

def initialLiteralTrace : LiteralTraceState :=
  ⟨initialTrace, ⟨fun _ => none, none, []⟩⟩

def pointerStep (state : LiteralTraceState) : TraceAction → PointerState
  | .push frame =>
    if frame.isRoll then {
      state.pointers with
      parents := writeParent state.pointers.parents (rowOfFrame frame).rawScope state.pointers.current
      current := some (rowOfFrame frame).rawScope
    } else state.pointers
  | .pop =>
    match state.trace.stack with
    | [] => state.pointers
    | frame :: _ =>
      if frame.isRoll then {
        state.pointers with current := state.pointers.parents (rowOfFrame frame).rawScope
      } else state.pointers
  | .save => { state.pointers with heads := state.pointers.current :: state.pointers.heads }

def literalTraceStep (state : LiteralTraceState) (action : TraceAction) : Option LiteralTraceState :=
  (traceStep state.trace action).map (fun next => ⟨next, pointerStep state action⟩)

def runLiteralTrace : LiteralTraceState → List TraceAction → Option LiteralTraceState
  | state, [] => some state
  | state, action :: rest =>
    match literalTraceStep state action with
    | none => none
    | some next => runLiteralTrace next rest

def PointerAgreement (state : LiteralTraceState) : Prop :=
  state.pointers.parents = state.trace.links.parents ∧
  state.pointers.current = state.trace.links.active.head?.map Row.rawScope ∧
  state.pointers.heads = state.trace.links.recorded.map (fun chain => chain.head?.map Row.rawScope)

theorem initial_literal_pointers_agree_with_the_empty_constructor :
    PointerAgreement initialLiteralTrace := by
  simp [PointerAgreement, initialLiteralTrace, initialTrace, initialLinks]

theorem accepted_literal_pointer_step_has_the_same_stack_execution
    (state next : LiteralTraceState) (action : TraceAction)
    (accepted : literalTraceStep state action = some next) :
    traceStep state.trace action = some next.trace ∧ next.pointers = pointerStep state action := by
  cases stepped : traceStep state.trace action with
  | none => simp [literalTraceStep, stepped] at accepted
  | some trace =>
    have same : (⟨trace, pointerStep state action⟩ : LiteralTraceState) = next := by
      simpa only [literalTraceStep, stepped, Option.map_some, Option.some.injEq] using accepted
    subst next
    exact ⟨rfl, rfl⟩

theorem actual_current_and_recorded_heads_follow_the_constructed_stack
    (state next : LiteralTraceState) (action : TraceAction)
    (projection : TraceProjection state.trace) (past : LinkConstruction state.trace.links)
    (agreement : PointerAgreement state)
    (accepted : literalTraceStep state action = some next) : PointerAgreement next := by
  obtain ⟨stepped, pointers⟩ := accepted_literal_pointer_step_has_the_same_stack_execution
    state next action accepted
  have parents := agreement.1
  have current := agreement.2.1
  have heads := agreement.2.2
  cases action with
  | push frame =>
    cases roll : frame.isRoll <;>
      simp only [traceStep, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at stepped <;>
      simp only [PointerAgreement, pointers, pointerStep, roll, Bool.false_eq_true, ↓reduceIte,
        stepped.symm, pushLink, List.head?_cons, Option.map_some, parents, current, heads, and_self]
  | pop =>
    cases stack : state.trace.stack with
    | nil => simp [traceStep, stack] at stepped
    | cons frame rest =>
      cases roll : frame.isRoll with
      | false =>
        have same : { state.trace with stack := rest } = next.trace := by
          simpa only [traceStep, stack, roll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] using stepped
        simp only [PointerAgreement, pointers, pointerStep, stack, roll, Bool.false_eq_true,
          ↓reduceIte, same.symm, parents, current, heads, and_self]
      | true =>
        have shape : state.trace.links.active = rowOfFrame frame :: rollRows rest := by
          simpa only [stack, roll_projection_of_a_mixed_cons, roll, ↓reduceIte] using projection.1
        have valid := (actual_link_effects_preserve_every_recorded_event_chain state.trace.links past).1
        rw [shape] at valid
        have parent := (popping_a_roll_restores_its_existing_parent_chain
          state.trace.links.parents state.trace.links.used (rowOfFrame frame) (rollRows rest) valid).1
        have same : { state.trace with stack := rest, links := popLink state.trace.links (rollRows rest) } = next.trace := by
          simpa only [traceStep, stack, roll, ↓reduceIte, shape, List.tail_cons, Option.some.injEq] using stepped
        simp only [PointerAgreement, pointers, pointerStep, stack, roll, ↓reduceIte,
          same.symm, popLink, parents, parent, heads, and_self]
  | save =>
    have same : { state.trace with links := recordLinks state.trace.links, savedStacks := state.trace.stack :: state.trace.savedStacks } = next.trace := Option.some.inj stepped
    simp only [PointerAgreement, pointers, pointerStep, same.symm, recordLinks,
      List.map_cons, parents, current, heads, and_self]

theorem a_successful_literal_trace_preserves_pointer_agreement
    (state result : LiteralTraceState) (actions : List TraceAction)
    (projection : TraceProjection state.trace) (past : LinkConstruction state.trace.links)
    (agreement : PointerAgreement state) (distinct : (traceKeys actions).Nodup)
    (fresh : ∀ key ∈ traceKeys actions, key ∉ state.trace.links.used)
    (accepted : runLiteralTrace state actions = some result) : PointerAgreement result := by
  induction actions generalizing state with
  | nil =>
    have same : state = result := Option.some.inj accepted
    subst result
    exact agreement
  | cons action rest ih =>
    cases stepped : literalTraceStep state action with
    | none => simp [runLiteralTrace, stepped] at accepted
    | some next =>
      have suffix : runLiteralTrace next rest = some result := by
        simpa only [runLiteralTrace, stepped] using accepted
      have traceStep := (accepted_literal_pointer_step_has_the_same_stack_execution
        state next action stepped).1
      have separated : (actionKeys action ++ traceKeys rest).Nodup := by
        simpa only [trace_keys_split_at_the_literal_action] using distinct
      have pieces := List.nodup_append.mp separated
      have freshCurrent : ∀ key ∈ actionKeys action, key ∉ state.trace.links.used := by
        intro key member
        apply fresh key
        rw [trace_keys_split_at_the_literal_action]
        exact List.mem_append.mpr (Or.inl member)
      have freshRest : ∀ key ∈ traceKeys rest, key ∉ next.trace.links.used := by
        intro key member reused
        rw [literal_trace_step_records_exactly_its_new_roll_key state.trace next.trace action traceStep] at reused
        rcases List.mem_append.mp reused with added | old
        · exact pieces.2.2 key added key member rfl
        · exact fresh key (by
            rw [trace_keys_split_at_the_literal_action]
            exact List.mem_append.mpr (Or.inr member)) old
      exact ih next
        (each_literal_trace_step_preserves_stack_and_saved_projection state.trace next.trace action projection traceStep)
        (one_actual_trace_step_extends_the_constructed_parent_table state.trace next.trace action
          projection past freshCurrent traceStep)
        (actual_current_and_recorded_heads_follow_the_constructed_stack state next action
          projection past agreement stepped)
        pieces.2.1 freshRest suffix

theorem successful_literal_trace_projects_the_whole_original_trace
    (state result : LiteralTraceState) (actions : List TraceAction)
    (accepted : runLiteralTrace state actions = some result) :
    runTrace state.trace actions = some result.trace := by
  induction actions generalizing state with
  | nil =>
    have same : state = result := Option.some.inj accepted
    subst result
    rfl
  | cons action rest ih =>
    cases stepped : literalTraceStep state action with
    | none => simp [runLiteralTrace, stepped] at accepted
    | some next =>
      have suffix : runLiteralTrace next rest = some result := by
        simpa only [runLiteralTrace, stepped] using accepted
      have traceStep := (accepted_literal_pointer_step_has_the_same_stack_execution
        state next action stepped).1
      simpa only [runTrace, traceStep] using ih next suffix

theorem final_literal_pointer_table_and_heads_are_the_recorded_chains
    (actions : List TraceAction) (final : LiteralTraceState)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runLiteralTrace initialLiteralTrace actions = some final) :
    final.pointers.parents = final.trace.links.parents ∧
    final.pointers.heads = final.trace.savedStacks.map
      (fun stack => (rollRows stack).head?.map Row.rawScope) := by
  have agreement := a_successful_literal_trace_preserves_pointer_agreement
    initialLiteralTrace final actions initial_trace_projects_the_actual_empty_stack .initial
    initial_literal_pointers_agree_with_the_empty_constructor distinct
    (by simp [initialLiteralTrace, initialTrace, initialLinks]) accepted
  have traced := successful_literal_trace_projects_the_whole_original_trace
    initialLiteralTrace final actions accepted
  have projection := accepted_trace_preserves_every_recorded_stack_projection
    initialTrace final.trace actions initial_trace_projects_the_actual_empty_stack traced
  refine ⟨agreement.1, ?_⟩
  rw [agreement.2.2, projection.2, List.map_map]
  rfl

def literalSlotOf (raw : UInt16) : Option Nat :=
  if raw.toNat = absent then none else some (rollDecode raw)

theorem a_selected_roll_is_never_the_absent_scope
    (raw : UInt16) (roll : rollGate ⟨raw⟩ = .ok true) : raw.toNat ≠ absent := by
  intro missing
  change raw.toNat = 65535 at missing
  simp only [rollGate, missing, ↓reduceIte] at roll
  cases roll

/-- The projected final-row lookup is total for a selected Roll, including a
sentinel-start phantom. The guarded lookup theorem below additionally discharges
the actual extent and stored-kind checks of source_scope_bounds. -/
theorem every_selected_roll_has_its_literal_final_bounds
    (raw : UInt16) (ranges : Nat → RangeState)
    (roll : rollGate ⟨raw⟩ = .ok true) :
    tableBounds literalSlotOf ranges raw =
      some ((ranges (rollDecode raw)).first, (ranges (rollDecode raw)).stop) := by
  have present := a_selected_roll_is_never_the_absent_scope raw roll
  simp only [tableBounds, literalSlotOf, present, ↓reduceIte, Option.map_some]

theorem original_selected_getter_cannot_silently_drop_a_missing_bound
    (marker : RawMarker) (ranges : Nat → RangeState)
    (enter : enterBit marker.tag = true) (roll : rollGate ⟨marker.rawScope⟩ = .ok true) :
    markerRow (tableBounds literalSlotOf ranges) marker =
      some ⟨marker.rawScope, (ranges (rollDecode marker.rawScope)).first,
        (ranges (rollDecode marker.rawScope)).stop⟩ := by
  simp only [markerRow, enter, roll, and_self, ↓reduceIte,
    every_selected_roll_has_its_literal_final_bounds marker.rawScope ranges roll]

theorem finite_mapped_lookup_reads_the_same_recorded_entry
    {α β : Type} (items : List α) (map : α → β) (index : Nat) (fallback : α) :
    (items.map map).getD index (map fallback) = map (items.getD index fallback) := by
  induction items generalizing index with
  | nil => rfl
  | cons item rest ih =>
    cases index with
    | zero => rfl
    | succ index => exact ih index

theorem actual_recorded_roll_head_is_the_saved_stack_head
    (actions : List TraceAction) (final : LiteralTraceState)
    (distinct : (traceKeys actions).Nodup)
    (accepted : runLiteralTrace initialLiteralTrace actions = some final) (event : Nat) :
    final.pointers.heads.reverse.getD event none =
      (rollRows (final.trace.savedStacks.reverse.getD event [])).head?.map Row.rawScope := by
  have heads := (final_literal_pointer_table_and_heads_are_the_recorded_chains
    actions final distinct accepted).2
  rw [heads, ← List.map_reverse]
  exact finite_mapped_lookup_reads_the_same_recorded_entry final.trace.savedStacks.reverse
    (fun stack => (rollRows stack).head?.map Row.rawScope) event []

/-- This form starts from the separately recorded pointer head and follows
the separately updated parent table. Neither input is replaced with a ghost
chain head as a premise. The branch uses the actual local-ordinal lookup, so
selected getter bounds are total by the two preceding literal-table lemmas. -/
theorem accepted_literal_constructor_uses_its_actual_recorded_head_and_parents
    (consumed tail : List RawMarker) (keys : Nat → UInt16)
    (rolls : Nat → Bool) (kinds : Nat → CtorKind)
    (ranges : Nat → RangeState) (present : List Nat)
    (batches : List (List Frame)) (actions : List TraceAction) (final : LiteralTraceState)
    (before after : Nat)
    (passes : RealSlotPasses (consumed ++ tail) literalSlotOf kinds ranges)
    (sameKey : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → marker.rawScope = keys slot)
    (sameKind : ∀ marker ∈ consumed ++ tail, ∀ slot,
      literalSlotOf marker.rawScope = some slot → rollGate ⟨marker.rawScope⟩ = .ok (rolls slot))
    (assigned : ∀ marker ∈ consumed ++ tail, ∀ slot, literalSlotOf marker.rawScope = some slot →
      (ranges slot).first ≠ absent → slot ∈ present)
    (sameCount : (consumed.filterMap (primarySlot literalSlotOf ranges)).length = present.length)
    (partition : batches.flatten =
      (consumed.filterMap (primarySlot literalSlotOf ranges)).map (slotFrame keys rolls ranges))
    (ordered : AtStartBatches 0 batches) (positive : PositiveFrames batches.flatten)
    (batchRun : buildBatchStacks 0 batches [] = some final.trace.savedStacks.reverse)
    (pushes : traceKeys actions =
      ((consumed.filterMap (primarySlot literalSlotOf ranges)).filter rolls).map keys)
    (literalRun : runLiteralTrace initialLiteralTrace actions = some final)
    (inside : before < batches.length) (bounded : batches.length ≤ absent) :
    let chain := rollRows (final.trace.savedStacks.reverse.getD before [])
    hardEdge true (consumed ++ tail) before after
        (catalogue (consumed ++ tail) (tableBounds literalSlotOf ranges)) =
      indexedHardEdge true (consumed ++ tail) before after final.pointers.parents chain.length
        (final.pointers.heads.reverse.getD before none) (tableBounds literalSlotOf ranges) := by
  have distinct := actual_roll_push_trace_inherits_primary_distinctness
    consumed tail literalSlotOf keys rolls kinds ranges actions passes sameKey pushes
  have traceRun := successful_literal_trace_projects_the_whole_original_trace
    initialLiteralTrace final actions literalRun
  have result := accepted_constructor_execution_derives_the_actual_ancestor_result
    consumed tail literalSlotOf keys rolls kinds ranges present batches actions final.trace
    before after passes sameKey sameKind assigned sameCount partition ordered positive
    batchRun pushes traceRun inside bounded
  have pointers := (final_literal_pointer_table_and_heads_are_the_recorded_chains
    actions final distinct literalRun).1
  have head := actual_recorded_roll_head_is_the_saved_stack_head actions final distinct literalRun before
  simpa only [pointers, head] using result

theorem layout_keeps_every_previously_detected_roll
    (markers : List RawMarker) (initial result : LayoutSummary)
    (accepted : layoutLoop initial markers = some result) (present : initial.rolls = true) :
    result.rolls = true := by
  induction markers generalizing initial with
  | nil =>
    have same : initial = result := Option.some.inj accepted
    exact same ▸ present
  | cons marker rest ih =>
    cases decoded : decodeScope marker.rawScope with
    | none => simp [layoutLoop, decoded] at accepted
    | some scope =>
      have suffix : layoutLoop (advanceLayout initial scope) rest = some result := by
        simpa only [layoutLoop, decoded] using accepted
      apply ih (advanceLayout initial scope) suffix
      by_cases missing : scope.raw.toNat = 65535 <;>
        simp only [advanceLayout, missing, ↓reduceIte, present, Bool.true_or]

theorem absent_roll_column_excludes_every_selected_raw_roll
    (markers : List RawMarker) (initial result : LayoutSummary)
    (accepted : layoutLoop initial markers = some result) (noRollColumn : result.rolls = false) :
    ∀ marker ∈ markers, rollGate ⟨marker.rawScope⟩ ≠ .ok true := by
  induction markers generalizing initial with
  | nil => simp
  | cons head rest ih =>
    cases decoded : decodeScope head.rawScope with
    | none => simp [layoutLoop, decoded] at accepted
    | some scope =>
      have suffix : layoutLoop (advanceLayout initial scope) rest = some result := by
        simpa only [layoutLoop, decoded] using accepted
      have noHead : rollGate ⟨head.rawScope⟩ ≠ .ok true := by
        intro roll
        have same := decoded_scope_keeps_full_raw head.rawScope scope decoded
        have gate : rollGate scope = .ok true := by simpa only [rollGate, same] using roll
        have fields := original_decoder_and_roll_gate_supply_the_codec_fields
          head.rawScope scope decoded gate
        have nonAbsent := a_selected_roll_is_never_the_absent_scope head.rawScope roll
        have detected : (advanceLayout initial scope).rolls = true := by
          simp only [advanceLayout, same, absent] at nonAbsent ⊢
          simp only [nonAbsent, ↓reduceIte, fields.2,
            show ((1 : Nat) == 1) = true from rfl, Bool.or_true]
        have kept := layout_keeps_every_previously_detected_roll
          rest (advanceLayout initial scope) result suffix detected
        rw [noRollColumn] at kept
        cases kept
      intro marker member
      rcases List.mem_cons.mp member with same | later
      · subst marker
        exact noHead
      · exact ih (advanceLayout initial scope) suffix marker later

theorem a_layout_without_a_roll_column_has_an_empty_roll_catalogue
    (markers : List RawMarker) (bounds : UInt16 → Option (Nat × Nat))
    (noRoll : ∀ marker ∈ markers, rollGate ⟨marker.rawScope⟩ ≠ .ok true) :
    catalogue markers bounds = [] := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
    have noHead := noRoll marker (List.Mem.head _)
    have tail := ih (fun selected member => noRoll selected (List.Mem.tail marker member))
    have skipped : markerRow bounds marker = none := by simp [markerRow, noHead]
    simpa only [catalogue, List.filterMap_cons, skipped] using tail

theorem missing_roll_head_column_preserves_the_complete_query
    (columnFits : Bool) (markers : List RawMarker) (summary : LayoutSummary)
    (accepted : layout columnFits markers = some summary) (noRollColumn : summary.rolls = false)
    (precedes : Bool) (before after : Nat) (parent : UInt16 → Option UInt16)
    (bounds : UInt16 → Option (Nat × Nat)) :
    hardEdge precedes markers before after (catalogue markers bounds) =
      indexedHardEdge precedes markers before after parent 0 none bounds := by
  cases columnFits with
  | false => simp [layout] at accepted
  | true =>
    have loop : layoutLoop ⟨0, false⟩ markers = some summary := by
      simpa only [layout, ↓reduceIte] using accepted
    have noRoll := absent_roll_column_excludes_every_selected_raw_roll
      markers ⟨0, false⟩ summary loop noRollColumn
    have empty := a_layout_without_a_roll_column_has_an_empty_roll_catalogue markers bounds noRoll
    cases precedes <;> simp only [empty, hardEdge, indexedHardEdge, follow,
      restoreRows, scan, Bool.false_eq_true, ↓reduceIte]

theorem layout_loop_extent_covers_every_assigned_slot
    (markers : List RawMarker) (initial result : LayoutSummary)
    (accepted : layoutLoop initial markers = some result) :
    ∀ marker ∈ markers, marker.rawScope.toNat ≠ absent →
      rollDecode marker.rawScope < result.extent := by
  induction markers generalizing initial with
  | nil => simp
  | cons head rest ih =>
    cases decoded : decodeScope head.rawScope with
    | none => simp [layoutLoop, decoded] at accepted
    | some scope =>
      have suffix : layoutLoop (advanceLayout initial scope) rest = some result := by
        simpa only [layoutLoop, decoded] using accepted
      intro marker member real
      rcases List.mem_cons.mp member with same | later
      · subst marker
        have raw := decoded_scope_keeps_full_raw head.rawScope scope decoded
        have step : (advanceLayout initial scope).extent =
            max initial.extent (rollDecode head.rawScope + 1) := by
          change head.rawScope.toNat ≠ 65535 at real
          simp only [advanceLayout, raw, real, ↓reduceIte,
            low_thirteen_bits_are_the_original_local_ordinal]
        have monotone := literal_layout_extent_never_decreases
          rest (advanceLayout initial scope) result suffix
        rw [step] at monotone
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_trans (Nat.le_max_right _ _) monotone)
      · exact ih (advanceLayout initial scope) suffix marker later real

/-- The pair of range fields observed by a Roll getter after its original
source_scope_bounds extent and stored-kind checks. The split field remains
unchanged in RangeState; neither hard-edge path consumes it. This function is
only compared on selected, decoded Roll scopes, so it introduces no behavior
for malformed or absent ScopeId callers. -/
def guardedRollBounds (extent : Nat) (storedKind : Nat → Nat)
    (ranges : Nat → RangeState) (raw : UInt16) : Option (Nat × Nat) :=
  if rollDecode raw < extent ∧ storedKind (rollDecode raw) = packedKind raw then
    some ((ranges (rollDecode raw)).first, (ranges (rollDecode raw)).stop)
  else none

theorem selected_roll_passes_the_original_extent_and_kind_rechecks
    (columnFits : Bool) (markers : List RawMarker) (summary : LayoutSummary)
    (storedKind : Nat → Nat) (ranges : Nat → RangeState)
    (accepted : layout columnFits markers = some summary)
    (sameStoredKind : ∀ marker ∈ markers, marker.rawScope.toNat ≠ absent →
      storedKind (rollDecode marker.rawScope) = packedKind marker.rawScope)
    (marker : RawMarker) (member : marker ∈ markers)
    (roll : rollGate ⟨marker.rawScope⟩ = .ok true) :
    guardedRollBounds summary.extent storedKind ranges marker.rawScope =
      tableBounds literalSlotOf ranges marker.rawScope := by
  have real := a_selected_roll_is_never_the_absent_scope marker.rawScope roll
  have kind := sameStoredKind marker member real
  have within : rollDecode marker.rawScope < summary.extent := by
    cases columnFits with
    | false => simp [layout] at accepted
    | true =>
      have loop : layoutLoop ⟨0, false⟩ markers = some summary := by
        simpa only [layout, ↓reduceIte] using accepted
      exact layout_loop_extent_covers_every_assigned_slot markers ⟨0, false⟩ summary loop marker member real
  rw [every_selected_roll_has_its_literal_final_bounds marker.rawScope ranges roll]
  simp only [guardedRollBounds, within, kind, and_self, ↓reduceIte]

theorem actual_guarded_bounds_agree_on_every_catalogue_row
    (columnFits : Bool) (markers : List RawMarker) (summary : LayoutSummary)
    (storedKind : Nat → Nat) (ranges : Nat → RangeState)
    (accepted : layout columnFits markers = some summary)
    (sameStoredKind : ∀ marker ∈ markers, marker.rawScope.toNat ≠ absent →
      storedKind (rollDecode marker.rawScope) = packedKind marker.rawScope)
    (row : Row) (member : row ∈ catalogue markers (tableBounds literalSlotOf ranges)) :
    guardedRollBounds summary.extent storedKind ranges row.rawScope =
      tableBounds literalSlotOf ranges row.rawScope := by
  obtain ⟨marker, present, slot, found, enter, roll, same⟩ :=
    original_catalogue_rows_come_from_the_same_final_bounds markers literalSlotOf ranges row member
  have rawSame : row.rawScope = marker.rawScope := by rw [← same]
  rw [rawSame]
  exact selected_roll_passes_the_original_extent_and_kind_rechecks
    columnFits markers summary storedKind ranges accepted sameStoredKind marker present roll

theorem guarded_bounds_restore_the_same_complete_catalogue_chain
    (columnFits : Bool) (markers : List RawMarker) (summary : LayoutSummary)
    (storedKind : Nat → Nat) (ranges : Nat → RangeState)
    (accepted : layout columnFits markers = some summary)
    (sameStoredKind : ∀ marker ∈ markers, marker.rawScope.toNat ≠ absent →
      storedKind (rollDecode marker.rawScope) = packedKind marker.rawScope)
    (chain : List Row)
    (member : ∀ row ∈ chain, row ∈ catalogue markers (tableBounds literalSlotOf ranges)) :
    restoreRows (guardedRollBounds summary.extent storedKind ranges) (chain.map Row.rawScope) = some chain := by
  apply restoring_the_same_indexed_bounds_recovers_every_chain_row
  intro row inside
  rw [actual_guarded_bounds_agree_on_every_catalogue_row
    columnFits markers summary storedKind ranges accepted sameStoredKind row (member row inside)]
  exact selected_catalogue_rows_keep_their_exact_bounds_lookup
    markers (tableBounds literalSlotOf ranges) row (member row inside)

end Hibana.NullableHardEdgeAncestors
