import Std

/-
  Pure query equivalence for the immutable binary source-order index.

  The full reference scans every binary source row in source order. The index
  traverses the complete ancestors of the earlier event, innermost first, and
  stops at the first common interval. Equality is DERIVED from structural
  containment, whole-arm nesting, and ancestor completeness, not assumed as a
  query-correctness premise. Row identity and route tag are preserved exactly.

  This is a finite model. Its structural premises must correspond to the
  validated Rust SourceOrderIndex; it does not prove arbitrary Rust bytes,
  marker decoding, sparse IDs, integer-width arithmetic, or pointer reads.
  All declarations use concrete Type, avoiding universe-polymorphic inventory
  names. No source semantics or admissible choreography is changed.
-/
namespace Hibana.PositiveEntryBinaryIndex

structure Row where
  id : Nat
  start : Nat
  split : Nat
  stop : Nat
  route : Bool
  deriving DecidableEq, Repr

def Contains (event : Nat) (row : Row) : Prop :=
  row.start ≤ event ∧ event < row.stop

def Cuts (before after : Nat) (row : Row) : Prop :=
  row.start ≤ before ∧ before < row.split ∧ row.split ≤ after ∧ after < row.stop

instance (event : Nat) (row : Row) : Decidable (Contains event row) :=
  inferInstanceAs (Decidable (row.start ≤ event ∧ event < row.stop))

instance (before after : Nat) (row : Row) : Decidable (Cuts before after row) :=
  inferInstanceAs (Decidable
    (row.start ≤ before ∧ before < row.split ∧ row.split ≤ after ∧ after < row.stop))

def Opposite (first second : Nat) (row : Row) : Prop :=
  Cuts first second row ∨ Cuts second first row

def FitsInArm (inner outer : Row) : Prop :=
  outer.start ≤ inner.start ∧ inner.stop ≤ outer.stop ∧
    (inner.stop ≤ outer.split ∨ outer.split ≤ inner.start)

def OuterChain (inner : Row) : List Row → Prop
  | [] => True
  | outer :: rest => FitsInArm inner outer ∧ OuterChain outer rest

def Nested : List Row → Prop
  | [] => True
  | inner :: rest => OuterChain inner rest

def CompleteAncestors (rows ancestors : List Row) (before : Nat) : Prop :=
  ∀ row, row ∈ ancestors ↔ row ∈ rows ∧ Contains before row

def scan (tag : Row → Bool) (before after : Nat) : List Row → Option Row
  | [] => none
  | row :: rest =>
      if tag row = true ∧ Cuts before after row then some row
      else scan tag before after rest

def firstCommon (tag : Row → Bool) (before after : Nat) : List Row → Option Row
  | [] => none
  | row :: rest =>
      if after < row.stop then
        if tag row = true ∧ Cuts before after row then some row else none
      else firstCommon tag before after rest

theorem cuts_contain_before (before after : Nat) (row : Row)
    (cut : Cuts before after row) : Contains before row := by
  rcases cut with ⟨start, left, right, stop⟩
  exact ⟨start, by omega⟩

theorem cuts_are_strictly_ordered (before after : Nat) (row : Row)
    (cut : Cuts before after row) : before < after := by
  rcases cut with ⟨_, left, right, _⟩
  omega

theorem opposite_is_ordered_cut (first second : Nat) (row : Row) :
    Opposite first second row ↔ Cuts (min first second) (max first second) row := by
  by_cases order : first ≤ second
  · have reverseImpossible : ¬ Cuts second first row := by
      intro reverse
      have := cuts_are_strictly_ordered second first row reverse
      omega
    simp [Opposite, Nat.min_eq_left order, Nat.max_eq_right order, reverseImpossible]
  · have order' : second ≤ first := by omega
    have forwardImpossible : ¬ Cuts first second row := by
      intro forward
      have := cuts_are_strictly_ordered first second row forward
      omega
    simp [Opposite, Nat.min_eq_right order', Nat.max_eq_left order', forwardImpossible]

theorem equal_events_never_cut (event : Nat) (row : Row) : ¬ Cuts event event row := by
  intro cut
  have := cuts_are_strictly_ordered event event row cut
  omega

theorem reversed_events_never_cut (before after : Nat) (row : Row)
    (invalid : after ≤ before) : ¬ Cuts before after row := by
  intro cut
  have := cuts_are_strictly_ordered before after row cut
  omega

theorem outside_events_never_cut (before after count : Nat) (row : Row)
    (bounded : row.stop ≤ count) (outside : count ≤ after) :
    ¬ Cuts before after row := by
  intro ⟨_, _, _, stopped⟩
  omega

theorem fits_transitive (inner middle outer : Row)
    (one : FitsInArm inner middle) (two : FitsInArm middle outer) :
    FitsInArm inner outer := by
  rcases one with ⟨a, b, _⟩
  rcases two with ⟨c, d, arm⟩
  refine ⟨by omega, by omega, ?_⟩
  rcases arm with left | right
  · left; omega
  · right; omega

theorem chain_fits_every_outer (inner : Row) (rest : List Row)
    (nested : OuterChain inner rest) (outer : Row) (member : outer ∈ rest) :
    FitsInArm inner outer := by
  induction rest generalizing inner with
  | nil => simp at member
  | cons next rest ih =>
      rcases List.mem_cons.mp member with same | later
      · subst outer
        exact nested.1
      · exact fits_transitive inner next outer nested.1 (ih next nested.2 later)

theorem parent_contains_without_cut (inner outer : Row) (before after : Nat)
    (fits : FitsInArm inner outer) (start : inner.start ≤ before)
    (stop : after < inner.stop) :
    outer.start ≤ before ∧ after < outer.stop ∧ ¬ Cuts before after outer := by
  rcases fits with ⟨lower, upper, arm⟩
  refine ⟨by omega, by omega, ?_⟩
  intro ⟨_, left, right, _⟩
  rcases arm with leftArm | rightArm <;> omega

theorem chain_excludes_outer_cuts (inner : Row) (rest : List Row)
    (nested : OuterChain inner rest) (before after : Nat)
    (start : inner.start ≤ before) (stop : after < inner.stop) :
    ∀ row ∈ rest, ¬ Cuts before after row := by
  intro row member
  exact (parent_contains_without_cut inner row before after
    (chain_fits_every_outer inner rest nested row member) start stop).2.2

theorem nested_cuts_are_unique (ancestors : List Row) (before after : Nat)
    (nested : Nested ancestors) (first second : Row)
    (one : first ∈ ancestors) (two : second ∈ ancestors)
    (cutOne : Cuts before after first) (cutTwo : Cuts before after second) : first = second := by
  induction ancestors generalizing first second with
  | nil => simp at one
  | cons inner rest ih =>
      rcases List.mem_cons.mp one with sameOne | laterOne
      · subst first
        rcases List.mem_cons.mp two with sameTwo | laterTwo
        · exact sameTwo.symm
        · exact False.elim (chain_excludes_outer_cuts inner rest nested before after
            cutOne.1 cutOne.2.2.2 second laterTwo cutTwo)
      · rcases List.mem_cons.mp two with sameTwo | laterTwo
        · subst second
          exact False.elim (chain_excludes_outer_cuts inner rest nested before after
            cutTwo.1 cutTwo.2.2.2 first laterOne cutOne)
        · have tailNested : Nested rest := by
            cases rest with
            | nil => trivial
            | cons outer tail => exact nested.2
          exact ih tailNested first second laterOne laterTwo cutOne cutTwo

theorem scan_some_is_matching_member (tag : Row → Bool) (before after : Nat)
    (rows : List Row) (row : Row) (found : scan tag before after rows = some row) :
    row ∈ rows ∧ tag row = true ∧ Cuts before after row := by
  induction rows with
  | nil => simp [scan] at found
  | cons head rest ih =>
      by_cases here : tag head = true ∧ Cuts before after head
      · simp only [scan, if_pos here, Option.some.injEq] at found
        subst row
        exact ⟨by simp, here⟩
      · have tailFound : scan tag before after rest = some row := by
          simpa only [scan, if_neg here] using found
        obtain ⟨member, selected⟩ := ih tailFound
        exact ⟨by simp [member], selected⟩

theorem scan_none_iff_no_match (tag : Row → Bool) (before after : Nat) (rows : List Row) :
    scan tag before after rows = none ↔
      ∀ row ∈ rows, ¬ (tag row = true ∧ Cuts before after row) := by
  induction rows with
  | nil => simp [scan]
  | cons head rest ih =>
      by_cases here : tag head = true ∧ Cuts before after head
      · simp [scan, here]
      · simp only [scan, if_neg here, ih, List.forall_mem_cons]
        exact ⟨fun tail => ⟨here, tail⟩, fun both => both.2⟩

theorem first_common_equals_ancestor_scan (tag : Row → Bool) (before after : Nat)
    (ancestors : List Row) (nested : Nested ancestors)
    (contains : ∀ row ∈ ancestors, Contains before row) :
    firstCommon tag before after ancestors = scan tag before after ancestors := by
  induction ancestors with
  | nil => rfl
  | cons inner rest ih =>
      by_cases covered : after < inner.stop
      · have noOuterCuts := chain_excludes_outer_cuts inner rest nested before after
          (contains inner (by simp)).1 covered
        have noOuter : scan tag before after rest = none :=
          (scan_none_iff_no_match tag before after rest).mpr
            (fun row member matchRow => noOuterCuts row member matchRow.2)
        simp [firstCommon, covered, scan, noOuter]
      · have noCut : ¬ Cuts before after inner := fun cut => covered cut.2.2.2
        have tailNested : Nested rest := by
          cases rest with
          | nil => trivial
          | cons outer tail => exact nested.2
        simp only [firstCommon, if_neg covered, scan,
          show ¬ (tag inner = true ∧ Cuts before after inner) from fun h => noCut h.2,
          if_false]
        exact ih tailNested (fun row member => contains row (by simp [member]))

/-- Source-order and ancestor-order first matches agree because the geometry
admits only one cut row. No ordering equality of the two lists is assumed. -/
theorem full_scan_equals_ancestor_scan (tag : Row → Bool) (before after : Nat)
    (rows ancestors : List Row) (complete : CompleteAncestors rows ancestors before)
    (nested : Nested ancestors) :
    scan tag before after rows = scan tag before after ancestors := by
  have sameAbsent : (scan tag before after rows = none) ↔
      (scan tag before after ancestors = none) := by
    rw [scan_none_iff_no_match, scan_none_iff_no_match]
    constructor
    · intro absent row member matchRow
      exact absent row ((complete row).mp member).1 matchRow
    · intro absent row member matchRow
      exact absent row ((complete row).mpr ⟨member,
        cuts_contain_before before after row matchRow.2⟩) matchRow
  cases first : scan tag before after rows with
  | none => exact ((sameAbsent.mp first).symm)
  | some one =>
      cases second : scan tag before after ancestors with
      | none => have := sameAbsent.mpr second; simp [first] at this
      | some two =>
          have hOne := scan_some_is_matching_member tag before after rows one first
          have hTwo := scan_some_is_matching_member tag before after ancestors two second
          have inAncestors := (complete one).mpr
            ⟨hOne.1, cuts_contain_before before after one hOne.2.2⟩
          have same := nested_cuts_are_unique ancestors before after nested one two
            inAncestors hTwo.1 hOne.2.2 hTwo.2.2
          exact congrArg some same

theorem first_common_equals_full_source_scan (tag : Row → Bool) (before after : Nat)
    (rows ancestors : List Row) (complete : CompleteAncestors rows ancestors before)
    (nested : Nested ancestors) :
    firstCommon tag before after ancestors = scan tag before after rows := by
  rw [first_common_equals_ancestor_scan tag before after ancestors nested
    (fun row member => ((complete row).mp member).2)]
  exact (full_scan_equals_ancestor_scan tag before after rows ancestors complete nested).symm

theorem route_index_equals_full_route_scan (before after : Nat)
    (rows ancestors : List Row) (complete : CompleteAncestors rows ancestors before)
    (nested : Nested ancestors) :
    firstCommon Row.route before after ancestors = scan Row.route before after rows :=
  first_common_equals_full_source_scan Row.route before after rows ancestors complete nested

theorem binary_index_equals_full_binary_scan (before after : Nat)
    (rows ancestors : List Row) (complete : CompleteAncestors rows ancestors before)
    (nested : Nested ancestors) :
    firstCommon (fun _ => true) before after ancestors =
      scan (fun _ => true) before after rows :=
  first_common_equals_full_source_scan (fun _ => true) before after rows ancestors complete nested

def Required (before after : Nat) (row : Row) : Prop :=
  row.start ≤ after ∧ after < row.stop ∧ (before < row.split ↔ after < row.split)

def ContextRequired (before after : Nat) (row : Row) : Prop :=
  (row.start ≤ after ∧ after + 1 ≤ row.split ∧ before < row.split) ∨
  (row.split ≤ after ∧ after + 1 ≤ row.stop ∧ row.split ≤ before)

instance (before after : Nat) (row : Row) : Decidable (Required before after row) :=
  inferInstanceAs (Decidable
    (row.start ≤ after ∧ after < row.stop ∧ (before < row.split ↔ after < row.split)))

instance (before after : Nat) (row : Row) : Decidable (ContextRequired before after row) :=
  inferInstanceAs (Decidable
    ((row.start ≤ after ∧ after + 1 ≤ row.split ∧ before < row.split) ∨
     (row.split ≤ after ∧ after + 1 ≤ row.stop ∧ row.split ≤ before)))

theorem required_equals_context_required (before after : Nat) (row : Row)
    (validSplit : row.start ≤ row.split ∧ row.split ≤ row.stop) :
    Required before after row ↔ ContextRequired before after row := by
  unfold Required ContextRequired at *
  constructor
  · rintro ⟨start, stop, sameArm⟩
    by_cases left : before < row.split
    · exact Or.inl ⟨start, Nat.succ_le_of_lt (sameArm.mp left), left⟩
    ·
      have other : ¬ after < row.split := fun h => left (sameArm.mpr h)
      exact Or.inr ⟨Nat.le_of_not_gt other, Nat.succ_le_of_lt stop, Nat.le_of_not_gt left⟩
  · rintro (left | right)
    · rcases left with ⟨start, bound, arm⟩
      have afterLeft : after < row.split := Nat.lt_of_succ_le bound
      exact ⟨start, Nat.lt_of_lt_of_le afterLeft validSplit.2,
        ⟨fun _ => afterLeft, fun _ => arm⟩⟩
    · rcases right with ⟨bound, stop, arm⟩
      exact ⟨Nat.le_trans validSplit.1 bound, Nat.lt_of_succ_le stop,
        ⟨fun h => False.elim ((Nat.not_lt_of_ge arm) h),
         fun h => False.elim ((Nat.not_lt_of_ge bound) h)⟩⟩

def fullMandatory (before after : Nat) (rows : List Row) : Bool :=
  rows.all fun row =>
    if row.route && decide (Contains before row) then decide (Required before after row)
    else true

def indexedMandatory (before after : Nat) (ancestors : List Row) : Bool :=
  ancestors.all fun row => if row.route then decide (ContextRequired before after row) else true

theorem mandatory_index_equals_full_scan (before after : Nat) (rows ancestors : List Row)
    (complete : CompleteAncestors rows ancestors before)
    (validSplits : ∀ row ∈ rows, row.start ≤ row.split ∧ row.split ≤ row.stop) :
    indexedMandatory before after ancestors = fullMandatory before after rows := by
  apply Bool.eq_iff_iff.mpr
  simp only [indexedMandatory, fullMandatory, List.all_eq_true]
  constructor
  · intro checked row member
    by_cases route : row.route = true
    · by_cases contains : Contains before row
      · have ancestor := (complete row).mpr ⟨member, contains⟩
        have contextDecision := checked row ancestor
        rw [route] at contextDecision
        have context : ContextRequired before after row := of_decide_eq_true contextDecision
        have required := (required_equals_context_required before after row
          (validSplits row member)).mpr context
        rw [route, decide_eq_true contains]
        exact decide_eq_true required
      · rw [route, decide_eq_false contains]
        rfl
    · have off : row.route = false := Bool.eq_false_iff.mpr route
      rw [off]
      rfl
  · intro checked row member
    obtain ⟨sourceMember, contains⟩ := (complete row).mp member
    by_cases route : row.route = true
    · have requiredDecision := checked row sourceMember
      rw [route, decide_eq_true contains] at requiredDecision
      have required : Required before after row := of_decide_eq_true requiredDecision
      have context := (required_equals_context_required before after row
        (validSplits row sourceMember)).mp required
      rw [route]
      exact decide_eq_true context
    · have off : row.route = false := Bool.eq_false_iff.mpr route
      rw [off]
      rfl

end Hibana.PositiveEntryBinaryIndex

namespace Hibana.PositiveEntryBinaryIndex

theorem scan_reversed_is_none (tag : Row → Bool) (before after : Nat)
    (rows : List Row) (invalid : after ≤ before) : scan tag before after rows = none :=
  (scan_none_iff_no_match tag before after rows).mpr
    (fun row _ matchRow => reversed_events_never_cut before after row invalid matchRow.2)

theorem scan_outside_is_none (tag : Row → Bool) (before after count : Nat)
    (rows : List Row) (bounded : ∀ row ∈ rows, row.stop ≤ count)
    (outside : count ≤ after) : scan tag before after rows = none :=
  (scan_none_iff_no_match tag before after rows).mpr
    (fun row member matchRow => outside_events_never_cut before after count row
      (bounded row member) outside matchRow.2)

def guardedFirstCommon (tag : Row → Bool) (count before after : Nat)
    (ancestors : List Row) : Option Row :=
  if before < after ∧ after < count then firstCommon tag before after ancestors else none

theorem guarded_index_equals_full_source_scan (tag : Row → Bool)
    (count before after : Nat) (rows ancestors : List Row)
    (complete : CompleteAncestors rows ancestors before) (nested : Nested ancestors)
    (bounded : ∀ row ∈ rows, row.stop ≤ count) :
    guardedFirstCommon tag count before after ancestors = scan tag before after rows := by
  by_cases ordered : before < after
  · by_cases inside : after < count
    · simpa [guardedFirstCommon, ordered, inside] using
        first_common_equals_full_source_scan tag before after rows ancestors complete nested
    · simp [guardedFirstCommon, inside,
        scan_outside_is_none tag before after count rows bounded (by omega)]
  · simp [guardedFirstCommon, ordered,
      scan_reversed_is_none tag before after rows (by omega)]

/- Independent grammar construction of a complete nested ancestor index.
   Sequential nodes have no binary row. Route/parallel nodes do, with their
   exact ID and route tag. Roll keeps the body geometry. This construction is
   mathematical, not an assertion about Rust marker decoding or its stack.
   An ancestor table may be built once by applying grammarAncestors at every
   event; the query theorem does not scan the grammar when using that table. -/
inductive Source where
  | atom
  | seq (left right : Source)
  | binary (id : Nat) (route : Bool) (left right : Source)
  | roll (body : Source)
  deriving Repr

def width : Source → Nat
  | .atom => 1
  | .seq left right | .binary _ _ left right => width left + width right
  | .roll body => width body

def branchRow (id : Nat) (route : Bool) (base left right : Nat) : Row :=
  ⟨id, base, base + left, base + left + right, route⟩

def grammarRows : Source → Nat → List Row
  | .atom, _ => []
  | .seq left right, base =>
      grammarRows left base ++ grammarRows right (base + width left)
  | .binary id route left right, base =>
      branchRow id route base (width left) (width right) ::
        (grammarRows left base ++ grammarRows right (base + width left))
  | .roll body, base => grammarRows body base

def grammarAncestors (source : Source) (base before : Nat) : List Row :=
  ((grammarRows source base).filter (fun row => decide (Contains before row))).reverse

theorem source_width_positive (source : Source) : 0 < width source := by
  induction source with
  | atom => decide
  | seq left right leftIH rightIH => simp only [width]; omega
  | binary id route left right leftIH rightIH => simp only [width]; omega
  | roll body ih => exact ih

theorem grammar_rows_have_valid_bounds (source : Source) (base : Nat)
    (row : Row) (member : row ∈ grammarRows source base) :
    base ≤ row.start ∧ row.stop ≤ base + width source ∧
    row.start < row.split ∧ row.split < row.stop := by
  induction source generalizing base with
  | atom => simp [grammarRows] at member
  | seq left right leftIH rightIH =>
      simp only [grammarRows, List.mem_append] at member
      rcases member with inLeft | inRight
      · obtain ⟨a, b, c, d⟩ := leftIH base inLeft
        simp only [width]
        exact ⟨a, by omega, c, d⟩
      · obtain ⟨a, b, c, d⟩ := rightIH (base + width left) inRight
        simp only [width]
        exact ⟨by omega, by omega, c, d⟩
  | binary id route left right leftIH rightIH =>
      simp only [grammarRows, List.mem_cons, List.mem_append] at member
      rcases member with atRoot | inLeft | inRight
      · subst row
        have leftPositive := source_width_positive left
        have rightPositive := source_width_positive right
        simp only [branchRow, width]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · obtain ⟨a, b, c, d⟩ := leftIH base inLeft
        simp only [width]
        exact ⟨a, by omega, c, d⟩
      · obtain ⟨a, b, c, d⟩ := rightIH (base + width left) inRight
        simp only [width]
        exact ⟨by omega, by omega, c, d⟩
  | roll body ih => exact ih base member

theorem grammar_ancestors_are_complete (source : Source) (base before : Nat) :
    CompleteAncestors (grammarRows source base) (grammarAncestors source base before) before := by
  intro row
  simp [grammarAncestors, List.mem_filter]

theorem empty_filter_when_no_containing_row (rows : List Row) (before : Nat)
    (outside : ∀ row ∈ rows, ¬ Contains before row) :
    rows.filter (fun row => decide (Contains before row)) = [] := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have notHere := outside row (by simp)
      have notRest := fun (other : Row) (member : other ∈ rest) => outside other (by simp [member])
      simp only [List.filter_cons, decide_eq_false notHere, Bool.false_eq_true,
        if_false, ih notRest]

theorem grammar_filter_is_empty_outside (source : Source) (base before : Nat)
    (outside : before < base ∨ base + width source ≤ before) :
    (grammarRows source base).filter (fun row => decide (Contains before row)) = [] := by
  apply empty_filter_when_no_containing_row
  intro row member contains
  have bounds := grammar_rows_have_valid_bounds source base row member
  unfold Contains at contains
  rcases outside with lower | upper <;> omega

theorem outer_chain_append (inner : Row) (rest : List Row) (outer : Row)
    (nested : OuterChain inner rest)
    (allFit : ∀ row ∈ inner :: rest, FitsInArm row outer) :
    OuterChain inner (rest ++ [outer]) := by
  induction rest generalizing inner with
  | nil => exact ⟨allFit inner (by simp), trivial⟩
  | cons next rest ih =>
      exact ⟨nested.1, ih next nested.2
        (fun row member => allFit row (by simp only [List.mem_cons] at member ⊢; exact Or.inr member))⟩

theorem nested_append_outer (ancestors : List Row) (outer : Row)
    (nested : Nested ancestors) (allFit : ∀ row ∈ ancestors, FitsInArm row outer) :
    Nested (ancestors ++ [outer]) := by
  cases ancestors with
  | nil => trivial
  | cons inner rest => exact outer_chain_append inner rest outer nested allFit

theorem grammar_left_rows_fit_outer (left right : Source) (base before id : Nat)
    (route : Bool) (row : Row) (member : row ∈ grammarAncestors left base before) :
    FitsInArm row (branchRow id route base (width left) (width right)) := by
  have sourceMember := ((grammar_ancestors_are_complete left base before) row).mp member
  have bounds := grammar_rows_have_valid_bounds left base row sourceMember.1
  change base ≤ row.start ∧ row.stop ≤ base + width left + width right ∧
    (row.stop ≤ base + width left ∨ base + width left ≤ row.start)
  exact ⟨bounds.1, by omega, Or.inl bounds.2.1⟩

theorem grammar_right_rows_fit_outer (left right : Source) (base before id : Nat)
    (route : Bool) (row : Row)
    (member : row ∈ grammarAncestors right (base + width left) before) :
    FitsInArm row (branchRow id route base (width left) (width right)) := by
  have sourceMember :=
    ((grammar_ancestors_are_complete right (base + width left) before) row).mp member
  have bounds := grammar_rows_have_valid_bounds right (base + width left) row sourceMember.1
  change base ≤ row.start ∧ row.stop ≤ base + width left + width right ∧
    (row.stop ≤ base + width left ∨ base + width left ≤ row.start)
  exact ⟨by omega, bounds.2.1, Or.inr bounds.1⟩

theorem grammar_ancestors_are_nested (source : Source) (base before : Nat) :
    Nested (grammarAncestors source base before) := by
  induction source generalizing base with
  | atom => trivial
  | roll body ih => exact ih base
  | seq left right leftIH rightIH =>
      by_cases beforeSplit : before < base + width left
      · have rightEmpty := grammar_filter_is_empty_outside right (base + width left) before
          (Or.inl beforeSplit)
        simpa only [grammarAncestors, grammarRows, List.filter_append, rightEmpty,
          List.append_nil] using leftIH base
      · have leftEmpty := grammar_filter_is_empty_outside left base before (Or.inr (by omega))
        simpa only [grammarAncestors, grammarRows, List.filter_append, leftEmpty,
          List.nil_append] using rightIH (base + width left)
  | binary id route left right leftIH rightIH =>
      let outer := branchRow id route base (width left) (width right)
      by_cases beforeSplit : before < base + width left
      · have rightEmpty := grammar_filter_is_empty_outside right (base + width left) before
          (Or.inl beforeSplit)
        by_cases rootContains : Contains before outer
        · have result := nested_append_outer (grammarAncestors left base before) outer
            (leftIH base) (grammar_left_rows_fit_outer left right base before id route)
          simpa only [grammarAncestors, grammarRows, List.filter_cons, List.filter_append,
            rightEmpty, List.append_nil, show decide (Contains before
              (branchRow id route base (width left) (width right))) = true from
                decide_eq_true rootContains, ↓reduceIte, List.reverse_cons, outer] using result
        · simpa only [grammarAncestors, grammarRows, List.filter_cons, List.filter_append,
            rightEmpty, List.append_nil, show decide (Contains before
              (branchRow id route base (width left) (width right))) = false from
                decide_eq_false rootContains, ↓reduceIte] using leftIH base
      · have leftEmpty := grammar_filter_is_empty_outside left base before (Or.inr (by omega))
        by_cases rootContains : Contains before outer
        · have result := nested_append_outer
            (grammarAncestors right (base + width left) before) outer
            (rightIH (base + width left)) (grammar_right_rows_fit_outer left right base before id route)
          simpa only [grammarAncestors, grammarRows, List.filter_cons, List.filter_append,
            leftEmpty, List.nil_append, show decide (Contains before
              (branchRow id route base (width left) (width right))) = true from
                decide_eq_true rootContains, ↓reduceIte, List.reverse_cons, outer] using result
        · simpa only [grammarAncestors, grammarRows, List.filter_cons, List.filter_append,
            leftEmpty, List.nil_append, show decide (Contains before
              (branchRow id route base (width left) (width right))) = false from
                decide_eq_false rootContains, ↓reduceIte] using rightIH (base + width left)

/-- Both structural premises are constructed from a source grammar here;
neither ancestor completeness nor query equivalence is assumed. -/
theorem grammar_constructed_binary_query_equals_source_scan (source : Source)
    (base before after : Nat) (tag : Row → Bool) :
    firstCommon tag before after (grammarAncestors source base before) =
      scan tag before after (grammarRows source base) :=
  first_common_equals_full_source_scan tag before after (grammarRows source base)
    (grammarAncestors source base before) (grammar_ancestors_are_complete source base before)
    (grammar_ancestors_are_nested source base before)

theorem grammar_constructed_mandatory_query_equals_source_scan (source : Source)
    (base before after : Nat) :
    indexedMandatory before after (grammarAncestors source base before) =
      fullMandatory before after (grammarRows source base) := by
  apply mandatory_index_equals_full_scan before after (grammarRows source base)
    (grammarAncestors source base before) (grammar_ancestors_are_complete source base before)
  intro row member
  have bounds := grammar_rows_have_valid_bounds source base row member
  exact ⟨Nat.le_of_lt bounds.2.2.1, Nat.le_of_lt bounds.2.2.2⟩

end Hibana.PositiveEntryBinaryIndex

#print axioms Hibana.PositiveEntryBinaryIndex.first_common_equals_full_source_scan
#print axioms Hibana.PositiveEntryBinaryIndex.mandatory_index_equals_full_scan
#print axioms Hibana.PositiveEntryBinaryIndex.grammar_constructed_binary_query_equals_source_scan
#print axioms Hibana.PositiveEntryBinaryIndex.grammar_constructed_mandatory_query_equals_source_scan
