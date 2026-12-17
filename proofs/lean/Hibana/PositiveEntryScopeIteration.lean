import Std

/-
  Pure-query equivalence for PositiveEntrySource.linear_roll_at.

  A Scope carries the complete immutable row. Its id is the source-local
  ordinal; (id, kind) is the exact logical ScopeId. In particular split is
  preserved even for a Roll, where a packed descriptor may use a sentinel.

  Part 1 derives order independence, including duplicate rejection, from a
  commuting selection transition and an order-independent child predicate.
  Part 2 derives the constant-time head/parent selection from a complete,
  duplicate-free Roll ancestor chain. Part 3 proves that a contained nonempty
  primary scope must start in the selected Roll's half-open event interval.
  Thus the second scan may use precisely that marker-event window.
  Part 4 constructs full rows, all Roll ancestors, and parent links from an
  independently accepted grammar, then discharges the earlier structural
  premises. Equal intervals with distinct IDs retain their full multiplicity.

  This is a finite, concrete-Type model of already validated rows. The Rust
  decoder, packed-byte reconstruction/comparison, scope-kind decoding, ordered
  marker-range lookup, and machine-width arithmetic are separate boundaries.
  The source's operational semantics, public permissions, and runtime state
  are not changed or modeled as an additional authorization mechanism.
-/
namespace Hibana.PositiveEntryScopeIteration

inductive Kind where
  | roll | parallel | route
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

structure Scope where
  id : Nat
  kind : Kind
  start : Nat
  split : Nat
  stop : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def SameId (one two : Scope) : Prop := one.id = two.id ∧ one.kind = two.kind

instance (one two : Scope) : Decidable (SameId one two) :=
  inferInstanceAs (Decidable (one.id = two.id ∧ one.kind = two.kind))

def ContainingRoll (head : Nat) (row : Scope) : Prop :=
  row.kind = .roll ∧ row.start ≤ head ∧ head < row.stop

instance (head : Nat) (row : Scope) : Decidable (ContainingRoll head row) :=
  inferInstanceAs (Decidable (row.kind = .roll ∧ row.start ≤ head ∧ head < row.stop))

def ContainedOther (roll row : Scope) : Prop :=
  ¬ SameId row roll ∧ roll.start ≤ row.start ∧ row.stop ≤ roll.stop

instance (roll row : Scope) : Decidable (ContainedOther roll row) :=
  inferInstanceAs (Decidable
    (¬ SameId row roll ∧ roll.start ≤ row.start ∧ row.stop ≤ roll.stop))

inductive SelectState where
  | missing | one (row : Scope) | invalid
  deriving DecidableEq, Repr

def step (head : Nat) (state : SelectState) (row : Scope) : SelectState :=
  if ContainingRoll head row then
    if row.start = head then
      match state with
      | .missing => .one row
      | .one _ | .invalid => .invalid
    else .invalid
  else state

def selectedValue : SelectState → Option Scope
  | .one row => some row
  | .missing | .invalid => none

def initialState : Option Scope → SelectState
  | none => .missing
  | some row => .one row

def select (head : Nat) (rows : List Scope) : Option Scope :=
  selectedValue (rows.foldl (step head) .missing)

def referenceSelect (head : Nat) (seen : Option Scope) : List Scope → Option Scope
  | [] => seen
  | row :: rest =>
      if ContainingRoll head row then
        if seen.isSome then none
        else if row.start = head then referenceSelect head (some row) rest else none
      else referenceSelect head seen rest

def finish (rows : List Scope) : Option Scope → Option Scope
  | none => none
  | some roll =>
      if rows.any (fun row => decide (ContainedOther roll row)) then none else some roll

def query (head : Nat) (rows : List Scope) : Option Scope := finish rows (select head rows)

def referenceQuery (head : Nat) (rows : List Scope) : Option Scope :=
  finish rows (referenceSelect head none rows)

theorem invalid_is_absorbing (head : Nat) (row : Scope) :
    step head .invalid row = .invalid := by
  by_cases contains : ContainingRoll head row <;>
    by_cases starts : row.start = head <;> simp_all [step]

theorem invalid_fold_is_absorbing (head : Nat) (rows : List Scope) :
    rows.foldl (step head) .invalid = .invalid := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simpa [List.foldl_cons, invalid_is_absorbing] using ih

theorem reference_select_equals_fold (head : Nat) (rows : List Scope)
    (seen : Option Scope) :
    referenceSelect head seen rows =
      selectedValue (rows.foldl (step head) (initialState seen)) := by
  induction rows generalizing seen with
  | nil => cases seen <;> rfl
  | cons row rest ih =>
      by_cases contains : ContainingRoll head row
      · cases seen with
        | none =>
            by_cases starts : row.start = head
            · simpa [referenceSelect, contains, starts, initialState, step,
                List.foldl_cons] using ih (some row)
            · simp [referenceSelect, contains, starts, initialState, step,
                List.foldl_cons, invalid_fold_is_absorbing, selectedValue]
        | some prior =>
            by_cases starts : row.start = head <;>
              simp [referenceSelect, contains, starts, initialState, step,
                List.foldl_cons, invalid_fold_is_absorbing, selectedValue]
      · simpa [referenceSelect, contains, step, List.foldl_cons] using ih seen

theorem reference_query_equals_fold_query (head : Nat) (rows : List Scope) :
    referenceQuery head rows = query head rows := by
  simp only [referenceQuery, query, select,
    reference_select_equals_fold, initialState]

/-- Swapping any two rows preserves every state, not only successful states. -/
theorem selection_steps_commute (head : Nat) (state : SelectState) (one two : Scope) :
    step head (step head state one) two = step head (step head state two) one := by
  cases state <;>
    by_cases first : ContainingRoll head one <;>
    by_cases second : ContainingRoll head two <;>
    by_cases firstStart : one.start = head <;>
    by_cases secondStart : two.start = head <;>
    simp_all [step]

theorem selection_fold_permutation (head : Nat) (one two : List Scope)
    (permutation : one.Perm two) (state : SelectState) :
    one.foldl (step head) state = two.foldl (step head) state := by
  exact permutation.foldl_eq'
    (fun first _ second _ initial => selection_steps_commute head initial first second) state

theorem selection_permutation (head : Nat) (one two : List Scope)
    (permutation : one.Perm two) : select head one = select head two := by
  unfold select
  rw [selection_fold_permutation head one two permutation]

theorem child_scan_permutation (roll : Scope) (one two : List Scope)
    (permutation : one.Perm two) :
    one.any (fun row => decide (ContainedOther roll row)) =
      two.any (fun row => decide (ContainedOther roll row)) :=
  List.Perm.any_eq permutation

theorem finish_permutation (one two : List Scope) (permutation : one.Perm two)
    (selected : Option Scope) : finish one selected = finish two selected := by
  cases selected with
  | none => rfl
  | some roll => simp only [finish, child_scan_permutation roll one two permutation]

/-- Complete query equality preserves the entire selected Scope, not a Bool. -/
theorem full_query_permutation (head : Nat) (one two : List Scope)
    (permutation : one.Perm two) : referenceQuery head one = referenceQuery head two := by
  rw [reference_query_equals_fold_query, reference_query_equals_fold_query]
  unfold query
  rw [selection_permutation head one two permutation]
  exact finish_permutation one two permutation (select head two)

theorem complete_nodup_sets_are_permutations (one two : List Scope)
    (oneNodup : one.Nodup) (twoNodup : two.Nodup)
    (sameMembers : ∀ row, row ∈ one ↔ row ∈ two) : one.Perm two := by
  induction one generalizing two with
  | nil =>
      cases two with
      | nil => exact List.Perm.nil
      | cons row rest =>
          have impossible : row ∈ ([] : List Scope) := (sameMembers row).mpr (by simp)
          exact False.elim (List.not_mem_nil impossible)
  | cons row rest ih =>
      have rowMember : row ∈ two := (sameMembers row).mp (by simp)
      obtain ⟨left, right, shape⟩ := List.append_of_mem rowMember
      subst two
      have moved : (left ++ row :: right).Perm (row :: (left ++ right)) := List.perm_middle
      have firstParts := List.nodup_cons.mp oneNodup
      have secondParts := List.nodup_cons.mp (moved.nodup twoNodup)
      have sameTail : ∀ other, other ∈ rest ↔ other ∈ left ++ right := by
        intro other
        constructor
        · intro member
          have inTwo := (sameMembers other).mp (List.Mem.tail row member)
          rcases List.mem_cons.mp (moved.mem_iff.mp inTwo) with same | later
          · subst other
            exact False.elim (firstParts.1 member)
          · exact later
        · intro member
          have inTwo := moved.mem_iff.mpr (List.Mem.tail row member)
          rcases List.mem_cons.mp ((sameMembers other).mpr inTwo) with same | later
          · subst other
            exact False.elim (secondParts.1 member)
          · exact later
      exact (List.Perm.cons row
        (ih (left ++ right) firstParts.2 secondParts.2 sameTail)).trans moved.symm

theorem complete_nodup_rows_preserve_query (head : Nat) (one two : List Scope)
    (oneNodup : one.Nodup) (twoNodup : two.Nodup)
    (sameMembers : ∀ row, row ∈ one ↔ row ∈ two) :
    referenceQuery head one = referenceQuery head two :=
  full_query_permutation head one two
    (complete_nodup_sets_are_permutations one two oneNodup twoNodup sameMembers)

def optionalStep (head : Nat) (state : SelectState) : Option Scope → SelectState
  | none => state
  | some row => step head state row

def optionalChild (roll : Scope) : Option Scope → Bool
  | none => false
  | some row => decide (ContainedOther roll row)

def optionalQuery (head : Nat) (rows : List (Option Scope)) : Option Scope :=
  match selectedValue (rows.foldl (optionalStep head) .missing) with
  | none => none
  | some roll => if rows.any (optionalChild roll) then none else some roll

theorem optional_fold_skips_holes (head : Nat) (rows : List (Option Scope))
    (state : SelectState) :
    rows.foldl (optionalStep head) state =
      (rows.filterMap id).foldl (step head) state := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rest ih => cases row <;> simp [optionalStep, ih]

theorem optional_child_scan_skips_holes (roll : Scope) (rows : List (Option Scope)) :
    rows.any (optionalChild roll) =
      (rows.filterMap id).any (fun row => decide (ContainedOther roll row)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih => cases row <;> simp [optionalChild, ih]

theorem optional_query_equals_full_rows (head : Nat) (rows : List (Option Scope)) :
    optionalQuery head rows = referenceQuery head (rows.filterMap id) := by
  rw [reference_query_equals_fold_query]
  simp only [optionalQuery, query, select, optional_fold_skips_holes]
  cases selectedValue ((rows.filterMap id).foldl (step head) .missing) with
  | none => rfl
  | some roll => simp only [finish, optional_child_scan_skips_holes]

theorem hole_at_any_position_is_ignored (head : Nat)
    (before after : List (Option Scope)) :
    optionalQuery head (before ++ none :: after) = optionalQuery head (before ++ after) := by
  simp only [optional_query_equals_full_rows, List.filterMap_append,
    List.filterMap_cons, id_eq]

def containingRows (head : Nat) (rows : List Scope) : List Scope :=
  rows.filter (fun row => decide (ContainingRoll head row))

theorem fold_only_containing_rows (head : Nat) (rows : List Scope)
    (state : SelectState) :
    rows.foldl (step head) state = (containingRows head rows).foldl (step head) state := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rest ih =>
      by_cases contains : ContainingRoll head row
      · simpa [containingRows, contains] using ih (step head state row)
      · simpa [containingRows, contains, step] using ih state

def singleFromChain : List Scope → Option Scope
  | [row] => some row
  | _ => none

def chainHeadParent : List Scope → Option (Scope × Option Scope)
  | [] => none
  | row :: rest => some (row, rest.head?)

def headParentProbe (chain : List Scope) : Option Scope :=
  match chainHeadParent chain with
  | some (row, none) => some row
  | _ => none

def chainSelection (head : Nat) (chain : List Scope) : Option Scope :=
  match headParentProbe chain with
  | none => none
  | some row => if row.start = head then some row else none

theorem head_parent_probe_equals_singleton (chain : List Scope) :
    headParentProbe chain = singleFromChain chain := by
  cases chain with
  | nil => rfl
  | cons row rest => cases rest <;> rfl

theorem two_containing_rows_invalidate (head : Nat) (one two : Scope)
    (oneContains : ContainingRoll head one) (twoContains : ContainingRoll head two) :
    step head (step head .missing one) two = .invalid := by
  by_cases first : one.start = head <;> by_cases second : two.start = head <;>
    simp_all [step]

theorem chain_selection_equals_containing_fold (head : Nat) (chain : List Scope)
    (allContain : ∀ row ∈ chain, ContainingRoll head row) :
    chainSelection head chain = select head chain := by
  cases chain with
  | nil => rfl
  | cons one rest =>
      have first := allContain one (by simp)
      cases rest with
      | nil =>
          by_cases starts : one.start = head <;>
            simp [chainSelection, headParentProbe, chainHeadParent, select,
              step, first, starts, selectedValue]
      | cons two rest =>
          have second := allContain two (by simp)
          simp only [chainSelection, headParentProbe, chainHeadParent, List.head?_cons,
            select, List.foldl_cons,
            two_containing_rows_invalidate head one two first second,
            invalid_fold_is_absorbing, selectedValue]

def CompleteAncestors (head : Nat) (rows chain : List Scope) : Prop :=
  ∀ row, row ∈ chain ↔ row ∈ rows ∧ ContainingRoll head row

theorem complete_chain_is_containing_row_permutation (head : Nat)
    (rows chain : List Scope) (rowsNodup : rows.Nodup) (chainNodup : chain.Nodup)
    (complete : CompleteAncestors head rows chain) :
    chain.Perm (containingRows head rows) := by
  apply complete_nodup_sets_are_permutations chain (containingRows head rows)
    chainNodup
  · exact List.Nodup.sublist List.filter_sublist rowsNodup
  · intro row
    simpa [containingRows] using complete row

/-- Complete ancestor membership and Nodup suffice; query equivalence is derived. -/
theorem head_parent_selection_equals_full_scan (head : Nat) (rows chain : List Scope)
    (rowsNodup : rows.Nodup) (chainNodup : chain.Nodup)
    (complete : CompleteAncestors head rows chain) :
    chainSelection head chain = referenceSelect head none rows := by
  have allContain : ∀ row ∈ chain, ContainingRoll head row :=
    fun row member => ((complete row).mp member).2
  rw [chain_selection_equals_containing_fold head chain allContain]
  rw [selection_permutation head chain (containingRows head rows)
    (complete_chain_is_containing_row_permutation head rows chain rowsNodup chainNodup complete)]
  rw [reference_select_equals_fold]
  unfold select
  rw [fold_only_containing_rows head rows]
  rfl

def InWindow (roll : Scope) (event : Nat) : Prop :=
  roll.start ≤ event ∧ event < roll.stop

instance (roll : Scope) (event : Nat) : Decidable (InWindow roll event) :=
  inferInstanceAs (Decidable (roll.start ≤ event ∧ event < roll.stop))

def NonemptyScopes (rows : List Scope) : Prop :=
  ∀ row ∈ rows, row.start < row.stop

def windowRows (roll : Scope) (rows : List Scope) : List Scope :=
  rows.filter (fun row => decide (InWindow roll row.start))

theorem contained_nonempty_scope_starts_in_window (roll row : Scope)
    (nonempty : row.start < row.stop) (contained : ContainedOther roll row) :
    InWindow roll row.start := by
  obtain ⟨_, lower, upper⟩ := contained
  exact ⟨lower, by omega⟩

theorem restricted_child_scan_equals_full_scan (roll : Scope) (rows : List Scope)
    (nonempty : NonemptyScopes rows) :
    (windowRows roll rows).any (fun row => decide (ContainedOther roll row)) =
      rows.any (fun row => decide (ContainedOther roll row)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have positive := nonempty row (by simp)
      have tailPositive : NonemptyScopes rest :=
        fun other member => nonempty other (by simp [member])
      by_cases inside : InWindow roll row.start
      · simpa [windowRows, inside] using
          congrArg (fun value => decide (ContainedOther roll row) || value) (ih tailPositive)
      · have notContained : ¬ ContainedOther roll row :=
          fun contained => inside (contained_nonempty_scope_starts_in_window
            roll row positive contained)
        simpa [windowRows, inside, notContained] using ih tailPositive

def indexedQuery (head : Nat) (rows chain : List Scope) : Option Scope :=
  match chainSelection head chain with
  | none => none
  | some roll =>
      if (windowRows roll rows).any (fun row => decide (ContainedOther roll row)) then
        none
      else some roll

theorem indexed_query_equals_original_query (head : Nat) (rows chain : List Scope)
    (rowsNodup : rows.Nodup) (chainNodup : chain.Nodup)
    (complete : CompleteAncestors head rows chain) (nonempty : NonemptyScopes rows) :
    indexedQuery head rows chain = referenceQuery head rows := by
  unfold indexedQuery referenceQuery
  rw [head_parent_selection_equals_full_scan head rows chain rowsNodup chainNodup complete]
  cases referenceSelect head none rows with
  | none => rfl
  | some roll => simp only [finish, restricted_child_scan_equals_full_scan roll rows nonempty]

/-- The last event is end-1, not end, and the chosen Roll is nonempty. -/
theorem half_open_window_equals_inclusive_last_event (roll : Scope) (event : Nat)
    (nonempty : roll.start < roll.stop) :
    InWindow roll event ↔ roll.start ≤ event ∧ event ≤ roll.stop - 1 := by
  unfold InWindow
  constructor
  · intro ⟨lower, upper⟩
    exact ⟨lower, by omega⟩
  · intro ⟨lower, upper⟩
    exact ⟨lower, by omega⟩

structure Marker where
  event : Nat
  primary : Option Scope
  deriving DecidableEq, Repr

def primaryRows (markers : List Marker) : List Scope := markers.filterMap (·.primary)

def PrimaryAtStart (markers : List Marker) : Prop :=
  ∀ marker ∈ markers, ∀ row, marker.primary = some row → marker.event = row.start

def markerWindow (roll : Scope) (markers : List Marker) : List Marker :=
  markers.filter (fun marker => decide (InWindow roll marker.event))

theorem primary_rows_of_marker_window (roll : Scope) (markers : List Marker)
    (atStart : PrimaryAtStart markers) :
    primaryRows (markerWindow roll markers) = windowRows roll (primaryRows markers) := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      have tailStart : PrimaryAtStart rest :=
        fun other member row primary => atStart other (by simp [member]) row primary
      cases decoded : marker.primary with
      | none =>
          by_cases inside : InWindow roll marker.event <;>
            simpa [primaryRows, markerWindow, windowRows, decoded, inside] using ih tailStart
      | some row =>
          have sameEvent := atStart marker (by simp) row decoded
          by_cases inside : InWindow roll row.start <;>
            simpa [primaryRows, markerWindow, windowRows, decoded, sameEvent, inside]
              using ih tailStart

def markerIndexedQuery (head : Nat) (markers : List Marker) (chain : List Scope) :
    Option Scope :=
  match chainSelection head chain with
  | none => none
  | some roll =>
      if (primaryRows (markerWindow roll markers)).any
          (fun row => decide (ContainedOther roll row)) then none else some roll

theorem marker_window_query_equals_original_query (head : Nat) (markers : List Marker)
    (chain : List Scope) (rowsNodup : (primaryRows markers).Nodup)
    (chainNodup : chain.Nodup) (complete : CompleteAncestors head (primaryRows markers) chain)
    (nonempty : NonemptyScopes (primaryRows markers)) (atStart : PrimaryAtStart markers) :
    markerIndexedQuery head markers chain = referenceQuery head (primaryRows markers) := by
  have equality : markerIndexedQuery head markers chain =
      indexedQuery head (primaryRows markers) chain := by
    unfold markerIndexedQuery indexedQuery
    cases chainSelection head chain with
    | none => rfl
    | some roll => simp only [primary_rows_of_marker_window roll markers atStart]
  rw [equality]
  exact indexed_query_equals_original_query head (primaryRows markers) chain
    rowsNodup chainNodup complete nonempty

theorem leaf_or_auxiliary_marker_is_ignored (head event : Nat) (before after : List Marker) :
    referenceQuery head (primaryRows (before ++ ⟨event, none⟩ :: after)) =
      referenceQuery head (primaryRows (before ++ after)) := by
  simp [primaryRows, List.filterMap_append]

theorem empty_scope_rows_return_none (head : Nat) : referenceQuery head [] = none := rfl

theorem no_containing_roll_means_missing (head : Nat) (rows : List Scope)
    (absent : ∀ row ∈ rows, ¬ ContainingRoll head row) :
    rows.foldl (step head) .missing = .missing := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have here := absent row (by simp)
      have tailAbsent : ∀ other ∈ rest, ¬ ContainingRoll head other :=
        fun other member => absent other (by simp [member])
      simpa [List.foldl_cons, step, here] using ih tailAbsent

theorem out_of_range_head_returns_none (head count : Nat) (rows : List Scope)
    (bounded : ∀ row ∈ rows, row.stop ≤ count) (outside : count ≤ head) :
    referenceQuery head rows = none := by
  have absent : ∀ row ∈ rows, ¬ ContainingRoll head row := by
    intro row member contains
    have upper := bounded row member
    have below := contains.2.2
    omega
  rw [reference_query_equals_fold_query]
  simp only [query, select, no_containing_roll_means_missing head rows absent,
    selectedValue, finish]

theorem singleton_preserves_every_field (head : Nat) (row : Scope)
    (contains : ContainingRoll head row) (starts : row.start = head) :
    referenceQuery head [row] = some row := by
  simp [referenceQuery, referenceSelect, contains, starts, finish, ContainedOther, SameId]

theorem duplicate_containing_row_is_rejected (head : Nat) (row : Scope)
    (contains : ContainingRoll head row) : referenceQuery head [row, row] = none := by
  rw [reference_query_equals_fold_query]
  simp only [query, select, List.foldl_cons,
    two_containing_rows_invalidate head row row contains contains,
    List.foldl_nil, selectedValue, finish]

theorem containing_roll_with_wrong_start_is_rejected (head : Nat) (row : Scope)
    (contains : ContainingRoll head row) (wrongStart : row.start ≠ head) :
    referenceQuery head [row] = none := by
  simp [referenceQuery, referenceSelect, contains, wrongStart, finish]

theorem empty_scope_validation_is_necessary :
    let outer : Scope := ⟨3, .roll, 2, 65535, 4⟩
    let malformed : Scope := ⟨8, .parallel, 4, 4, 4⟩
    let rows := [outer, malformed]
    referenceQuery 2 rows = none ∧ indexedQuery 2 rows [outer] = some outer := by
  decide

theorem duplicate_validation_is_necessary_for_singleton_chain :
    let row : Scope := ⟨9, .roll, 2, 65535, 4⟩
    referenceQuery 2 [row, row] = none ∧ indexedQuery 2 [row, row] [row] = some row := by
  decide

/- The concrete candidate reads only the Roll head and that head's parent
   sentinel. These premises describe table links, not the query's result. -/
def ParentLinks (parent : Nat → Option Nat) : List Scope → Prop
  | [] => True
  | [row] => parent row.id = none
  | row :: next :: rest =>
      parent row.id = some next.id ∧ ParentLinks parent (next :: rest)

def pointerProbe (headRow : Option Scope) (parent : Nat → Option Nat) : Option Scope :=
  match headRow with
  | none => none
  | some row => if (parent row.id).isNone then some row else none

def pointerSelection (head : Nat) (headRow : Option Scope) (parent : Nat → Option Nat) :
    Option Scope :=
  match pointerProbe headRow parent with
  | none => none
  | some row => if row.start = head then some row else none

theorem pointer_probe_agrees_with_chain_probe (headRow : Option Scope)
    (parent : Nat → Option Nat) (chain : List Scope)
    (headMatches : headRow = chain.head?) (links : ParentLinks parent chain) :
    pointerProbe headRow parent = headParentProbe chain := by
  subst headRow
  cases chain with
  | nil => rfl
  | cons row rest =>
      cases rest with
      | nil =>
          have parentAbsent : parent row.id = none := links
          simp [pointerProbe, headParentProbe, chainHeadParent, parentAbsent]
      | cons next tail =>
          have parentPresent : parent row.id = some next.id := links.1
          simp [pointerProbe, headParentProbe, chainHeadParent, parentPresent]

theorem pointer_selection_agrees_with_chain_selection (head : Nat)
    (headRow : Option Scope) (parent : Nat → Option Nat) (chain : List Scope)
    (headMatches : headRow = chain.head?) (links : ParentLinks parent chain) :
    pointerSelection head headRow parent = chainSelection head chain := by
  unfold pointerSelection chainSelection
  rw [pointer_probe_agrees_with_chain_probe headRow parent chain headMatches links]

def pointerMarkerQuery (head : Nat) (headRow : Option Scope)
    (parent : Nat → Option Nat) (markers : List Marker) : Option Scope :=
  match pointerSelection head headRow parent with
  | none => none
  | some roll =>
      if (primaryRows (markerWindow roll markers)).any
          (fun row => decide (ContainedOther roll row)) then none else some roll

/-- Head+parent loads followed by the marker window preserve exact row output. -/
theorem pointer_marker_query_equals_original_query (head : Nat)
    (headRow : Option Scope) (parent : Nat → Option Nat)
    (markers : List Marker) (chain : List Scope)
    (headMatches : headRow = chain.head?) (links : ParentLinks parent chain)
    (rowsNodup : (primaryRows markers).Nodup) (chainNodup : chain.Nodup)
    (complete : CompleteAncestors head (primaryRows markers) chain)
    (nonempty : NonemptyScopes (primaryRows markers)) (atStart : PrimaryAtStart markers) :
    pointerMarkerQuery head headRow parent markers =
      referenceQuery head (primaryRows markers) := by
  have sameSelection := pointer_selection_agrees_with_chain_selection
    head headRow parent chain headMatches links
  unfold pointerMarkerQuery
  rw [sameSelection]
  exact marker_window_query_equals_original_query head markers chain
    rowsNodup chainNodup complete nonempty atStart

/- Independent accepted source grammar. Neither ancestor completeness nor
   correct parent lookup is assumed in the final construction theorem. -/
inductive Source where
  | atom
  | seq (left right : Source)
  | roll (id : Nat) (body : Source)
  | binary (id : Nat) (route : Bool) (left right : Source)
  deriving DecidableEq, Repr

def grammarWidth : Source → Nat
  | .atom => 1
  | .seq left right | .binary _ _ left right => grammarWidth left + grammarWidth right
  | .roll _ body => grammarWidth body

def grammarRoll (id base width : Nat) : Scope := ⟨id, .roll, base, 65535, base + width⟩

def grammarBinary (id : Nat) (route : Bool) (base left right : Nat) : Scope :=
  ⟨id, if route then .route else .parallel, base, base + left, base + left + right⟩

def grammarRows : Source → Nat → List Scope
  | .atom, _ => []
  | .seq left right, base =>
      grammarRows left base ++ grammarRows right (base + grammarWidth left)
  | .roll id body, base =>
      grammarRoll id base (grammarWidth body) :: grammarRows body base
  | .binary id route left right, base =>
      grammarBinary id route base (grammarWidth left) (grammarWidth right) ::
        (grammarRows left base ++ grammarRows right (base + grammarWidth left))

/-- A structural descent, not a filter of the complete row list. -/
def grammarChain : Source → Nat → Nat → List Scope
  | .atom, _, _ => []
  | .seq left right, base, event | .binary _ _ left right, base, event =>
      if event < base + grammarWidth left then grammarChain left base event
      else grammarChain right (base + grammarWidth left) event
  | .roll id body, base, event =>
      grammarChain body base event ++ [grammarRoll id base (grammarWidth body)]

theorem grammar_width_positive (source : Source) : 0 < grammarWidth source := by
  induction source with
  | atom => decide
  | seq left right leftIH rightIH => simp only [grammarWidth]; omega
  | roll id body ih => exact ih
  | binary id route left right leftIH rightIH => simp only [grammarWidth]; omega

theorem grammar_row_bounds (source : Source) (base : Nat) (row : Scope)
    (member : row ∈ grammarRows source base) :
    base ≤ row.start ∧ row.stop ≤ base + grammarWidth source ∧ row.start < row.stop := by
  induction source generalizing base with
  | atom => simp [grammarRows] at member
  | seq left right leftIH rightIH =>
      rcases List.mem_append.mp member with inLeft | inRight
      · obtain ⟨lower, upper, positive⟩ := leftIH base inLeft
        exact ⟨lower, by simp only [grammarWidth]; omega, positive⟩
      · obtain ⟨lower, upper, positive⟩ := rightIH (base + grammarWidth left) inRight
        exact ⟨by omega, by simp only [grammarWidth]; omega, positive⟩
  | roll id body ih =>
      rcases List.mem_cons.mp member with atRoot | inBody
      · subst row
        have positive := grammar_width_positive body
        simp only [grammarRoll, grammarWidth]
        exact ⟨by omega, by omega, by omega⟩
      · exact ih base inBody
  | binary id route left right leftIH rightIH =>
      rcases List.mem_cons.mp member with atRoot | inChildren
      · subst row
        have leftPositive := grammar_width_positive left
        have rightPositive := grammar_width_positive right
        simp only [grammarBinary, grammarWidth]
        exact ⟨by omega, by omega, by omega⟩
      · rcases List.mem_append.mp inChildren with inLeft | inRight
        · obtain ⟨lower, upper, positive⟩ := leftIH base inLeft
          exact ⟨lower, by simp only [grammarWidth]; omega, positive⟩
        · obtain ⟨lower, upper, positive⟩ := rightIH (base + grammarWidth left) inRight
          exact ⟨by omega, by simp only [grammarWidth]; omega, positive⟩

theorem containing_rows_empty_of_absence (head : Nat) (rows : List Scope)
    (absent : ∀ row ∈ rows, ¬ ContainingRoll head row) : containingRows head rows = [] := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have here := absent row (by simp)
      have tailAbsent : ∀ other ∈ rest, ¬ ContainingRoll head other :=
        fun other member => absent other (by simp [member])
      change (row :: rest).filter (fun entry => decide (ContainingRoll head entry)) = []
      rw [List.filter_cons_of_neg
        (p := fun entry : Scope => decide (ContainingRoll head entry))
        (a := row) (fun truth => here (of_decide_eq_true truth))]
      exact ih tailAbsent

theorem grammar_containing_rows_empty_outside (source : Source) (base event : Nat)
    (outside : event < base ∨ base + grammarWidth source ≤ event) :
    containingRows event (grammarRows source base) = [] := by
  apply containing_rows_empty_of_absence
  intro row member contains
  obtain ⟨lower, upper, _⟩ := grammar_row_bounds source base row member
  obtain ⟨_, begins, ends⟩ := contains
  rcases outside with before | after <;> omega

/-- Full multiplicity and exact rows are derived from the grammar, including
    equal intervals with different IDs. The recursion only descends one arm. -/
theorem grammar_chain_equals_reversed_containing_rows (source : Source) (base event : Nat)
    (lower : base ≤ event) (upper : event < base + grammarWidth source) :
    grammarChain source base event = (containingRows event (grammarRows source base)).reverse := by
  induction source generalizing base with
  | atom => rfl
  | seq left right leftIH rightIH =>
      by_cases beforeSplit : event < base + grammarWidth left
      · have rightEmpty := grammar_containing_rows_empty_outside right
          (base + grammarWidth left) event (Or.inl beforeSplit)
        simpa [grammarChain, grammarRows, containingRows, beforeSplit,
          show (grammarRows right (base + grammarWidth left)).filter
            (fun row => decide (ContainingRoll event row)) = [] from rightEmpty]
          using leftIH base lower beforeSplit
      · have leftEmpty := grammar_containing_rows_empty_outside left base event
          (Or.inr (by omega))
        have rightUpper : event < base + grammarWidth left + grammarWidth right := by
          simpa [grammarWidth, Nat.add_assoc] using upper
        simpa [grammarChain, grammarRows, containingRows, beforeSplit,
          show (grammarRows left base).filter
            (fun row => decide (ContainingRoll event row)) = [] from leftEmpty]
          using rightIH (base + grammarWidth left) (by omega) rightUpper
  | roll id body ih =>
      have atRoot : ContainingRoll event (grammarRoll id base (grammarWidth body)) :=
        ⟨rfl, lower, upper⟩
      simpa [grammarChain, grammarRows, containingRows, atRoot, List.reverse_cons]
        using congrArg (fun rows => rows ++ [grammarRoll id base (grammarWidth body)])
          (ih base lower upper)
  | binary id route left right leftIH rightIH =>
      have notRoot : ¬ ContainingRoll event
          (grammarBinary id route base (grammarWidth left) (grammarWidth right)) := by
        cases route <;> simp [ContainingRoll, grammarBinary]
      by_cases beforeSplit : event < base + grammarWidth left
      · have rightEmpty := grammar_containing_rows_empty_outside right
          (base + grammarWidth left) event (Or.inl beforeSplit)
        simpa [grammarChain, grammarRows, containingRows, notRoot, beforeSplit,
          show (grammarRows right (base + grammarWidth left)).filter
            (fun row => decide (ContainingRoll event row)) = [] from rightEmpty]
          using leftIH base lower beforeSplit
      · have leftEmpty := grammar_containing_rows_empty_outside left base event
          (Or.inr (by omega))
        have rightUpper : event < base + grammarWidth left + grammarWidth right := by
          simpa [grammarWidth, Nat.add_assoc] using upper
        simpa [grammarChain, grammarRows, containingRows, notRoot, beforeSplit,
          show (grammarRows left base).filter
            (fun row => decide (ContainingRoll event row)) = [] from leftEmpty]
          using rightIH (base + grammarWidth left) (by omega) rightUpper

theorem grammar_constructs_complete_ancestor_chain (source : Source) (base event : Nat)
    (lower : base ≤ event) (upper : event < base + grammarWidth source) :
    CompleteAncestors event (grammarRows source base) (grammarChain source base event) := by
  intro row
  rw [grammar_chain_equals_reversed_containing_rows source base event lower upper]
  simp [containingRows]

theorem grammar_constructs_nodup_ancestor_chain (source : Source) (base event : Nat)
    (lower : base ≤ event) (upper : event < base + grammarWidth source)
    (rowsNodup : (grammarRows source base).Nodup) :
    (grammarChain source base event).Nodup := by
  rw [grammar_chain_equals_reversed_containing_rows source base event lower upper]
  exact (List.reverse_perm _).symm.nodup (List.Nodup.sublist List.filter_sublist rowsNodup)

structure GrammarEntry where
  row : Scope
  parent : Option Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Only Roll parent fields are used. Binary entries retain all Scope fields
    but their parent field here is deliberately irrelevant to this Roll index. -/
def grammarEntries : Source → Nat → Option Nat → List GrammarEntry
  | .atom, _, _ => []
  | .seq left right, base, parent =>
      grammarEntries left base parent ++
        grammarEntries right (base + grammarWidth left) parent
  | .roll id body, base, parent =>
      ⟨grammarRoll id base (grammarWidth body), parent⟩ ::
        grammarEntries body base (some id)
  | .binary id route left right, base, parent =>
      ⟨grammarBinary id route base (grammarWidth left) (grammarWidth right), none⟩ ::
        (grammarEntries left base parent ++
          grammarEntries right (base + grammarWidth left) parent)

theorem grammar_entry_rows_are_exact (source : Source) (base : Nat) (parent : Option Nat) :
    (grammarEntries source base parent).map (·.row) = grammarRows source base := by
  induction source generalizing base parent with
  | atom => rfl
  | seq left right leftIH rightIH => simp [grammarEntries, grammarRows, leftIH, rightIH]
  | roll id body ih => simp [grammarEntries, grammarRows, ih]
  | binary id route left right leftIH rightIH =>
      simp [grammarEntries, grammarRows, leftIH, rightIH]

def UniqueEntryIds (entries : List GrammarEntry) : Prop :=
  (entries.map (fun entry => entry.row.id)).Nodup

instance (entries : List GrammarEntry) : Decidable (UniqueEntryIds entries) :=
  inferInstanceAs (Decidable (entries.map (fun entry => entry.row.id)).Nodup)

def grammarAccepted (capacity : Nat) (source : Source) : Bool :=
  let entries := grammarEntries source 0 none
  decide (UniqueEntryIds entries) &&
    (decide (grammarWidth source ≤ capacity) &&
      entries.all (fun entry => decide (entry.row.id < capacity)))

theorem accepted_grammar_has_unique_ids (capacity : Nat) (source : Source)
    (accepted : grammarAccepted capacity source = true) :
    UniqueEntryIds (grammarEntries source 0 none) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1

theorem accepted_grammar_has_bounded_width (capacity : Nat) (source : Source)
    (accepted : grammarAccepted capacity source = true) : grammarWidth source ≤ capacity :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2).1

theorem accepted_grammar_has_bounded_ids (capacity : Nat) (source : Source)
    (accepted : grammarAccepted capacity source = true) (entry : GrammarEntry)
    (member : entry ∈ grammarEntries source 0 none) : entry.row.id < capacity := by
  have allIds := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2).2
  exact of_decide_eq_true (List.all_eq_true.mp allIds entry member)

theorem unique_row_ids_imply_nodup_rows (rows : List Scope)
    (unique : (rows.map (·.id)).Nodup) : rows.Nodup := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
      have parts : row.id ∉ rest.map (·.id) ∧ (rest.map (·.id)).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using unique
      exact List.nodup_cons.mpr ⟨fun member =>
        parts.1 (List.mem_map.mpr ⟨row, member, rfl⟩), ih parts.2⟩

theorem accepted_grammar_has_nodup_rows (capacity : Nat) (source : Source)
    (accepted : grammarAccepted capacity source = true) : (grammarRows source 0).Nodup := by
  apply unique_row_ids_imply_nodup_rows
  rw [← grammar_entry_rows_are_exact source 0 none, List.map_map]
  exact accepted_grammar_has_unique_ids capacity source accepted

theorem unique_entry_ids_identify_exact_entry (entries : List GrammarEntry)
    (unique : UniqueEntryIds entries) (one two : GrammarEntry)
    (firstMember : one ∈ entries) (secondMember : two ∈ entries)
    (sameId : one.row.id = two.row.id) : one = two := by
  induction entries with
  | nil => simp at firstMember
  | cons entry rest ih =>
      have parts : entry.row.id ∉ rest.map (fun row => row.row.id) ∧ UniqueEntryIds rest := by
        simpa only [UniqueEntryIds, List.map_cons, List.nodup_cons] using unique
      rcases List.mem_cons.mp firstMember with firstHere | firstLater
      · subst one
        rcases List.mem_cons.mp secondMember with secondHere | secondLater
        · exact secondHere.symm
        · have keyMember : two.row.id ∈ rest.map (fun row => row.row.id) :=
            List.mem_map.mpr ⟨two, secondLater, rfl⟩
          rw [← sameId] at keyMember
          exact False.elim (parts.1 keyMember)
      · rcases List.mem_cons.mp secondMember with secondHere | secondLater
        · subst two
          have keyMember : one.row.id ∈ rest.map (fun row => row.row.id) :=
            List.mem_map.mpr ⟨one, firstLater, rfl⟩
          rw [sameId] at keyMember
          exact False.elim (parts.1 keyMember)
        · exact ih parts.2 firstLater secondLater

theorem entry_lookup_returns_exact_member (entries : List GrammarEntry)
    (unique : UniqueEntryIds entries) (entry : GrammarEntry) (member : entry ∈ entries) :
    entries.find? (fun candidate => decide (candidate.row.id = entry.row.id)) = some entry := by
  cases found : entries.find? (fun candidate => decide (candidate.row.id = entry.row.id)) with
  | none =>
      have absent := List.find?_eq_none.mp found entry member
      simp at absent
  | some actual =>
      have actualMember := List.mem_of_find?_eq_some found
      have key : actual.row.id = entry.row.id := by
        simpa using List.find?_some found
      have same := unique_entry_ids_identify_exact_entry entries unique actual entry
        actualMember member key
      simp only [same]

def grammarParentLookup (entries : List GrammarEntry) (id : Nat) : Option Nat :=
  match entries.find? (fun entry => decide (entry.row.id = id)) with
  | none => none
  | some entry => entry.parent

theorem constructed_parent_lookup_agrees (entries : List GrammarEntry)
    (unique : UniqueEntryIds entries) (entry : GrammarEntry) (member : entry ∈ entries) :
    grammarParentLookup entries entry.row.id = entry.parent := by
  simp only [grammarParentLookup, entry_lookup_returns_exact_member entries unique entry member]

theorem parent_links_push (parent : Nat → Option Nat) (row : Scope) (outer : List Scope)
    (parentField : parent row.id = outer.head?.map (·.id))
    (outerLinks : ParentLinks parent outer) : ParentLinks parent (row :: outer) := by
  cases outer with
  | nil => exact parentField
  | cons next rest => exact ⟨parentField, outerLinks⟩

/-- Structural recursion simultaneously constructs the chain's exact links.
    Agreement with the constructed table is discharged below by unique IDs. -/
theorem grammar_chain_has_constructed_parent_links (source : Source) (base event : Nat)
    (outer : List Scope) (parent : Nat → Option Nat)
    (lower : base ≤ event) (upper : event < base + grammarWidth source)
    (agreement : ∀ entry ∈ grammarEntries source base (outer.head?.map (·.id)),
      parent entry.row.id = entry.parent)
    (outerLinks : ParentLinks parent outer) :
    ParentLinks parent (grammarChain source base event ++ outer) := by
  induction source generalizing base outer with
  | atom => simpa [grammarChain] using outerLinks
  | seq left right leftIH rightIH =>
      by_cases beforeSplit : event < base + grammarWidth left
      · have leftAgreement : ∀ entry ∈ grammarEntries left base (outer.head?.map (·.id)),
            parent entry.row.id = entry.parent := by
          intro entry member
          exact agreement entry (by simp [grammarEntries, member])
        simpa [grammarChain, beforeSplit] using
          leftIH base outer lower beforeSplit leftAgreement outerLinks
      · have rightAgreement : ∀ entry ∈ grammarEntries right
            (base + grammarWidth left) (outer.head?.map (·.id)),
            parent entry.row.id = entry.parent := by
          intro entry member
          exact agreement entry (by simp [grammarEntries, member])
        have rightUpper : event < base + grammarWidth left + grammarWidth right := by
          simpa [grammarWidth, Nat.add_assoc] using upper
        simpa [grammarChain, beforeSplit] using
          rightIH (base + grammarWidth left) outer (by omega) rightUpper rightAgreement outerLinks
  | roll id body ih =>
      let row := grammarRoll id base (grammarWidth body)
      have parentField : parent row.id = outer.head?.map (·.id) :=
        agreement ⟨row, outer.head?.map (·.id)⟩ (by simp [grammarEntries, row])
      have pushed := parent_links_push parent row outer parentField outerLinks
      have bodyAgreement : ∀ entry ∈ grammarEntries body base
          ((row :: outer).head?.map (·.id)), parent entry.row.id = entry.parent := by
        intro entry member
        apply agreement entry
        apply List.mem_cons_of_mem
        simpa [row, grammarRoll] using member
      have bodyLinks := ih base (row :: outer) lower upper bodyAgreement pushed
      simpa [grammarChain, List.append_assoc, row] using bodyLinks
  | binary id route left right leftIH rightIH =>
      by_cases beforeSplit : event < base + grammarWidth left
      · have leftAgreement : ∀ entry ∈ grammarEntries left base (outer.head?.map (·.id)),
            parent entry.row.id = entry.parent := by
          intro entry member
          exact agreement entry (by simp [grammarEntries, member])
        simpa [grammarChain, beforeSplit] using
          leftIH base outer lower beforeSplit leftAgreement outerLinks
      · have rightAgreement : ∀ entry ∈ grammarEntries right
            (base + grammarWidth left) (outer.head?.map (·.id)),
            parent entry.row.id = entry.parent := by
          intro entry member
          exact agreement entry (by simp [grammarEntries, member])
        have rightUpper : event < base + grammarWidth left + grammarWidth right := by
          simpa [grammarWidth, Nat.add_assoc] using upper
        simpa [grammarChain, beforeSplit] using
          rightIH (base + grammarWidth left) outer (by omega) rightUpper rightAgreement outerLinks

def constructedGrammarParent (source : Source) : Nat → Option Nat :=
  grammarParentLookup (grammarEntries source 0 none)

theorem accepted_grammar_constructs_parent_links (capacity : Nat) (source : Source)
    (accepted : grammarAccepted capacity source = true) (event : Nat)
    (inside : event < grammarWidth source) :
    ParentLinks (constructedGrammarParent source) (grammarChain source 0 event) := by
  have agreement : ∀ entry ∈ grammarEntries source 0 (([] : List Scope).head?.map (·.id)),
      constructedGrammarParent source entry.row.id = entry.parent := by
    intro entry member
    exact constructed_parent_lookup_agrees (grammarEntries source 0 none)
      (accepted_grammar_has_unique_ids capacity source accepted) entry member
  simpa using grammar_chain_has_constructed_parent_links source 0 event []
    (constructedGrammarParent source) (by omega) (by simpa using inside) agreement trivial

def grammarMarkers (source : Source) (base : Nat) : List Marker :=
  (grammarRows source base).map (fun row => ⟨row.start, some row⟩)

theorem grammar_markers_extract_exact_rows (source : Source) (base : Nat) :
    primaryRows (grammarMarkers source base) = grammarRows source base := by
  simp [grammarMarkers, primaryRows, List.filterMap_map, Function.comp_def]

theorem grammar_primary_markers_start_at_scope_start (source : Source) (base : Nat) :
    PrimaryAtStart (grammarMarkers source base) := by
  intro marker member row primary
  obtain ⟨original, _, sameMarker⟩ := List.mem_map.mp member
  subst marker
  have sameRow : original = row := Option.some.inj primary
  subst row
  rfl

def constructedGrammarHead (source : Source) (event : Nat) : Option Scope :=
  if event < grammarWidth source then (grammarChain source 0 event).head? else none

def constructedGrammarQuery (source : Source) (head : Nat) : Option Scope :=
  pointerMarkerQuery head (constructedGrammarHead source head)
    (constructedGrammarParent source) (grammarMarkers source 0)

/-- End-to-end finite construction theorem: ancestor completeness, all ancestor
    multiplicities, unique rows, parent links, and nonempty intervals are
    derived from the accepted grammar. None is a query-equivalence premise. -/
theorem accepted_grammar_constructed_query_equals_full_scan (capacity : Nat) (source : Source)
    (accepted : grammarAccepted capacity source = true) (head : Nat) :
    constructedGrammarQuery source head = referenceQuery head (grammarRows source 0) := by
  by_cases inside : head < grammarWidth source
  · have rowNodup := accepted_grammar_has_nodup_rows capacity source accepted
    have chainNodup := grammar_constructs_nodup_ancestor_chain source 0 head
      (by omega) (by simpa using inside) rowNodup
    have complete := grammar_constructs_complete_ancestor_chain source 0 head
      (by omega) (by simpa using inside)
    have nonempty : NonemptyScopes (primaryRows (grammarMarkers source 0)) := by
      rw [grammar_markers_extract_exact_rows]
      intro row member
      exact (grammar_row_bounds source 0 row member).2.2
    have final := pointer_marker_query_equals_original_query head
      (constructedGrammarHead source head) (constructedGrammarParent source)
      (grammarMarkers source 0) (grammarChain source 0 head)
      (by simp [constructedGrammarHead, inside])
      (accepted_grammar_constructs_parent_links capacity source accepted head inside)
      (by simpa only [grammar_markers_extract_exact_rows] using rowNodup)
      chainNodup (by simpa only [grammar_markers_extract_exact_rows] using complete)
      nonempty (grammar_primary_markers_start_at_scope_start source 0)
    simpa only [constructedGrammarQuery, grammar_markers_extract_exact_rows] using final
  · have absent := out_of_range_head_returns_none head (grammarWidth source)
      (grammarRows source 0)
      (fun row member => by simpa using (grammar_row_bounds source 0 row member).2.1)
      (by omega)
    simp [constructedGrammarQuery, constructedGrammarHead, inside, pointerMarkerQuery,
      pointerSelection, pointerProbe, absent]

theorem equal_intervals_with_distinct_roll_ids_keep_both_ancestors :
    let source := Source.roll 7 (.roll 2 .atom)
    grammarAccepted 8 source = true ∧
      grammarChain source 0 0 = [grammarRoll 2 0 1, grammarRoll 7 0 1] ∧
      constructedGrammarQuery source 0 = none ∧
      referenceQuery 0 (grammarRows source 0) = none := by
  decide

theorem sparse_unsorted_scope_ids_preserve_exact_selected_rows :
    let source := Source.binary 11 true (.roll 7 .atom) (.roll 2 .atom)
    grammarAccepted 12 source = true ∧
      (grammarRows source 0).map (·.id) = [11, 7, 2] ∧
      constructedGrammarQuery source 0 = some (grammarRoll 7 0 1) ∧
      constructedGrammarQuery source 1 = some (grammarRoll 2 1 1) := by
  decide

theorem accepted_constructor_rejects_duplicate_ordinal_across_kinds :
    grammarAccepted 8 (Source.roll 7 (.binary 7 false .atom .atom)) = false := by
  decide

theorem accepted_constructor_rejects_out_of_capacity_id :
    grammarAccepted 8 (Source.roll 8 .atom) = false := by
  decide

theorem binary_child_is_rejected_even_with_single_roll_ancestor (route : Bool) :
    let source := Source.roll 9 (.binary 4 route .atom .atom)
    grammarAccepted 10 source = true ∧
      grammarChain source 0 0 = [grammarRoll 9 0 2] ∧
      constructedGrammarQuery source 0 = none := by
  cases route <;> decide

theorem atom_source_has_no_roll_and_outside_head_is_none :
    grammarAccepted 1 .atom = true ∧
      constructedGrammarQuery .atom 0 = none ∧ constructedGrammarQuery .atom 1 = none := by
  decide

end Hibana.PositiveEntryScopeIteration
