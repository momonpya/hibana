import Hibana.MarkerQueryHoist

set_option autoImplicit false

/-!
Delay the existing immutable first-match scope query until the existing
interval tests need it. A selected source Roll-enter is itself a matching
enter, so the original query is total. No uniqueness premise is needed:
duplicate keys, differing minimum bits and sentinel-only bounds are allowed.

The unchanged query still reads the first full raw-key enter and its actual
minimum bit. Bounds, source_precedes, marker order, first blocking marker and
constructor rejection remain unchanged. The cost model counts whole-catalogue
scope queries, not CPU instructions or elapsed time. This is a local source
correspondence proof, not whole-Rust/compiler refinement.
-/
namespace Hibana.NullableHardEdgeBounds

open MarkerQueryHoist

/-- The current marker makes a first-match scan total even if an earlier
same-key enter has another bit. Explicit decidable reflexivity avoids an
irrelevant Ord-derived instance. -/
theorem present_enter_makes_the_original_scan_total
    (markers : List RawMarker) (selected : RawMarker)
    (member : selected ∈ markers) (enter : enterBit selected.tag = true) :
    ∃ bit, directRollScan markers selected.rawScope = .ok bit := by
  induction markers with
  | nil => simp at member
  | cons head tail ih =>
      cases hit : (head.rawScope == selected.rawScope && enterBit head.tag) with
      | true =>
          exact ⟨nullableBit head.tag, by simp only [directRollScan, hit, ↓reduceIte]⟩
      | false =>
          have inTail : selected ∈ tail := by
            rcases List.mem_cons.mp member with equal | later
            · subst selected
              have reflexive : (head.rawScope == head.rawScope) = true :=
                decide_eq_true (Eq.refl head.rawScope)
              simp only [reflexive, enter, Bool.and_self] at hit
              cases hit
            · exact later
          obtain ⟨bit, succeeds⟩ := ih inTail
          exact ⟨bit, by simpa only [directRollScan, hit, Bool.false_eq_true, ↓reduceIte] using succeeds⟩

theorem selected_roll_makes_the_complete_original_query_total
    (markers : List RawMarker) (selected : RawMarker)
    (member : selected ∈ markers) (enter : enterBit selected.tag = true)
    (isRoll : rollGate ⟨selected.rawScope⟩ = .ok true) :
    ∃ bit, directRollQuery markers ⟨selected.rawScope⟩ = .ok bit := by
  obtain ⟨bit, succeeds⟩ := present_enter_makes_the_original_scan_total markers selected member enter
  refine ⟨bit, ?_⟩
  simpa only [directRollQuery, isRoll] using succeeds

def queryFirst (query : Result Bool) (within : Bool) : Result Bool :=
  match query with
  | .error error => .error error
  | .ok bit => .ok (bit && within)

def boundsFirst (query : Unit → Result Bool) (within : Bool) : Result Bool :=
  if within then query () else .ok false

theorem delaying_a_total_query_preserves_the_exact_result
    (query : Result Bool) (within bit : Bool) (succeeds : query = .ok bit) :
    queryFirst query within = boundsFirst (fun _ => query) within := by
  cases within <;> cases bit <;> cases succeeds <;> rfl

structure RollRow where
  marker : RawMarker
  markerIndex : Nat
  first : Nat
  stop : Nat

/-- Exact original bounds, with no positivity or non-sentinel premise. -/
def crosses (before after : Nat) (row : RollRow) : Bool :=
  decide (row.first ≤ before) && decide (before < row.stop) &&
    !(decide (row.first ≤ after) && decide (after < row.stop))

def originalRow (markers : List RawMarker) (before after : Nat) (row : RollRow) : Result Bool :=
  queryFirst (directRollQuery markers ⟨row.marker.rawScope⟩) (crosses before after row)

def delayedRow (markers : List RawMarker) (before after : Nat) (row : RollRow) : Result Bool :=
  boundsFirst (fun _ => directRollQuery markers ⟨row.marker.rawScope⟩) (crosses before after row)

def RowsCovered (markers : List RawMarker) (rows : List RollRow) : Prop :=
  ∀ row ∈ rows, row.marker ∈ markers ∧ enterBit row.marker.tag = true ∧
    rollGate ⟨row.marker.rawScope⟩ = .ok true

theorem every_selected_row_keeps_the_original_first_match
    (markers : List RawMarker) (row : RollRow) (before after : Nat)
    (member : row.marker ∈ markers) (enter : enterBit row.marker.tag = true)
    (isRoll : rollGate ⟨row.marker.rawScope⟩ = .ok true) :
    originalRow markers before after row = delayedRow markers before after row := by
  obtain ⟨bit, succeeds⟩ := selected_roll_makes_the_complete_original_query_total
    markers row.marker member enter isRoll
  exact delaying_a_total_query_preserves_the_exact_result
    (directRollQuery markers ⟨row.marker.rawScope⟩) (crosses before after row) bit succeeds

structure Observation where
  firstBlock : Option Nat
  visited : Nat
  scopeQueries : Nat

def visible (result : Observation) : Option Nat × Nat := (result.firstBlock, result.visited)

def afterRow (cost : Nat) (later : Observation) : Observation :=
  ⟨later.firstBlock, later.visited + 1, later.scopeQueries + cost⟩

/-- The same finite source-catalogue order and first blocking return. -/
def walk (blocks : RollRow → Result Bool) (cost : RollRow → Nat) :
    List RollRow → Result Observation
  | [] => .ok ⟨none, 0, 0⟩
  | row :: rest =>
      match blocks row with
      | .error error => .error error
      | .ok true => .ok ⟨some row.markerIndex, 1, cost row⟩
      | .ok false => (walk blocks cost rest).map (afterRow (cost row))

def plainWalk (blocks : RollRow → Result Bool) : List RollRow → Result (Option Nat × Nat)
  | [] => .ok (none, 0)
  | row :: rest =>
      match blocks row with
      | .error error => .error error
      | .ok true => .ok (some row.markerIndex, 1)
      | .ok false => (plainWalk blocks rest).map (fun later => (later.1, later.2 + 1))

theorem recording_query_work_preserves_the_first_stop_and_visited_prefix
    (blocks : RollRow → Result Bool) (cost : RollRow → Nat) (rows : List RollRow) :
    (walk blocks cost rows).map visible = plainWalk blocks rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
      cases result : blocks head with
      | error error => simp only [walk, plainWalk, result, Except.map]
      | ok bit =>
          cases bit with
          | true => simp only [walk, plainWalk, result, Except.map, visible]
          | false =>
              simp only [walk, plainWalk, result]
              rw [← ih]
              cases walk blocks cost tail <;> rfl

theorem pointwise_result_equality_preserves_the_whole_finite_walk
    (one two : RollRow → Result Bool) (rows : List RollRow)
    (same : ∀ row ∈ rows, one row = two row) : plainWalk one rows = plainWalk two rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
      have headSame := same head List.mem_cons_self
      have tailSame : ∀ row ∈ tail, one row = two row := by
        intro row member
        exact same row (List.mem_cons_of_mem head member)
      simp only [plainWalk, headSame, ih tailSame]

def delayedCost (before after : Nat) (row : RollRow) : Nat :=
  if crosses before after row then 1 else 0

theorem an_outside_row_never_rescans_the_scope_catalogue
    (before after : Nat) (row : RollRow) (outside : crosses before after row = false) :
    delayedCost before after row = 0 := by
  simp only [delayedCost, outside, Bool.false_eq_true, ↓reduceIte]

theorem a_crossing_row_keeps_the_original_scope_query
    (before after : Nat) (row : RollRow) (inside : crosses before after row = true) :
    delayedCost before after row = 1 := by simp only [delayedCost, inside, ↓reduceIte]

theorem delayed_row_query_count_is_at_most_the_original
    (before after : Nat) (row : RollRow) : delayedCost before after row ≤ 1 := by
  unfold delayedCost
  cases crosses before after row <;> decide

theorem same_rows_preserve_the_first_stop_and_full_visited_prefix
    (markers : List RawMarker) (rows : List RollRow) (before after : Nat)
    (covered : RowsCovered markers rows) :
    (walk (originalRow markers before after) (fun _ => 1) rows).map visible =
      (walk (delayedRow markers before after) (delayedCost before after) rows).map visible := by
  rw [recording_query_work_preserves_the_first_stop_and_visited_prefix,
      recording_query_work_preserves_the_first_stop_and_visited_prefix]
  apply pointwise_result_equality_preserves_the_whole_finite_walk
  intro row member
  have fields := covered row member
  exact every_selected_row_keeps_the_original_first_match
    markers row before after fields.1 fields.2.1 fields.2.2

theorem pointwise_cheaper_queries_cannot_increase_complete_walk_work
    (one two : RollRow → Result Bool) (oldCost newCost : RollRow → Nat)
    (rows : List RollRow) (oldResult newResult : Observation)
    (same : ∀ row ∈ rows, one row = two row)
    (cheaper : ∀ row ∈ rows, newCost row ≤ oldCost row)
    (oldRan : walk one oldCost rows = .ok oldResult)
    (newRan : walk two newCost rows = .ok newResult) :
    newResult.scopeQueries ≤ oldResult.scopeQueries := by
  induction rows generalizing oldResult newResult with
  | nil => cases oldRan; cases newRan; exact Nat.le_refl 0
  | cons head tail ih =>
      have headSame := same head List.mem_cons_self
      have headCheaper := cheaper head List.mem_cons_self
      have tailSame : ∀ row ∈ tail, one row = two row := by
        intro row member
        exact same row (List.mem_cons_of_mem head member)
      have tailCheaper : ∀ row ∈ tail, newCost row ≤ oldCost row := by
        intro row member
        exact cheaper row (List.mem_cons_of_mem head member)
      cases first : one head with
      | error error => simp [walk, first] at oldRan
      | ok bit =>
          have second : two head = .ok bit := headSame.symm.trans first
          cases bit with
          | true =>
              simp only [walk, first] at oldRan
              simp only [walk, second] at newRan
              cases oldRan
              cases newRan
              exact headCheaper
          | false =>
              cases oldTail : walk one oldCost tail with
              | error error => simp [walk, first, oldTail, Except.map] at oldRan
              | ok oldValue =>
                  cases newTail : walk two newCost tail with
                  | error error => simp [walk, second, newTail, Except.map] at newRan
                  | ok newValue =>
                      have remaining := ih oldValue newValue tailSame tailCheaper oldTail newTail
                      simp only [walk, first, oldTail, Except.map] at oldRan
                      simp only [walk, second, newTail, Except.map] at newRan
                      cases oldRan
                      cases newRan
                      exact Nat.add_le_add remaining headCheaper

theorem filtering_outside_rows_never_increases_scope_rescans
    (markers : List RawMarker) (rows : List RollRow) (before after : Nat)
    (covered : RowsCovered markers rows) (oldResult newResult : Observation)
    (oldRan : walk (originalRow markers before after) (fun _ => 1) rows = .ok oldResult)
    (newRan : walk (delayedRow markers before after) (delayedCost before after) rows = .ok newResult) :
    newResult.scopeQueries ≤ oldResult.scopeQueries := by
  apply pointwise_cheaper_queries_cannot_increase_complete_walk_work
    (originalRow markers before after) (delayedRow markers before after)
    (fun _ => 1) (delayedCost before after) rows oldResult newResult
  · intro row member
    have fields := covered row member
    exact every_selected_row_keeps_the_original_first_match
      markers row before after fields.1 fields.2.1 fields.2.2
  · intro row _
    exact delayed_row_query_count_is_at_most_the_original before after row
  · exact oldRan
  · exact newRan

def hardEdge (precedes : Bool) (blocks : RollRow → Result Bool) (cost : RollRow → Nat)
    (rows : List RollRow) : Result Bool :=
  if precedes then (walk blocks cost rows).map (fun result => result.firstBlock.isNone)
  else .ok false

theorem complete_hard_edge_result_is_preserved
    (markers : List RawMarker) (rows : List RollRow) (before after : Nat)
    (precedes : Bool) (covered : RowsCovered markers rows) :
    hardEdge precedes (originalRow markers before after) (fun _ => 1) rows =
      hardEdge precedes (delayedRow markers before after) (delayedCost before after) rows := by
  cases precedes with
  | false => rfl
  | true =>
      have same := same_rows_preserve_the_first_stop_and_full_visited_prefix
        markers rows before after covered
      have observe := congrArg (fun result : Result (Option Nat × Nat) =>
        result.map (fun value => value.1.isNone)) same
      have erase (result : Result Observation) :
          (result.map visible).map (fun value => value.1.isNone) =
            result.map (fun value => value.firstBlock.isNone) := by
        cases result <;> rfl
      dsimp only at observe
      rw [erase, erase] at observe
      exact observe

/-- The same actual constructor result is reused; no extra uniqueness or
well-formed-interval filter narrows its accepted domain. -/
def afterConstruction (accepted : Bool) (result : Unit → Result Bool) : Result Bool :=
  if accepted then result () else .error .invariant

theorem the_unchanged_constructor_and_whole_hard_edge_agree
    (accepted : Bool) (markers : List RawMarker) (rows : List RollRow)
    (before after : Nat) (precedes : Bool)
    (covered : accepted = true → RowsCovered markers rows) :
    afterConstruction accepted
      (fun _ => hardEdge precedes (originalRow markers before after) (fun _ => 1) rows) =
    afterConstruction accepted
      (fun _ => hardEdge precedes (delayedRow markers before after) (delayedCost before after) rows) := by
  cases accepted with
  | false => rfl
  | true => exact complete_hard_edge_result_is_preserved markers rows before after precedes (covered rfl)

end Hibana.NullableHardEdgeBounds
