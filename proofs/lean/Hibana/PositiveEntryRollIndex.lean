import Std

/-
  Finite construction proof for the roll-head portion of a source-order index.

  The reference reads every roll interval.  The indexed computation sweeps
  every event, pops expired heads, opens all intervals starting there in source
  order, and stores the resulting head.  Its initial stack is empty.  The main
  theorem assumes only finite valid interval bounds, never index correctness or
  equivalence of the two queries.

  The second part constructs a mixed scope stack, checks nesting on every
  push, and proves that its complete accepted head table has the same queries.
  This is not a proof of arbitrary Rust, byte decoding, sparse ScopeId encoding,
  or pointer-array implementation.  Those implementation correspondences must
  remain explicit when this theorem is used to justify a Rust change.
-/
namespace Hibana.PositiveEntryRollIndex

structure Interval where
  id : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def live (event : Nat) (scope : Interval) : Bool := decide (event < scope.stop)

def scanNonrepeating (scopes : List Interval) (event : Nat) : Bool :=
  !(scopes.any fun scope => decide (scope.start ≤ event) && live event scope)

def popExpired (event : Nat) : List Interval → List Interval
  | [] => []
  | scope :: rest =>
      if scope.stop ≤ event then popExpired event rest else scope :: rest

def openings (scopes : List Interval) (event : Nat) : List Interval :=
  scopes.filter fun scope => decide (scope.start = event)

def step (scopes : List Interval) (event : Nat) (stack : List Interval) :
    List Interval :=
  (openings scopes event).reverse ++ popExpired event stack

def buildHeads (scopes : List Interval) (event : Nat) :
    Nat → List Interval → List (Option Interval)
  | 0, _ => []
  | remaining + 1, stack =>
      let next := step scopes event stack
      next.head? :: buildHeads scopes (event + 1) remaining next

def positiveIntervals (scopes : List Interval) : Prop :=
  ∀ scope ∈ scopes, scope.start < scope.stop

def boundedIntervals (count : Nat) (scopes : List Interval) : Prop :=
  ∀ scope ∈ scopes, scope.stop ≤ count

theorem any_or {α : Type} (xs : List α) (p q : α → Bool) :
    xs.any (fun x => p x || q x) = (xs.any p || xs.any q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, ih]
    cases p x <;> cases q x <;> cases xs.any p <;> cases xs.any q <;> rfl

/-- Once an interval has expired it cannot become live at a later cursor. -/
theorem pop_preserves_future (stack : List Interval) (event future : Nat)
    (forward : event ≤ future) :
    (popExpired event stack).any (live future) = stack.any (live future) := by
  induction stack with
  | nil => rfl
  | cons scope rest ih =>
    by_cases expired : scope.stop ≤ event
    · have dead : ¬future < scope.stop := by omega
      simp [popExpired, expired, live, dead, ih]
    · simp [popExpired, expired]

/-- Pop-until-live gives a head exactly when the old stack has a live row. -/
theorem popped_head_presence (stack : List Interval) (event : Nat) :
    (popExpired event stack).head?.isNone = !(stack.any (live event)) := by
  induction stack with
  | nil => rfl
  | cons scope rest ih =>
    by_cases expired : scope.stop ≤ event
    · have dead : ¬event < scope.stop := by omega
      simp [popExpired, expired, live, dead, ih]
    · have alive : event < scope.stop := by omega
      simp [popExpired, expired, live, alive]

/-- This invariant is proved from the empty stack below, not assumed by the
public theorem.  It records all already-opened rows for every future event. -/
def SweepInvariant (scopes stack : List Interval) (cursor : Nat) : Prop :=
  ∀ future, cursor ≤ future →
    stack.any (live future) = scopes.any
      (fun scope => decide (scope.start < cursor) && live future scope)

theorem empty_sweep_invariant (scopes : List Interval) :
    SweepInvariant scopes [] 0 := by
  intro future forward
  simp

theorem step_presence (scopes stack : List Interval) (cursor future : Nat)
    (invariant : SweepInvariant scopes stack cursor)
    (forward : cursor ≤ future) :
    (step scopes cursor stack).any (live future) = scopes.any
      (fun scope => decide (scope.start ≤ cursor) && live future scope) := by
  unfold step openings
  simp only [List.any_append, List.any_reverse, List.any_filter]
  rw [pop_preserves_future stack cursor future forward, invariant future forward]
  rw [← any_or]
  apply List.any_congr rfl
  intro scope
  rw [← Bool.and_or_distrib_right]
  by_cases same : scope.start = cursor
  · simp [same]
  · by_cases earlier : scope.start < cursor
    · have before : scope.start ≤ cursor := Nat.le_of_lt earlier
      simp [same, earlier, before]
    · have after : ¬scope.start ≤ cursor := by omega
      simp [same, earlier, after]

theorem step_invariant (scopes stack : List Interval) (cursor : Nat)
    (invariant : SweepInvariant scopes stack cursor) :
    SweepInvariant scopes (step scopes cursor stack) (cursor + 1) := by
  intro future forward
  rw [step_presence scopes stack cursor future invariant (by omega)]
  apply List.any_congr rfl
  intro scope
  simp only [Nat.lt_succ_iff]

theorem step_head_presence (scopes stack : List Interval) (cursor : Nat)
    (positive : positiveIntervals scopes) :
    (step scopes cursor stack).head?.isNone =
      !((step scopes cursor stack).any (live cursor)) := by
  have openedLive : ∀ scope ∈ (openings scopes cursor).reverse,
      live cursor scope = true := by
    intro scope member
    have opened : scope ∈ openings scopes cursor := List.mem_reverse.mp member
    have selected := List.mem_filter.mp opened
    have atCursor : scope.start = cursor := of_decide_eq_true selected.2
    have alive : cursor < scope.stop := by
      rw [← atCursor]
      exact positive scope selected.1
    simp [live, alive]
  cases opened : (openings scopes cursor).reverse with
  | nil =>
    simp only [step, opened, List.nil_append]
    rw [popped_head_presence, pop_preserves_future stack cursor cursor (Nat.le_refl _)]
  | cons scope rest =>
    have alive : live cursor scope = true := openedLive scope (by simp [opened])
    simp [step, opened, alive]

theorem step_query_eq_scan (scopes stack : List Interval) (cursor : Nat)
    (positive : positiveIntervals scopes)
    (invariant : SweepInvariant scopes stack cursor) :
    (step scopes cursor stack).head?.isNone = scanNonrepeating scopes cursor := by
  rw [step_head_presence scopes stack cursor positive,
    step_presence scopes stack cursor cursor invariant (Nat.le_refl _)]
  rfl

/-- Every stored head, with the entire sweep defined above, matches the full
interval scan.  The loop induction derives and carries the invariant. -/
theorem build_lookup_eq_scan (scopes stack : List Interval)
    (cursor count index : Nat) (positive : positiveIntervals scopes)
    (invariant : SweepInvariant scopes stack cursor) (within : index < count) :
    ((buildHeads scopes cursor count stack).getD index none).isNone =
      scanNonrepeating scopes (cursor + index) := by
  induction count generalizing cursor stack index with
  | zero => omega
  | succ count ih =>
    cases index with
    | zero =>
      simpa [buildHeads] using step_query_eq_scan scopes stack cursor positive invariant
    | succ index =>
      have next := ih (step scopes cursor stack) (cursor + 1) index
        (step_invariant scopes stack cursor invariant) (by omega)
      simpa [buildHeads, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next

def indexedLegacyQuery (scopes : List Interval) (count event : Nat) : Bool :=
  if event < count then
    ((buildHeads scopes 0 count []).getD event none).isNone
  else true

/-- Out-of-range legacy queries are true, unlike the bounded runtime helper.
This is why the Rust adapter must keep its explicit out-of-range disjunct. -/
theorem scan_outside (scopes : List Interval) (count event : Nat)
    (bounded : boundedIntervals count scopes) (outside : count ≤ event) :
    scanNonrepeating scopes event = true := by
  have dead : scopes.any (fun scope =>
      decide (scope.start ≤ event) && live event scope) = false := by
    apply List.any_eq_false.mpr
    intro scope member
    have boundary := bounded scope member
    have stopped : ¬event < scope.stop := by omega
    simp [live, stopped]
  simp [scanNonrepeating, dead]

/-- No assumed index law: both the finite builder and full scan are concrete,
and their equality follows for every event from valid source interval bounds. -/
theorem indexed_legacy_query_eq_scan (scopes : List Interval) (count event : Nat)
    (positive : positiveIntervals scopes) (bounded : boundedIntervals count scopes) :
    indexedLegacyQuery scopes count event = scanNonrepeating scopes event := by
  by_cases within : event < count
  · simpa [indexedLegacyQuery, within] using
      build_lookup_eq_scan scopes [] 0 count event positive
        (empty_sweep_invariant scopes) within
  · simp [indexedLegacyQuery, within,
      scan_outside scopes count event bounded (by omega)]

def indexedBoundedQuery (scopes : List Interval) (count event : Nat) : Bool :=
  decide (event < count) && ((buildHeads scopes 0 count []).getD event none).isNone

theorem bounded_helper_eq_guarded_scan (scopes : List Interval) (count event : Nat)
    (positive : positiveIntervals scopes) :
    indexedBoundedQuery scopes count event =
      (decide (event < count) && scanNonrepeating scopes event) := by
  by_cases within : event < count
  · have query := build_lookup_eq_scan scopes [] 0 count event positive
      (empty_sweep_invariant scopes) within
    simpa [indexedBoundedQuery, within] using query
  · simp [indexedBoundedQuery, within]

/-! Mixed binary/roll scope stack, retaining every non-roll frame. -/

structure Frame where
  isRoll : Bool
  span : Interval
  deriving DecidableEq, Repr

def projectRolls (frames : List Frame) : List Interval :=
  (frames.filter (·.isRoll)).map (·.span)

def EndNested (frames : List Frame) : Prop :=
  frames.Pairwise (fun inner outer => inner.span.stop ≤ outer.span.stop)

def popMixed (event : Nat) : List Frame → List Frame
  | [] => []
  | frame :: rest =>
      if frame.span.stop ≤ event then popMixed event rest else frame :: rest

theorem projection_member (frames : List Frame) (scope : Interval)
    (member : scope ∈ projectRolls frames) :
    ∃ frame ∈ frames, frame.span = scope := by
  obtain ⟨frame, present, equal⟩ := List.mem_map.mp member
  exact ⟨frame, (List.mem_filter.mp present).1, equal⟩

theorem pop_all_live (stack : List Interval) (event : Nat)
    (alive : ∀ scope ∈ stack, event < scope.stop) :
    popExpired event stack = stack := by
  cases stack with
  | nil => rfl
  | cons scope rest =>
    have fresh := alive scope (by simp)
    have notExpired : ¬scope.stop ≤ event := by omega
    simp [popExpired, notExpired]

theorem pop_mixed_preserves_nested (stack : List Frame) (event : Nat)
    (nested : EndNested stack) : EndNested (popMixed event stack) := by
  induction stack with
  | nil => exact nested
  | cons frame rest ih =>
    by_cases expired : frame.span.stop ≤ event
    · simpa [popMixed, expired] using ih (List.pairwise_cons.mp nested).2
    · simpa [popMixed, expired] using nested

/-- A live inner binary frame cannot hide an expired enclosing roll.  This is
derived from the checked parent containment, not assumed as a projection law. -/
theorem mixed_pop_projects (stack : List Frame) (event : Nat)
    (nested : EndNested stack) :
    projectRolls (popMixed event stack) = popExpired event (projectRolls stack) := by
  induction stack with
  | nil => rfl
  | cons frame rest ih =>
    have pair := List.pairwise_cons.mp nested
    by_cases expired : frame.span.stop ≤ event
    · have tail := ih pair.2
      cases roll : frame.isRoll <;>
        simpa [popMixed, expired, projectRolls, roll, popExpired] using tail
    · have fresh : event < frame.span.stop := by omega
      have allFresh : ∀ scope ∈ projectRolls rest, event < scope.stop := by
        intro scope present
        obtain ⟨outer, member, equal⟩ := projection_member rest scope present
        have enclosing := pair.1 outer member
        rw [equal] at enclosing
        omega
      have noPop := pop_all_live (projectRolls rest) event allFresh
      cases roll : frame.isRoll with
      | false => simpa [popMixed, expired, projectRolls, roll] using noPop.symm
      | true => simp [popMixed, expired, projectRolls, roll, popExpired]

def canPush (frame : Frame) (stack : List Frame) : Bool :=
  match stack with
  | [] => true
  | outer :: _ => decide (frame.span.stop ≤ outer.span.stop)

def pushFrames : List Frame → List Frame → Option (List Frame)
  | [], stack => some stack
  | frame :: rest, stack =>
      if canPush frame stack then pushFrames rest (frame :: stack) else none

theorem allowed_push_nested (frame : Frame) (stack : List Frame)
    (nested : EndNested stack) (allowed : canPush frame stack = true) :
    EndNested (frame :: stack) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, nested⟩
  cases stack with
  | nil => simp
  | cons outer rest =>
    have bound : frame.span.stop ≤ outer.span.stop := by
      simpa [canPush] using allowed
    intro ancestor member
    rcases List.mem_cons.mp member with equal | member
    · simpa [equal] using bound
    · exact Nat.le_trans bound ((List.pairwise_cons.mp nested).1 ancestor member)

theorem pushed_frames_result (opened stack result : List Frame)
    (accepted : pushFrames opened stack = some result) :
    result = opened.reverse ++ stack := by
  induction opened generalizing stack result with
  | nil => simpa [pushFrames] using accepted.symm
  | cons frame rest ih =>
    simp only [pushFrames] at accepted
    split at accepted
    · simpa [List.reverse_cons, List.append_assoc] using ih (frame :: stack) result accepted
    · cases accepted

theorem pushed_frames_nested (opened stack result : List Frame)
    (nested : EndNested stack) (accepted : pushFrames opened stack = some result) :
    EndNested result := by
  induction opened generalizing stack result with
  | nil =>
    have equal : stack = result := by simpa [pushFrames] using accepted
    simpa [← equal] using nested
  | cons frame rest ih =>
    simp only [pushFrames] at accepted
    split at accepted
    next allowed =>
      exact ih (frame :: stack) result (allowed_push_nested frame stack nested allowed) accepted
    next => cases accepted

def mixedOpenings (frames : List Frame) (event : Nat) : List Frame :=
  frames.filter fun frame => decide (frame.span.start = event)

def mixedStep (frames : List Frame) (event : Nat) (stack : List Frame) :
    Option (List Frame) :=
  pushFrames (mixedOpenings frames event) (popMixed event stack)

theorem openings_project (frames : List Frame) (event : Nat) :
    projectRolls (mixedOpenings frames event) = openings (projectRolls frames) event := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    by_cases starts : frame.span.start = event
    · cases roll : frame.isRoll <;>
        simpa [mixedOpenings, projectRolls, openings, starts, roll] using ih
    · cases roll : frame.isRoll <;>
        simpa [mixedOpenings, projectRolls, openings, starts, roll] using ih

theorem mixed_step_projects (frames stack next : List Frame) (event : Nat)
    (nested : EndNested stack) (accepted : mixedStep frames event stack = some next) :
    projectRolls next = step (projectRolls frames) event (projectRolls stack) := by
  have formed := pushed_frames_result (mixedOpenings frames event)
    (popMixed event stack) next accepted
  rw [formed]
  simp only [projectRolls, List.filter_append, List.map_append,
    List.filter_reverse, List.map_reverse]
  change (projectRolls (mixedOpenings frames event)).reverse ++
    projectRolls (popMixed event stack) = _
  rw [openings_project, mixed_pop_projects stack event nested]
  rfl

theorem mixed_step_nested (frames stack next : List Frame) (event : Nat)
    (nested : EndNested stack) (accepted : mixedStep frames event stack = some next) :
    EndNested next :=
  pushed_frames_nested (mixedOpenings frames event) (popMixed event stack) next
    (pop_mixed_preserves_nested stack event nested) accepted

def buildMixedHeads (frames : List Frame) (event : Nat) :
    Nat → List Frame → Option (List (Option Interval))
  | 0, _ => some []
  | remaining + 1, stack => do
      let next ← mixedStep frames event stack
      let suffix ← buildMixedHeads frames (event + 1) remaining next
      pure ((projectRolls next).head? :: suffix)

/-- The accepted mixed-stack algorithm constructs the same complete roll
head table.  Success is a concrete execution premise, not an index equation. -/
theorem accepted_mixed_heads_eq_roll_heads
    (frames stack : List Frame) (cursor count : Nat) (result : List (Option Interval))
    (nested : EndNested stack)
    (accepted : buildMixedHeads frames cursor count stack = some result) :
    result = buildHeads (projectRolls frames) cursor count (projectRolls stack) := by
  induction count generalizing cursor stack result with
  | zero => simpa [buildMixedHeads, buildHeads] using accepted.symm
  | succ count ih =>
    cases nextResult : mixedStep frames cursor stack with
    | none => simp [buildMixedHeads, nextResult] at accepted
    | some next =>
      cases suffixResult : buildMixedHeads frames (cursor + 1) count next with
      | none => simp [buildMixedHeads, nextResult, suffixResult] at accepted
      | some suffix =>
        have output : (projectRolls next).head? :: suffix = result := by
          simpa [buildMixedHeads, nextResult, suffixResult] using accepted
        have sameProjection := mixed_step_projects frames stack next cursor nested nextResult
        have sameSuffix := ih next (cursor + 1) suffix
          (mixed_step_nested frames stack next cursor nested nextResult) suffixResult
        rw [← output, sameSuffix, sameProjection]
        rfl

/-- The final public model theorem starts from empty mixed state, derives its
nesting invariant, constructs every head, and compares against every roll. -/
theorem accepted_mixed_index_query_eq_scan
    (frames : List Frame) (count event : Nat) (heads : List (Option Interval))
    (positive : positiveIntervals (projectRolls frames))
    (bounded : boundedIntervals count (projectRolls frames))
    (accepted : buildMixedHeads frames 0 count [] = some heads) :
    (if event < count then (heads.getD event none).isNone else true) =
      scanNonrepeating (projectRolls frames) event := by
  have constructed := accepted_mixed_heads_eq_roll_heads frames [] 0 count heads
    (by simp [EndNested]) accepted
  rw [constructed]
  exact indexed_legacy_query_eq_scan (projectRolls frames) count event positive bounded

end Hibana.PositiveEntryRollIndex

#print axioms Hibana.PositiveEntryRollIndex.pop_preserves_future
#print axioms Hibana.PositiveEntryRollIndex.popped_head_presence
#print axioms Hibana.PositiveEntryRollIndex.step_presence
#print axioms Hibana.PositiveEntryRollIndex.step_invariant
#print axioms Hibana.PositiveEntryRollIndex.step_head_presence
#print axioms Hibana.PositiveEntryRollIndex.build_lookup_eq_scan
#print axioms Hibana.PositiveEntryRollIndex.indexed_legacy_query_eq_scan
#print axioms Hibana.PositiveEntryRollIndex.bounded_helper_eq_guarded_scan
#print axioms Hibana.PositiveEntryRollIndex.mixed_pop_projects
#print axioms Hibana.PositiveEntryRollIndex.mixed_step_projects
#print axioms Hibana.PositiveEntryRollIndex.accepted_mixed_heads_eq_roll_heads
#print axioms Hibana.PositiveEntryRollIndex.accepted_mixed_index_query_eq_scan
