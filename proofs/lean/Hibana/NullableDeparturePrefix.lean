import Std

set_option autoImplicit false

namespace Hibana.NullableDeparturePrefix

/-!
The change considered here only raises the lower bound of the departure loop
from `stop` to `max stop target`. This file reconstructs every early return
inside that loop, including arbitrary errors returned by resource cuts.
It does not assume that an omitted iteration succeeds: that fact is proved
from the source constructor's departure tag and the actual ordinal guards.

Read-only source queries are represented by their results at one unchanged
actor-lease snapshot. They may take any values. The representation connection
is that nullable_interval constructs its result with the original departure
argument; this is modeled by constructing the record here as well.
The source-correspondence note lists the remaining Rust/image assumptions.
-/

inductive AdmissionError where
  | invariant
  | otherViewPending
  | other (code : Nat)
  deriving DecidableEq, Repr

abbrev Result := Except AdmissionError Unit

structure NullableInterval where
  first : Nat
  departure : Nat
  returned : Nat
  deriving DecidableEq, Repr

/-- Opaque queries decide whether a certificate exists and supply first/return
bounds. The actual departure field is constructed, not assumed correct. -/
def intervalResult (departure : Nat) (bounds : Option (Nat × Nat))
    (accepted : Bool) : Option NullableInterval :=
  bounds.bind fun bounds =>
    if accepted then some ⟨bounds.1, departure, bounds.2⟩ else none

theorem interval_result_departure (departure : Nat) (bounds : Option (Nat × Nat))
    (accepted : Bool) (interval : NullableInterval)
    (found : intervalResult departure bounds accepted = some interval) :
    interval.departure = departure := by
  cases bounds with
  | none => simp [intervalResult] at found
  | some bounds =>
    cases accepted <;> simp [intervalResult] at found
    cases found
    rfl

/-- Exact ordinal tests from nullable_interval_has_head. The remaining
immutable source-head/separating-route queries are unconstrained. -/
def intervalHasHead (interval : NullableInterval) (head : Nat)
    (sourceHead noSeparatingRoute : Bool) : Bool :=
  decide (interval.first ≤ head) && decide (head < interval.departure)
    && sourceHead && noSeparatingRoute

def returnedIntervalHasHead (departure : Nat) (bounds : Option (Nat × Nat))
    (accepted : Bool) (head : Nat) (sourceHead noSeparatingRoute : Bool) : Bool :=
  (intervalResult departure bounds accepted).any fun interval =>
    intervalHasHead interval head sourceHead noSeparatingRoute

theorem returned_interval_has_head_false (departure head : Nat)
    (bounds : Option (Nat × Nat)) (accepted sourceHead noSeparatingRoute : Bool)
    (after : departure ≤ head) :
    returnedIntervalHasHead departure bounds accepted head sourceHead
      noSeparatingRoute = false := by
  have notBefore : ¬head < departure := by omega
  cases bounds <;> cases accepted <;>
    simp [returnedIntervalHasHead, intervalResult, intervalHasHead, notBefore]

structure DepartureQueries where
  endpointPayload : Bool
  bodyPrecedesDeparture : Bool
  bodyUsesRole : Bool
  knownForeignSender : Bool
  entryOwnerLocal : Option Bool
  intervalBounds : Option (Nat × Nat)
  intervalAccepted : Bool
  sourceHead : Bool
  noSeparatingRoute : Bool
  intervalActive : Bool
  targetUsesResource : Bool
  bodyPrecedesInput : Bool
  restoredRetainedChild : Bool
  partialCut : Result
  fallbackSameRoll : Bool
  fallbackTargetHead : Bool
  fallbackSourcePrecedes : Bool
  fallbackRequiredRoutes : Bool
  pendingReset : Bool
  bodyComplete : Bool
  temporary : Bool
  fullCut : Result

def inside (first stop target : Nat) : Bool :=
  decide (first ≤ target) && decide (target < stop)

/-- The branch after Some(true) entry ownership. Both resource-cut errors are
arbitrary results, so preservation includes their exact first error. -/
def checkedDepartureBody (first stop target departure : Nat)
    (queries : DepartureQueries) : Result := do
  let interval := intervalResult departure queries.intervalBounds queries.intervalAccepted
  if inside first stop target then
    if interval.isSome && queries.intervalActive &&
        (queries.targetUsesResource || queries.bodyPrecedesInput) &&
        !queries.restoredRetainedChild then
      .error .otherViewPending
    else
      .ok ()
  else
    if returnedIntervalHasHead departure queries.intervalBounds queries.intervalAccepted
        target queries.sourceHead queries.noSeparatingRoute then
      queries.partialCut
    else
      .ok ()
    if interval.isNone && decide (target < departure) &&
        queries.fallbackSameRoll && queries.fallbackTargetHead &&
        queries.fallbackSourcePrecedes && queries.fallbackRequiredRoutes &&
        (queries.pendingReset || !queries.bodyComplete) then
      .error .otherViewPending
    else
      .ok ()
    if target = departure then
      if queries.temporary && interval.isNone && !queries.bodyComplete then
        .error .otherViewPending
      else
        queries.fullCut
    else
      .ok ()

/-- Every continue/return in nullable.rs's departure loop, in source order. -/
def checkDeparture (first stop target departure : Nat)
    (queries : DepartureQueries) : Result :=
  if !queries.endpointPayload then .ok ()
  else if !(queries.bodyPrecedesDeparture && queries.bodyUsesRole) then .ok ()
  else if queries.knownForeignSender then .ok ()
  else
    match queries.entryOwnerLocal with
    | some false => .ok ()
    | none => if target = departure then .error .invariant else .ok ()
    | some true => checkedDepartureBody first stop target departure queries

theorem prefix_not_inside (first stop target departure : Nat)
    (inRange : stop ≤ departure) (beforeTarget : departure < target) :
    inside first stop target = false := by
  have notInside : ¬target < stop := by omega
  simp [inside, notInside]

theorem checked_departure_body_prefix (first stop target departure : Nat)
    (queries : DepartureQueries) (inRange : stop ≤ departure)
    (beforeTarget : departure < target) :
    checkedDepartureBody first stop target departure queries = .ok () := by
  have noHead := returned_interval_has_head_false departure target
    queries.intervalBounds queries.intervalAccepted queries.sourceHead
    queries.noSeparatingRoute (Nat.le_of_lt beforeTarget)
  have notInside := prefix_not_inside first stop target departure inRange beforeTarget
  have notEarlier : ¬target < departure := by omega
  have notSame : target ≠ departure := by omega
  simp [checkedDepartureBody, notInside, noHead, notEarlier, notSame]
  rfl

/-- No invariant or pending/resource-cut error can occur at an omitted
departure, regardless of every actual query result at this snapshot. -/
theorem departure_prefix_is_continue (first stop target departure : Nat)
    (queries : DepartureQueries) (inRange : stop ≤ departure)
    (beforeTarget : departure < target) :
    checkDeparture first stop target departure queries = .ok () := by
  have noBody := checked_departure_body_prefix first stop target departure queries inRange beforeTarget
  have notSame : target ≠ departure := by omega
  cases owner : queries.entryOwnerLocal with
  | none => simp [checkDeparture, owner, notSame]
  | some isLocal =>
    cases isLocal <;> simp [checkDeparture, owner, noBody]

/-- An ascending Rust range evaluated left-to-right, stopping at its first
error. `count` is the nonnegative range length. -/
def scanRange (check : Nat → Result) : Nat → Nat → Result
  | _, 0 => .ok ()
  | start, count + 1 =>
    match check start with
    | .error error => .error error
    | .ok () => scanRange check (start + 1) count

theorem scan_range_raise_start (check : Nat → Result) (floor target : Nat)
    (prefixContinues : ∀ departure, floor ≤ departure → departure < target →
      check departure = .ok ()) (count start : Nat) (inRange : floor ≤ start) :
    scanRange check start count =
      scanRange check (max start target) (start + count - max start target) := by
  induction count generalizing start with
  | zero =>
    have empty : start - max start target = 0 := by omega
    simp [scanRange, empty]
  | succ count ih =>
    by_cases before : start < target
    · have continues := prefixContinues start inRange before
      have maxHere : max start target = target := by omega
      have maxNext : max (start + 1) target = target := by omega
      have sameEnd : start + (count + 1) - target =
          start + 1 + count - target := by omega
      rw [scanRange, continues]
      simpa [maxHere, maxNext, sameEnd] using ih (start + 1) (by omega)
    · have maxHere : max start target = start := by omega
      have length : start + (count + 1) - start = count + 1 := by omega
      simp only [maxHere, length]

/-- The exact proposed Rust range replacement. Errors are equal, rather
than merely agreeing on whether the complete check succeeds. -/
theorem departure_ranges_equal (first stop target atomCount : Nat)
    (queries : Nat → DepartureQueries) (validStop : stop ≤ atomCount) :
    scanRange (fun departure => checkDeparture first stop target departure (queries departure))
      stop (atomCount - stop) =
    scanRange (fun departure => checkDeparture first stop target departure (queries departure))
      (max stop target) (atomCount - max stop target) := by
  have h := scan_range_raise_start
    (fun departure => checkDeparture first stop target departure (queries departure))
    stop target (fun departure inRange beforeTarget =>
      departure_prefix_is_continue first stop target departure (queries departure) inRange beforeTarget)
    (atomCount - stop) stop (Nat.le_refl stop)
  have endpoint : stop + (atomCount - stop) = atomCount := by omega
  simpa only [endpoint] using h

structure BodyQueries where
  first : Nat
  stop : Nat
  nullable : Bool
  sourcePrecedesTarget : Bool
  retainedOutgoing : Result
  terminalEvent : Result
  departure : Nat → DepartureQueries

def bodyPrecedes (body : BodyQueries) (target atomCount : Nat) : Bool :=
  decide (body.first < body.stop) && decide (body.stop ≤ target) &&
    decide (target < atomCount) && body.sourcePrecedesTarget

def checkBody (optimized : Bool) (target atomCount : Nat)
    (body : BodyQueries) : Result := do
  if !body.nullable then .ok ()
  else
    let continuation := bodyPrecedes body target atomCount
    if !(inside body.first body.stop target || continuation) then .ok ()
    else
      if continuation then body.retainedOutgoing else .ok ()
      body.terminalEvent
      let start := if optimized then max body.stop target else body.stop
      scanRange
        (fun departure => checkDeparture body.first body.stop target departure (body.departure departure))
        start (atomCount - start)

theorem check_body_equal (target atomCount : Nat) (body : BodyQueries)
    (validStop : body.stop ≤ atomCount) :
    checkBody false target atomCount body = checkBody true target atomCount body := by
  have equalRanges := departure_ranges_equal body.first body.stop target atomCount body.departure validStop
  simp only [checkBody, Bool.false_eq_true, ↓reduceIte]
  rw [equalRanges]

/-- Non-roll markers are None. Roll markers retain their original ordering. -/
def scanBodies (optimized : Bool) (target atomCount : Nat) : List (Option BodyQueries) → Result
  | [] => .ok ()
  | none :: bodies => scanBodies optimized target atomCount bodies
  | some body :: bodies => do
    checkBody optimized target atomCount body
    scanBodies optimized target atomCount bodies

theorem scan_bodies_equal (target atomCount : Nat) (bodies : List (Option BodyQueries))
    (validStops : ∀ body, some body ∈ bodies → body.stop ≤ atomCount) :
    scanBodies false target atomCount bodies = scanBodies true target atomCount bodies := by
  induction bodies with
  | nil => rfl
  | cons head tail ih =>
    have validTail : ∀ body, some body ∈ tail → body.stop ≤ atomCount := by
      intro body present
      exact validStops body (List.mem_cons_of_mem head present)
    cases head with
    | none => simpa [scanBodies] using ih validTail
    | some body =>
      have validHead := validStops body (by simp)
      simp only [scanBodies]
      rw [check_body_equal target atomCount body validHead, ih validTail]

def preflight (optimized hasNullable : Bool) (event : Option Nat) (atomCount : Nat)
    (bodies : List (Option BodyQueries)) : Result :=
  match event with
  | none => .ok ()
  | some target => if hasNullable then scanBodies optimized target atomCount bodies else .ok ()

/-- Full preflight return equality: no-event/nullable early exits, untouched
outer cuts, marker order, first errors, and the narrowed departure ranges. -/
theorem preflight_equal (hasNullable : Bool) (event : Option Nat) (atomCount : Nat)
    (bodies : List (Option BodyQueries))
    (validStops : ∀ body, some body ∈ bodies → body.stop ≤ atomCount) :
    preflight false hasNullable event atomCount bodies =
      preflight true hasNullable event atomCount bodies := by
  cases event with
  | none => rfl
  | some target =>
    simp only [preflight]
    rw [scan_bodies_equal target atomCount bodies validStops]

#print axioms interval_result_departure
#print axioms returned_interval_has_head_false
#print axioms prefix_not_inside
#print axioms checked_departure_body_prefix
#print axioms departure_prefix_is_continue
#print axioms scan_range_raise_start
#print axioms departure_ranges_equal
#print axioms check_body_equal
#print axioms scan_bodies_equal
#print axioms preflight_equal

end Hibana.NullableDeparturePrefix
