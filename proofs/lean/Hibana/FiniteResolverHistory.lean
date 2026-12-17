import Hibana.NullableOccurrenceOnce
import Hibana.CoownedControllerHeads

set_option autoImplicit false

namespace Hibana.FiniteResolverHistory
open EndpointDelegation NullableExpansion NullableExpansionAdapter
open NullablePredecessors NullableOccurrenceOnce

/-!
A necessary negative condition for an actual finite source route. It is not
callback authority, an operation grant, or a replacement execution checker.

The deliberately conservative scan declines every original roll overlapping
any part of the route, including positive rolls and rolls inside either arm.
Consequently the route's original rows retain their actual empty enclosing
context in every source derivation. The source ancestry below derives the
route address and arm; a shared route invocation is not a premise.

Record filtering is asymmetric: a positive result 0/1 may be contradicted by
an earlier genuine commit of the same producer, session and physical actor.
An earlier poll or callback supplies no committed knowledge. Cross-producer
arrival order is never used. Original source/capture/shape validation runs
before this optional negative condition.
-/

structure Route where
  site : Address
  start : Nat
  resolver : Option Nat
  left : Source
  right : Source
  deriving Repr, DecidableEq

def Route.split (route : Route) : Nat := route.start + route.left.eventCount

def Route.stop (route : Route) : Nat := route.split + route.right.eventCount

def Route.arm (route : Route) (origin : Nat) : RouteArm :=
  if origin < route.split then .left else .right

def Route.inside (route : Route) (origin : Nat) : Prop :=
  route.start ≤ origin ∧ origin < route.stop

def Route.sourceSite (route : Route) : CoownedController.RouteSite :=
  { start := route.start, resolver := route.resolver,
    left := route.left, right := route.right }

def sourceRoutes : Source → Address → Nat → List Route
  | .send _, _, _ => []
  | .seq left right, site, start
  | .par left right, site, start =>
      sourceRoutes left (0 :: site) start ++
        sourceRoutes right (1 :: site) (start + left.eventCount)
  | .route resolver left right, site, start =>
      ⟨site, start, resolver, left, right⟩ ::
        (sourceRoutes left (0 :: site) start ++
          sourceRoutes right (1 :: site) (start + left.eventCount))
  | .roll body, site, start => sourceRoutes body (2 :: site) start

private theorem route_catalogue_forgets_only_addresses
    (source : Source) (site : Address) (start : Nat) :
    (sourceRoutes source site start).map Route.sourceSite =
      CoownedController.routeSites source start := by
  induction source generalizing site start with
  | send => rfl
  | seq left right ihl ihr | par left right ihl ihr =>
      simp [sourceRoutes, CoownedController.routeSites, ihl, ihr]
  | route resolver left right ihl ihr =>
      simp [sourceRoutes, CoownedController.routeSites, Route.sourceSite, ihl, ihr]
  | roll body ih => exact ih _ _

/-- The supplied scope is located by the existing actual-source lookup,
including its exact source interval, before an address can be used. -/
theorem a_checked_scope_has_an_actual_route_address
    {choreo : Choreo} {scope : Nat} {site : CoownedController.RouteSite}
    (found : CoownedController.sourceRouteSite? choreo scope = some site) :
    ∃ source ranges route,
      choreo.ownershipSource? = some source ∧
      routeArmRanges? (canonicalProgramSource choreo).markers scope = some ranges ∧
      route ∈ sourceRoutes source [] 0 ∧ route.sourceSite = site ∧
      site.ranges = ranges := by
  obtain ⟨source, ranges, sourceAt, rangesAt, member, equal⟩ :=
    CoownedController.a_scope_lookup_binds_the_full_source_and_exact_ranges found
  rw [← route_catalogue_forgets_only_addresses source [] 0] at member
  obtain ⟨route, member, same⟩ := List.mem_map.mp member
  exact ⟨source, ranges, route, sourceAt, rangesAt, member, same, equal⟩

private theorem route_catalogue_bounds
    (source : Source) (site : Address) (start : Nat) (route : Route)
    (member : route ∈ sourceRoutes source site start) :
    start ≤ route.start ∧ route.stop ≤ start + source.eventCount := by
  induction source generalizing site start with
  | send => simp [sourceRoutes] at member
  | seq left right ihl ihr | par left right ihl ihr =>
      rcases List.mem_append.mp member with first | second
      · have bounds := ihl _ _ first
        simp only [Source.eventCount]
        exact ⟨bounds.1, Nat.le_trans bounds.2
          (Nat.add_le_add_left (Nat.le_add_right left.eventCount right.eventCount) start)⟩
      · have bounds := ihr _ _ second
        simp only [Source.eventCount]
        refine ⟨Nat.le_trans (Nat.le_add_right start left.eventCount) bounds.1, ?_⟩
        simpa only [Nat.add_assoc] using bounds.2
  | route resolver left right ihl ihr =>
      rcases List.mem_cons.mp member with same | child
      · subst route
        simp [Route.stop, Route.split, Source.eventCount, Nat.add_assoc]
      · rcases List.mem_append.mp child with first | second
        · have bounds := ihl _ _ first
          simp only [Source.eventCount]
          exact ⟨bounds.1, Nat.le_trans bounds.2
            (Nat.add_le_add_left (Nat.le_add_right left.eventCount right.eventCount) start)⟩
        · have bounds := ihr _ _ second
          simp only [Source.eventCount]
          refine ⟨Nat.le_trans (Nat.le_add_right start left.eventCount) bounds.1, ?_⟩
          simpa only [Nat.add_assoc] using bounds.2
  | roll body ih => exact ih _ _ member

/-- Literal ancestor route constructors and their original source-arm side.
The event bound comes from the checked selected occurrence, not this query. -/
def ancestorRoutes : Source → Address → Nat → Nat → List (Address × RouteArm)
  | .send _, _, _, _ => []
  | .seq left right, site, start, event
  | .par left right, site, start, event =>
      if event < start + left.eventCount then ancestorRoutes left (0 :: site) start event
      else ancestorRoutes right (1 :: site) (start + left.eventCount) event
  | .route _ left right, site, start, event =>
      if event < start + left.eventCount then
        (site, .left) :: ancestorRoutes left (0 :: site) start event
      else (site, .right) :: ancestorRoutes right (1 :: site) (start + left.eventCount) event
  | .roll body, site, start, event => ancestorRoutes body (2 :: site) start event

private theorem inside_an_actual_route_has_that_ancestor
    (source : Source) (site : Address) (start : Nat) (route : Route) (event : Nat)
    (member : route ∈ sourceRoutes source site start)
    (inside : route.inside event) :
    (route.site, route.arm event) ∈ ancestorRoutes source site start event := by
  induction source generalizing site start with
  | send => simp [sourceRoutes] at member
  | seq left right ihl ihr | par left right ihl ihr =>
      rcases List.mem_append.mp member with first | second
      · have bounds := route_catalogue_bounds left _ _ route first
        have lower : event < start + left.eventCount := Nat.lt_of_lt_of_le inside.2 bounds.2
        simpa only [ancestorRoutes, if_pos lower] using ihl _ _ first
      · have bounds := route_catalogue_bounds right _ _ route second
        have upper : ¬ event < start + left.eventCount :=
          Nat.not_lt_of_ge (Nat.le_trans bounds.1 inside.1)
        simpa only [ancestorRoutes, if_neg upper] using ihr _ _ second
  | route resolver left right ihl ihr =>
      rcases List.mem_cons.mp member with same | child
      · subst route
        by_cases lower : event < start + left.eventCount
        · simp [ancestorRoutes, Route.arm, Route.split, lower]
        · simp [ancestorRoutes, Route.arm, Route.split, lower]
      · rcases List.mem_append.mp child with first | second
        · have bounds := route_catalogue_bounds left _ _ route first
          have lower : event < start + left.eventCount := Nat.lt_of_lt_of_le inside.2 bounds.2
          simp only [ancestorRoutes, if_pos lower]
          exact List.mem_cons_of_mem _ (ihl _ _ first)
        · have bounds := route_catalogue_bounds right _ _ route second
          have upper : ¬ event < start + left.eventCount :=
            Nat.not_lt_of_ge (Nat.le_trans bounds.1 inside.1)
          simp only [ancestorRoutes, if_neg upper]
          exact List.mem_cons_of_mem _ (ihr _ _ second)
  | roll body ih => exact ih _ _ member

def overlaps (route : Route) (roll : StaticRoll) : Bool :=
  decide (roll.origin < route.stop ∧ route.start < roll.origin + roll.body.eventCount)

def noRollOverlap (source : Source) (site : Address) (start : Nat) (route : Route) : Bool :=
  !(sourceRolls source site start).any (overlaps route)

/-- This is the actual all-original-roll scan. It deliberately declines a
nested arm roll as well as an enclosing positive or nullable roll. -/
theorem the_overlap_scan_excludes_every_enclosing_visit
    (source : Source) (site : Address) (start : Nat) (route : Route) (event : Nat)
    (checked : noRollOverlap source site start route = true)
    (inside : route.inside event) :
    OutsideAllRolls source site start event := by
  intro roll member
  cases included : NullablePredecessors.contains roll event with
  | false => rfl
  | true =>
      have bounds := of_decide_eq_true included
      have intersect : overlaps route roll = true := by
        apply decide_eq_true
        exact ⟨Nat.lt_of_le_of_lt bounds.1 inside.2,
          Nat.lt_of_le_of_lt inside.1 bounds.2⟩
      have any : (sourceRolls source site start).any (overlaps route) = true :=
        List.any_eq_true.mpr ⟨roll, member, intersect⟩
      simp only [noRollOverlap, any, Bool.not_true, Bool.false_eq_true] at checked

private theorem a_selected_occurrence_follows_original_ancestors
    {nullable : Address → Bool} {source : Source} {site : Address}
    {context : List Stamp} {start : Nat} {tree : Padded}
    (derived : Derives nullable source site context start tree)
    (choices : Choices) (occurrence : Occurrence)
    (present : occurrence ∈ (tree.erase choices).occurrences)
    (outside : OutsideAllRolls source site start occurrence.origin) :
    ∀ requirement ∈ ancestorRoutes source site start occurrence.origin,
      choices ⟨requirement.1, context⟩ = requirement.2 := by
  induction derived with
  | send message site context start =>
      intro requirement member
      simp [ancestorRoutes] at member
  | @seq left right site context start first second a b ihl ihr
  | @par left right site context start first second a b ihl ihr =>
      rcases List.mem_append.mp present with inLeft | inRight
      · have bounds := a_derived_occurrence_has_its_original_source_bounds a choices occurrence inLeft
        have inner : OutsideAllRolls left (0 :: site) start occurrence.origin :=
          fun roll member => outside roll (List.mem_append_left _ member)
        simpa only [ancestorRoutes, if_pos bounds.2] using ihl inLeft inner
      · have bounds := a_derived_occurrence_has_its_original_source_bounds b choices occurrence inRight
        have lower := Nat.not_lt_of_ge bounds.1
        have inner : OutsideAllRolls right (1 :: site) (start + left.eventCount) occurrence.origin :=
          fun roll member => outside roll (List.mem_append_right _ member)
        simpa only [ancestorRoutes, if_neg lower] using ihr inRight inner
  | @route resolver left right site context start first second a b ihl ihr =>
      cases chosen : choices ⟨site, context⟩ with
      | left =>
          have inLeft : occurrence ∈ (first.erase choices).occurrences := by
            simpa only [Padded.erase, chosen] using present
          have bounds := a_derived_occurrence_has_its_original_source_bounds a choices occurrence inLeft
          have inner : OutsideAllRolls left (0 :: site) start occurrence.origin :=
            fun roll member => outside roll (List.mem_append_left _ member)
          intro requirement member
          simp only [ancestorRoutes, if_pos bounds.2] at member
          rcases List.mem_cons.mp member with same | deeper
          · subst requirement
            exact chosen
          · exact ihl inLeft inner requirement deeper
      | right =>
          have inRight : occurrence ∈ (second.erase choices).occurrences := by
            simpa only [Padded.erase, chosen] using present
          have bounds := a_derived_occurrence_has_its_original_source_bounds b choices occurrence inRight
          have lower := Nat.not_lt_of_ge bounds.1
          have inner : OutsideAllRolls right (1 :: site) (start + left.eventCount) occurrence.origin :=
            fun roll member => outside roll (List.mem_append_right _ member)
          intro requirement member
          simp only [ancestorRoutes, if_neg lower] at member
          rcases List.mem_cons.mp member with same | deeper
          · subst requirement
            exact chosen
          · exact ihr inRight inner requirement deeper
  | zero allowed => simp [Padded.erase, Expansion.occurrences] at present
  | @once body site context start expanded inner ih =>
      have bounds := a_derived_occurrence_has_its_original_source_bounds inner choices occurrence present
      have excluded := outside ⟨site, body, start⟩ List.mem_cons_self
      have included : NullablePredecessors.contains ⟨site, body, start⟩ occurrence.origin = true :=
        decide_eq_true bounds
      rw [included] at excluded
      contradiction
  | @more body site context start earlier next prior inner ihl ihr =>
      have bounds := a_derived_occurrence_has_its_original_source_bounds
        (Derives.more prior inner) choices occurrence present
      have excluded := outside ⟨site, body, start⟩ List.mem_cons_self
      have included : NullablePredecessors.contains ⟨site, body, start⟩ occurrence.origin = true :=
        decide_eq_true bounds
      rw [included] at excluded
      contradiction

/-- The actual source address, empty context and arm are all derived. In
particular this is not a premise equating two independently supplied visits. -/
theorem a_selected_finite_route_row_has_its_exact_invocation_and_arm
    {nullable : Address → Bool} {source : Source} {tree : Padded}
    (derived : Derives nullable source [] [] 0 tree)
    (choices : Choices) (occurrence : Occurrence)
    (present : occurrence ∈ (tree.erase choices).occurrences)
    (route : Route) (actual : route ∈ sourceRoutes source [] 0)
    (checked : noRollOverlap source [] 0 route = true)
    (inside : route.inside occurrence.origin) :
    occurrence.identity.enclosing = [] ∧
      choices ⟨route.site, []⟩ = route.arm occurrence.origin := by
  have outside := the_overlap_scan_excludes_every_enclosing_visit
    source [] 0 route occurrence.origin checked inside
  have identity := a_nonrepeating_original_event_keeps_the_exact_full_instance
    derived choices occurrence present outside
  refine ⟨congrArg Instance.enclosing identity, ?_⟩
  exact a_selected_occurrence_follows_original_ancestors derived choices occurrence present
    outside (route.site, route.arm occurrence.origin)
    (inside_an_actual_route_has_that_ancestor source [] 0 route occurrence.origin actual inside)

/-- One prospective source selection cannot retain an actual earlier commit
in one arm and add an opposite query occurrence of this same finite route. -/
theorem opposite_finite_arm_queries_cannot_preserve_a_real_commit
    {nullable : Address → Bool} {source : Source} {tree : Padded}
    (derived : Derives nullable source [] [] 0 tree)
    (choices : Choices) (prior query : Occurrence)
    (priorKept : prior ∈ (tree.erase choices).occurrences)
    (queryKept : query ∈ (tree.erase choices).occurrences)
    (route : Route) (actual : route ∈ sourceRoutes source [] 0)
    (checked : noRollOverlap source [] 0 route = true)
    (priorInside : route.inside prior.origin) (queryInside : route.inside query.origin)
    (opposite : route.arm prior.origin ≠ route.arm query.origin) : False := by
  have first := a_selected_finite_route_row_has_its_exact_invocation_and_arm
    derived choices prior priorKept route actual checked priorInside
  have second := a_selected_finite_route_row_has_its_exact_invocation_and_arm
    derived choices query queryKept route actual checked queryInside
  exact opposite (first.2.symm.trans second.2)

structure Observation where
  producer : Nat
  ordinal : Nat
  session : Nat
  actor : Nat
  kind : Nat
  origin : Nat
  scope : Nat
  result : Nat
  deriving Repr, DecidableEq

def GenuineCommit (row : Observation) : Prop :=
  row.kind = 514 ∨ row.kind = 515 ∨ row.kind = 516

def PositiveAudit (row : Observation) : Prop :=
  row.kind = 1031 ∧ (row.result = 0 ∨ row.result = 1)

def outcomeArm (result : Nat) : RouteArm :=
  if result = 0 then .left else .right

/-- Bounded raw fields read by the same-producer prefilter. The low argument
field is an original event for a commit and the resolver ID for an audit. -/
def PairConflict (route : Route) (scope resolver session : Nat)
    (prior current : Observation) : Prop :=
  GenuineCommit prior ∧ PositiveAudit current ∧
    current.scope = scope ∧ current.origin = resolver ∧ route.resolver = some resolver ∧
    prior.producer = current.producer ∧ prior.ordinal < current.ordinal ∧
    prior.session = session ∧ current.session = session ∧ prior.actor = current.actor ∧
    route.inside prior.origin ∧ route.arm prior.origin ≠ outcomeArm current.result

instance (route : Route) (scope resolver session : Nat) (prior current : Observation) :
    Decidable (PairConflict route scope resolver session prior current) := by
  unfold PairConflict GenuineCommit PositiveAudit Route.inside
  infer_instance

def pairConflict (route : Route) (scope resolver session : Nat)
    (prior current : Observation) : Bool :=
  decide (PairConflict route scope resolver session prior current)

def earlyConflict (source : Source) (route : Route) (scope resolver session : Nat)
    (singlePass : Bool) (records : List Observation) : Bool :=
  singlePass && noRollOverlap source [] 0 route &&
    records.any (fun current => records.any (fun prior =>
      pairConflict route scope resolver session prior current))

/-- A trigger names actual input records and cannot use a poll or an earlier
callback as committed knowledge. Producer/session/actor restrictions remain. -/
theorem every_trigger_has_an_actual_opposite_commit_and_positive_audit
    (source : Source) (route : Route) (scope resolver session : Nat)
    (singlePass : Bool) (records : List Observation)
    (trigger : earlyConflict source route scope resolver session singlePass records = true) :
    singlePass = true ∧ noRollOverlap source [] 0 route = true ∧
      ∃ current ∈ records, ∃ prior ∈ records,
        PairConflict route scope resolver session prior current := by
  have fields := Bool.and_eq_true_iff.mp trigger
  have first := Bool.and_eq_true_iff.mp fields.1
  obtain ⟨current, currentAt, priorAt⟩ := List.any_eq_true.mp fields.2
  obtain ⟨prior, priorAt, matched⟩ := List.any_eq_true.mp priorAt
  exact ⟨first.1, first.2, current, currentAt, prior, priorAt, of_decide_eq_true matched⟩

/-- The actual adjacent-rank condition of the complete custody checker.
The native walk fills each rank once and checks the preceding ordinal before
storing the current rank. Its final table therefore satisfies this scan. The
table/record roundtrip below is explicit; no arrival clock is substituted. -/
def rankCheck (count : Nat) (rank : Nat → Nat) : Bool :=
  (List.range count).all (fun ordinal =>
    if ordinal = 0 then true else decide (rank (ordinal - 1) < rank ordinal))

private theorem checked_rank_has_its_earlier_neighbor
    (count : Nat) (rank : Nat → Nat) (checked : rankCheck count rank = true)
    (last : Nat) (bounded : last < count) (positive : 0 < last) :
    rank (last - 1) < rank last := by
  have field := List.all_eq_true.mp checked last (List.mem_range.mpr bounded)
  rw [if_neg (Nat.ne_of_gt positive)] at field
  exact of_decide_eq_true field

private theorem checked_ranks_strict
    (count : Nat) (rank : Nat → Nat) (checked : rankCheck count rank = true)
    (first last : Nat) (bounded : last < count) (earlier : first < last) :
    rank first < rank last := by
  induction last generalizing first with
  | zero => exact False.elim (Nat.not_lt_zero _ earlier)
  | succ last ih =>
      have adjacent : rank last < rank (last + 1) := by
        simpa only [Nat.add_sub_cancel] using
          checked_rank_has_its_earlier_neighbor count rank checked (last + 1)
            bounded (Nat.zero_lt_succ last)
      by_cases same : first = last
      · subst first
        exact adjacent
      · have before : first < last := by omega
        exact Nat.lt_trans (ih first (Nat.lt_trans (Nat.lt_succ_self last) bounded) before) adjacent

/-- The stored rank/record roundtrip and the actual adjacent-rank checks
force an earlier same-producer record into the current global prefix, even
when other producers have been interleaved arbitrarily. -/
theorem a_same_producer_earlier_record_is_in_the_checked_prefix
    {α : Type} (observe : α → Observation) (before after : List α) (prior current : α)
    (count : Nat → Nat) (rank : Nat → Nat → Nat)
    (checked : rankCheck (count (observe current).producer)
      (rank (observe current).producer) = true)
    (bounded : (observe current).ordinal < count (observe current).producer)
    (priorRoundtrip : (before ++ current :: after)[rank (observe prior).producer (observe prior).ordinal]?
      = some prior)
    (currentRank : rank (observe current).producer (observe current).ordinal = before.length)
    (sameProducer : (observe prior).producer = (observe current).producer)
    (earlier : (observe prior).ordinal < (observe current).ordinal) : prior ∈ before := by
  have strict := checked_ranks_strict (count (observe current).producer)
    (rank (observe current).producer) checked (observe prior).ordinal
    (observe current).ordinal bounded earlier
  have prefixBound : rank (observe prior).producer (observe prior).ordinal < before.length := by
    simpa only [sameProducer, currentRank] using strict
  have atTake : ((before ++ current :: after).take before.length)[rank (observe prior).producer
      (observe prior).ordinal]? = some prior := by
    rw [List.getElem?_take_of_lt prefixBound]
    exact priorRoundtrip
  have member := List.mem_of_getElem? atTake
  simpa using member

structure Attributed where
  observation : Observation
  occurrence : Occurrence
  deriving Repr, DecidableEq

/-- Necessary original-source correspondence of a successful selection/query.
No readiness, common invocation or successful checker result is assumed. -/
def OriginalOccurrence (source : Source) (occurrence : Occurrence) : Prop :=
  ∃ nullable tree choices,
    Derives nullable source [] [] 0 tree ∧
      occurrence ∈ (tree.erase choices).occurrences

def invocation (route : Route) (occurrence : Occurrence) : Instance :=
  ⟨route.site, occurrence.identity.enclosing⟩

private theorem finite_occurrences_share_the_actual_route_invocation
    (source : Source) (route : Route)
    (actual : route ∈ sourceRoutes source [] 0)
    (checked : noRollOverlap source [] 0 route = true)
    (prior current : Occurrence)
    (priorSource : OriginalOccurrence source prior)
    (currentSource : OriginalOccurrence source current)
    (priorInside : route.inside prior.origin)
    (currentInside : route.inside current.origin) :
    invocation route prior = invocation route current := by
  obtain ⟨priorNullable, priorTree, priorChoices, priorDerived, priorAt⟩ := priorSource
  obtain ⟨currentNullable, currentTree, currentChoices, currentDerived, currentAt⟩ := currentSource
  have first := a_selected_finite_route_row_has_its_exact_invocation_and_arm
    priorDerived priorChoices prior priorAt route actual checked priorInside
  have second := a_selected_finite_route_row_has_its_exact_invocation_and_arm
    currentDerived currentChoices current currentAt route actual checked currentInside
  simp only [invocation, first.1, second.1]

/-- A sufficient previous-commit model clause after actual source/route
attribution. This is not equality with the whole native resolver_agrees
function: its numeric route-index spans are a representation boundary. -/
def ExistingConflict (route : Route) (prior current : Attributed) : Prop :=
  GenuineCommit prior.observation ∧
    prior.observation.session = current.observation.session ∧
    prior.observation.actor = current.observation.actor ∧
    route.inside prior.occurrence.origin ∧ route.inside current.occurrence.origin ∧
    invocation route prior.occurrence = invocation route current.occurrence ∧
    route.arm prior.occurrence.origin ≠ route.arm current.occurrence.origin

instance (route : Route) (prior current : Attributed) :
    Decidable (ExistingConflict route prior current) := by
  unfold ExistingConflict GenuineCommit Route.inside
  infer_instance

def resolverAgrees (route : Route) (earlierRows : List Attributed) (current : Attributed) : Bool :=
  !earlierRows.any (fun prior => decide (ExistingConflict route prior current))

/-- Original source ancestry and the actual checked rank table turn this raw
pair into the old refusal condition, for every possible full attribution. -/
theorem the_source_grounded_pair_is_rejected_by_the_existing_prefix_check
    (source : Source) (route : Route) (scope resolver session : Nat)
    (actual : route ∈ sourceRoutes source [] 0)
    (noRoll : noRollOverlap source [] 0 route = true)
    (before after : List Attributed) (prior current : Attributed)
    (count : Nat → Nat) (rank : Nat → Nat → Nat)
    (ordered : rankCheck (count current.observation.producer)
      (rank current.observation.producer) = true)
    (bounded : current.observation.ordinal < count current.observation.producer)
    (priorRoundtrip : (before ++ current :: after)[rank prior.observation.producer
      prior.observation.ordinal]? = some prior)
    (currentRank : rank current.observation.producer current.observation.ordinal = before.length)
    (pair : pairConflict route scope resolver session prior.observation current.observation = true)
    (priorSource : OriginalOccurrence source prior.occurrence)
    (currentSource : OriginalOccurrence source current.occurrence)
    (priorOrigin : prior.observation.origin = prior.occurrence.origin)
    (currentInside : route.inside current.occurrence.origin)
    (currentArm : outcomeArm current.observation.result = route.arm current.occurrence.origin) :
    resolverAgrees route before current = false := by
  have fields : PairConflict route scope resolver session prior.observation current.observation :=
    of_decide_eq_true pair
  rcases fields with ⟨committed, positive, scopeAt, resolverAt, sourceResolver,
    sameProducer, earlier, priorSession, currentSession, sameActor, priorInside, opposite⟩
  have priorAt := a_same_producer_earlier_record_is_in_the_checked_prefix
    Attributed.observation before after prior current count rank ordered bounded
      priorRoundtrip currentRank sameProducer earlier
  have inside : route.inside prior.occurrence.origin := priorOrigin ▸ priorInside
  have same := finite_occurrences_share_the_actual_route_invocation source route actual noRoll
    prior.occurrence current.occurrence priorSource currentSource inside currentInside
  have different : route.arm prior.occurrence.origin ≠ route.arm current.occurrence.origin := by
    intro equal
    apply opposite
    rw [priorOrigin, currentArm]
    exact equal
  have conflict : ExistingConflict route prior current :=
    ⟨committed, priorSession.trans currentSession.symm, sameActor, inside, currentInside, same, different⟩
  have found : before.any (fun previous => decide (ExistingConflict route previous current)) = true :=
    List.any_eq_true.mpr ⟨prior, priorAt, decide_eq_true conflict⟩
  simp only [resolverAgrees, found, Bool.not_true]

/-- Any successful prospective query must keep the genuine committed prefix
and select its attributed query occurrence in an original-source derivation.
The raw opposite-arm pair contradicts those necessary membership clauses.
This result assumes no Ready outcome and uses no equality of numeric native
route-index spans. A callback alone never supplies either membership. -/
theorem an_actual_raw_conflict_precludes_every_prefix_preserving_prospective_selection
    {nullable : Address → Bool} {source : Source} {tree : Padded}
    (derived : Derives nullable source [] [] 0 tree) (choices : Choices)
    (route : Route) (scope resolver session : Nat)
    (actual : route ∈ sourceRoutes source [] 0)
    (noRoll : noRollOverlap source [] 0 route = true)
    (before after : List Attributed) (prior current : Attributed)
    (count : Nat → Nat) (rank : Nat → Nat → Nat)
    (ordered : rankCheck (count current.observation.producer)
      (rank current.observation.producer) = true)
    (bounded : current.observation.ordinal < count current.observation.producer)
    (priorRoundtrip : (before ++ current :: after)[rank prior.observation.producer
      prior.observation.ordinal]? = some prior)
    (currentRank : rank current.observation.producer current.observation.ordinal = before.length)
    (pair : pairConflict route scope resolver session prior.observation current.observation = true)
    (priorOrigin : prior.observation.origin = prior.occurrence.origin)
    (currentInside : route.inside current.occurrence.origin)
    (currentArm : outcomeArm current.observation.result = route.arm current.occurrence.origin)
    (preservesCommits : ∀ row ∈ before, GenuineCommit row.observation →
      row.occurrence ∈ (tree.erase choices).occurrences)
    (querySelected : current.occurrence ∈ (tree.erase choices).occurrences) : False := by
  have fields : PairConflict route scope resolver session prior.observation current.observation :=
    of_decide_eq_true pair
  rcases fields with ⟨committed, positive, scopeAt, resolverAt, sourceResolver,
    sameProducer, earlier, priorSession, currentSession, sameActor, priorInside, opposite⟩
  have priorAt := a_same_producer_earlier_record_is_in_the_checked_prefix
    Attributed.observation before after prior current count rank ordered bounded
      priorRoundtrip currentRank sameProducer earlier
  have inside : route.inside prior.occurrence.origin := priorOrigin ▸ priorInside
  have different : route.arm prior.occurrence.origin ≠ route.arm current.occurrence.origin := by
    intro equal
    apply opposite
    rw [priorOrigin, currentArm]
    exact equal
  exact opposite_finite_arm_queries_cannot_preserve_a_real_commit
    derived choices prior.occurrence current.occurrence
    (preservesCommits prior priorAt committed) querySelected
    route actual noRoll inside currentInside different

/-- The original prechecks run first. A semantic miss contains no Audit;
identity with an unexecuted later resource error is not asserted. -/
def afterPrechecks {Error Value : Type} (prechecks : Except Error Unit)
    (contradiction : Bool) (later : Unit → Except Error (Option Value)) :
    Except Error (Option Value) :=
  match prechecks with
  | .error error => .error error
  | .ok () => if contradiction then .ok none else later ()

theorem precheck_errors_and_a_declined_filter_keep_the_original_continuation
    {Error Value : Type} (error : Error) (contradiction : Bool)
    (later : Unit → Except Error (Option Value)) :
    afterPrechecks (.error error) contradiction later = .error error ∧
      afterPrechecks (.ok ()) false later = later () := by
  exact ⟨rfl, rfl⟩

end Hibana.FiniteResolverHistory
