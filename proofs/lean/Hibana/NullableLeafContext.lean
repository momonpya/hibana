import Hibana.NullableObservedHeadPrefix

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Hibana.NullableLeafContext
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody
open NullableControlledReceipt NullableFutureCatalogue NullableLaterClosure
open NullableLaterPermanence NullableLaterComposition NullableObservedHeadPrefix
open NullableExpansionWeave NullableOccurrenceOnce

/- The removed condition is about the first atom's route ancestors. It is
not an input of the complete original-path leaf theorem. This file keeps the
original source, every potential head, actual affine departures, each child's
own origin template, the unchanged current cut, and the actual occurrence /
received-prefix adapter. No selected-path-only head list is substituted.

`pointContext` is the old read-only query expressed over original Source
route intervals. The runtime obtains the same enclosing intervals from the
constructor-checked source-order table. It is used to exhibit the rejected
case, not as a new runtime query or an admission premise. -/

def pointContext (source : Source) (first finish event : Nat) : Bool :=
  (source.scopes 0).all fun route =>
    if route.start ≤ event ∧ event < route.stop then
      decide ((route.start ≤ first ∧ finish ≤ route.split ∧ event < route.split) ∨
        (route.split ≤ first ∧ finish ≤ route.stop ∧ route.split ≤ event))
    else true

/-- These are the separate original checks, stated over actual paths and
keys. In particular neither `Leaf.check = true` nor a conclusion such as
"the leaf is safe" is assumed. -/
structure CompleteFacts (leaf : Leaf) (source : Source) (nullable : Address → Bool)
    (current : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) : Prop where
  currentOriginal : originalPath source current = true
  scopeOriginal : leaf.snapshot.scope ∈ sourceRolls source [] 0
  scopeNullable : nullable leaf.snapshot.scope.site = true
  bodySite : leaf.snapshot.body.identity.site = leaf.snapshot.scope.site
  bodyFirst : leaf.snapshot.body.first = leaf.snapshot.scope.origin
  bodyStop : leaf.snapshot.body.stop =
    leaf.snapshot.scope.origin + leaf.snapshot.scope.body.eventCount
  parentOriginal : parent ∈ sourceRolls source [] 0
  parentNonempty : 0 < parent.body.eventCount
  leafNonempty : 0 < leaf.snapshot.scope.body.eventCount
  follows : parent.origin + parent.body.eventCount ≤ leaf.snapshot.scope.origin
  bounded : leaf.snapshot.scope.origin + leaf.snapshot.scope.body.eventCount ≤ source.eventCount
  fullPrefix : prefixBefore source parent leaf.snapshot.scope.origin = true
  sameCoordinator : leaf.snapshot.coordinator = coordinator
  everyHead : ∀ potential, originalPath source potential = true →
    ∀ head ∈ originalHeads source leaf.snapshot.scope potential,
      ∃ departure ∈ leaf.snapshot.departures,
        headCarrier potential leaf.snapshot.coordinator head = some departure.carrier ∧
        departure.owner = leaf.snapshot.coordinator ∧
        checkedDeparture departure current leaf.snapshot.coordinator = true ∧
        repeats source departure.event = false ∧
        prefixBefore source leaf.snapshot.scope departure.event = true ∧
        actuallySent departure.event = true ∧
        potentialCatalogue source departure.carrier leaf.snapshot.coordinator
          (headFuture source leaf.snapshot.scope) = true
  everyChild : ∀ potential, originalPath source potential = true →
    ∀ child ∈ sourceRolls source [] 0,
      descendant leaf.snapshot.scope child = true →
        nullable child.site = false ∧
        coveredHeads potential leaf.snapshot.coordinator
          (originalHeads source leaf.snapshot.scope potential)
          (originalHeads source child potential) = true
  everyOrigin : ∀ potential, originalPath source potential = true →
    ∀ scope ∈ regions leaf.snapshot source,
      ∃ package ∈ leaf.originPackages,
        package.scope = scope ∧ package.bindings = potential ∧
        rootedOrigins source nullable potential (referenceBody scope)
          leaf.snapshot.coordinator (originalHeads source scope potential)
          package.origins = true
  currentCut : NullableTerminalClosure.closed source nullable current leaf.snapshot.body
    leaf.snapshot.coordinator (originalHeads source leaf.snapshot.scope current)
    location leaf.snapshot.origins leaf.snapshot.finishes leaf.snapshot.word
    leaf.snapshot.unpublished = true

theorem normalized_member_is_an_original_path
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    (found : normalize source = some normalized) (member : path ∈ normalized.paths) :
    originalPath source path.bindings = true := by
  simp only [originalPath, found]
  exact List.any_eq_true.mpr ⟨path, member, by simp⟩

theorem complete_facts_construct_the_original_leaf_certificate
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (facts : CompleteFacts leaf source nullable current parent coordinator location actuallySent) :
    leaf.check source nullable current parent coordinator location actuallySent = true := by
  obtain ⟨normalized, _path, found, _member, _same⟩ :=
    checked_rows_come_from_the_original_unique_issuance facts.currentOriginal
  have matching : leaf.snapshot.matches source nullable = true := by
    simp [Snapshot.matches, facts.scopeOriginal, facts.scopeNullable,
      facts.bodySite, facts.bodyFirst, facts.bodyStop]
  have later : strictlyLater source parent leaf.snapshot.scope = true := by
    simp [strictlyLater, facts.parentOriginal, facts.scopeOriginal,
      facts.parentNonempty, facts.leafNonempty, facts.follows, facts.bounded,
      facts.fullPrefix]
  have heads : allPotentialHeads leaf.snapshot source current actuallySent = true := by
    simp only [allPotentialHeads, found]
    apply List.all_eq_true.mpr
    intro path member
    apply List.all_eq_true.mpr
    intro head present
    obtain ⟨departure, listed, key, owner, real, once, order, sent, future⟩ :=
      facts.everyHead path.bindings (normalized_member_is_an_original_path found member)
        head present
    apply List.any_eq_true.mpr
    refine ⟨departure, listed, ?_⟩
    simp [headCheck, key, owner, real, once, order, sent, future]
  have children : descendantsCovered leaf.snapshot source nullable = true := by
    simp only [descendantsCovered, found]
    apply List.all_eq_true.mpr
    intro path member
    apply List.all_eq_true.mpr
    intro child present
    cases nested : descendant leaf.snapshot.scope child with
    | false => simp
    | true =>
        obtain ⟨positive, covered⟩ := facts.everyChild path.bindings
          (normalized_member_is_an_original_path found member) child present nested
        simp [positive, covered]
  have origins : originCatalogue leaf.snapshot source nullable leaf.originPackages = true := by
    simp only [originCatalogue, found]
    apply List.all_eq_true.mpr
    intro path member
    apply List.all_eq_true.mpr
    intro scope present
    obtain ⟨package, listed, sameScope, sameRows, rooted⟩ := facts.everyOrigin path.bindings
      (normalized_member_is_an_original_path found member) scope present
    apply List.any_eq_true.mpr
    refine ⟨package, listed, ?_⟩
    simp [OriginPackage.check, sameScope, sameRows, rooted]
  have owner : decide (leaf.snapshot.coordinator = coordinator) = true :=
    decide_eq_true facts.sameCoordinator
  simp only [Leaf.check, leafCheck, facts.currentOriginal, matching, later,
    owner, heads, children, facts.currentCut, origins, Bool.and_true]

/-- Neither a first-atom point context nor a selected future route is needed.
The original proof traverses every actual future path and gives every fresh
retained child its own word and instance. -/
theorem complete_original_checks_exclude_actual_fresh_acceptance_without_point_context
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator event : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (facts : CompleteFacts leaf source nullable current parent coordinator location actuallySent)
    (fresh : FreshVisit leaf source nullable current event) : False := by
  exact a_checked_complete_leaf_has_no_actual_fresh_acceptance
    (complete_facts_construct_the_original_leaf_certificate facts) fresh

/-- The runtime's actually selected nonrepeating bootstrap receipt is kept.
Static source order by itself is not substituted for this actual boundary. -/
theorem complete_checks_and_actual_received_prefix_exclude_new_acceptance
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {leaf : Leaf} {current : Rows} {parent : StaticRoll} {coordinator event : Nat}
    {priorTrace : List ReplayPoint} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (valid : BoundaryHistory priorTrace)
    (facts : CompleteFacts leaf source nullable current parent coordinator location actuallySent)
    (raw : allObservedHeads leaf.snapshot source (selectedRows choices newTree 0) priorTrace = true)
    (fresh : ObservedFreshVisit leaf source nullable current
      (selectedRows choices newTree 0) priorTrace event) : False := by
  exact a_checked_leaf_and_observed_raw_prefix_exclude_every_actual_fresh_body_acceptance
    image valid (complete_facts_construct_the_original_leaf_certificate facts) raw fresh

theorem current_accepted_work_still_requires_its_actual_receive
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (facts : CompleteFacts leaf source nullable current parent coordinator location actuallySent)
    (history : NullableHardOrigins.History source nullable current
      leaf.snapshot.body leaf.snapshot.word)
    {row : Nat × Binding} (present : row ∈ current)
    (inside : originalBodyDomain leaf.snapshot.body row.1 = true)
    (accepted : seen leaf.snapshot.word (entryPoint row) = true) :
    seen leaf.snapshot.word (receivePoint row) = true := by
  exact NullableTerminalClosure.a_closed_ancestor_has_no_accepted_unreceived_body_message
    history facts.currentCut present inside accepted

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver role : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key role)⟩

def bootstrap : Source :=
  .seq (.send (loan 20 0 10))
    (.seq (.send (loan 21 0 11))
      (.seq (.send (loan 23 0 16)) (.send (loan 22 0 12))))
def internalChoice : Source :=
  .route none NullableLaterClosure.laterBody (.send (wire 16 1 72))
def returns : Source :=
  .seq (.send (loan 0 20 10))
    (.seq (.send (loan 0 21 11))
      (.seq (.send (loan 0 23 16)) (.send (loan 0 22 12))))
def choiceSource : Source :=
  .seq bootstrap (.seq (.roll NullableLaterClosure.commonBody)
    (.seq (.roll internalChoice) returns))
def parentScope : StaticRoll := ⟨[0, 1], NullableLaterClosure.commonBody, 4⟩
def choiceScope : StaticRoll := ⟨[0, 1, 1], internalChoice, 9⟩
def nullable (site : Address) : Bool := site == parentScope.site || site == choiceScope.site
def invocation : Body := ⟨⟨choiceScope.site, []⟩, 9, 14⟩

def pathsOf (source : Source) : List NormalizedPath :=
  match normalize source with | none => [] | some normalized => normalized.paths
def rowsWith (source : Source) (event : Nat) : Rows :=
  ((pathsOf source).find? fun path => path.bindings.any (fun row => row.1 == event)).map
    (·.bindings) |>.getD []
def leftRows : Rows := rowsWith choiceSource 9
def rightRows : Rows := rowsWith choiceSource 13
def origins : List (Nat × Witness) := [
  (9, ⟨invocation.identity, .accepted 9, []⟩),
  (10, ⟨invocation.identity, .accepted 9, [.committed ⟨9, .send⟩, .accepted 10]⟩),
  (11, ⟨invocation.identity, .accepted 9, [.committed ⟨9, .receive⟩, .accepted 11]⟩),
  (12, ⟨invocation.identity, .accepted 9, [.committed ⟨9, .receive⟩, .accepted 12]⟩),
  (13, ⟨invocation.identity, .accepted 13, []⟩)]
def snapshot : NullableLaterClosure.Snapshot := ⟨choiceScope, invocation, 0, origins, [],
  [⟨15, key 11, 0, 21⟩, ⟨16, key 16, 0, 23⟩], [], false⟩
def packages (source : Source) (scope : StaticRoll) (roots : List (Nat × Witness)) :
    List OriginPackage := (pathsOf source).map fun path => ⟨scope, path.bindings, roots⟩
def leaf : Leaf := ⟨snapshot, packages choiceSource choiceScope origins⟩
def sent (event : Nat) : Bool := event == 15 || event == 16
def location (resource : EndpointKey) : Location :=
  if resource = key 11 then .held 21 else if resource = key 16 then .held 23 else .held 0

theorem internal_choice_has_two_original_paths_with_distinct_actual_heads :
    (pathsOf choiceSource).length = 2 ∧
    originalPath choiceSource leftRows = true ∧ originalPath choiceSource rightRows = true ∧
    originalHeads choiceSource choiceScope leftRows = [9] ∧
    originalHeads choiceSource choiceScope rightRows = [13] ∧
    headCarrier leftRows 0 9 = some (key 11) ∧
    headCarrier rightRows 0 13 = some (key 16) := by decide

theorem first_atom_point_context_rejects_the_strictly_later_internal_choice :
    choiceSource.scopes 0 = [⟨9, 13, 14⟩] ∧
    strictlyLater choiceSource parentScope choiceScope = true ∧
    pointContext choiceSource 4 9 9 = false := by decide

theorem both_actual_original_head_departures_move_the_same_affine_values :
    acceptTransfer leftRows (key 11) 15 (.held 0) = some (.inFlight 15 0 21) ∧
    receiveTransfer leftRows (key 11) 15 (.inFlight 15 0 21) = some (.held 21) ∧
    acceptTransfer leftRows (key 16) 16 (.held 0) = some (.inFlight 16 0 23) ∧
    receiveTransfer leftRows (key 16) 16 (.inFlight 16 0 23) = some (.held 23) := by decide

theorem complete_internal_choice_leaf_succeeds_for_either_original_path :
    leaf.check choiceSource nullable leftRows parentScope 0 location sent = true ∧
    leaf.check choiceSource nullable rightRows parentScope 0 location sent = true := by decide

theorem rejected_point_context_is_not_implied_by_the_complete_leaf_certificate :
    pointContext choiceSource 4 9 9 = false ∧
    leaf.check choiceSource nullable leftRows parentScope 0 location sent = true := by decide

theorem returning_only_the_current_path_head_does_not_close_the_alternative :
    NullableTerminalClosure.closed choiceSource nullable leftRows invocation 0 [9]
      location origins [] [] false = true ∧
    allPotentialHeads snapshot choiceSource leftRows (fun event => event == 15) = false ∧
    leaf.check choiceSource nullable leftRows parentScope 0
      (fun resource => if resource = key 11 then .held 21 else .held 0)
      (fun event => event == 15) = false := by decide

theorem accepted_unreceived_and_unpublished_work_still_refuse_the_choice_leaf :
    ({leaf with snapshot := {snapshot with word := [.accepted 9]}}).check
      choiceSource nullable leftRows parentScope 0 location sent = false ∧
    ({leaf with snapshot := {snapshot with unpublished := true}}).check
      choiceSource nullable leftRows parentScope 0 location sent = false := by decide

theorem the_complete_choice_leaf_removes_the_actual_later_restoration_only :
    10 ∈ originalFuture choiceSource parentScope none ∧
    potentialCatalogue choiceSource (key 12) 1 (originalFuture choiceSource parentScope none) = false ∧
    potentialCatalogue choiceSource (key 12) 1
      (remaining choiceSource nullable leftRows parentScope 0 location sent [leaf] none) = true ∧
    5 ∉ remaining choiceSource nullable leftRows parentScope 0 location sent [leaf] none := by decide

/- A leaf can itself be inside an optional outer arm. Every normalized path
still participates in head and origin checks; paths that omit that region
have no row there. This does not choose or complete the outer route. -/
def optionalSource : Source :=
  .seq bootstrap (.seq (.roll NullableLaterClosure.commonBody)
    (.seq (.route none (.roll internalChoice) (.send (wire 11 1 73))) returns))
def optionalScope : StaticRoll := ⟨[0, 0, 1, 1], internalChoice, 9⟩
def optionalNullable (site : Address) : Bool := site == parentScope.site || site == optionalScope.site
def optionalInvocation : Body := ⟨⟨optionalScope.site, []⟩, 9, 14⟩
def optionalOrigins : List (Nat × Witness) :=
  origins.map fun entry => (entry.1, {entry.2 with identity := optionalInvocation.identity})
def optionalSnapshot : NullableLaterClosure.Snapshot := ⟨optionalScope, optionalInvocation, 0, optionalOrigins, [],
  [⟨16, key 11, 0, 21⟩, ⟨17, key 16, 0, 23⟩], [], false⟩
def optionalLeaf : Leaf :=
  ⟨optionalSnapshot, packages optionalSource optionalScope optionalOrigins⟩
def optionalSent (event : Nat) : Bool := event == 16 || event == 17

theorem an_outer_optional_route_keeps_every_original_alternative_in_the_certificate :
    strictlyLater optionalSource parentScope optionalScope = true ∧
    pointContext optionalSource 4 9 9 = false ∧
    optionalLeaf.check optionalSource optionalNullable (rowsWith optionalSource 9)
      parentScope 0 location optionalSent = true ∧
    optionalLeaf.check optionalSource optionalNullable (rowsWith optionalSource 14)
      parentScope 0 location optionalSent = true := by decide

def foreignChoice : Source :=
  .route none NullableLaterClosure.laterBody (.send (wire 17 1 72))
def foreignSource : Source :=
  .seq bootstrap (.seq (.roll NullableLaterClosure.commonBody)
    (.seq (.roll foreignChoice) returns))
def foreignScope : StaticRoll := ⟨[0, 1, 1], foreignChoice, 9⟩

theorem an_original_foreign_head_cannot_be_replaced_by_the_current_branch_retirement :
    (normalize foreignSource).isSome = true ∧
    headCarrier (rowsWith foreignSource 13) 0 13 = none ∧
    allPotentialHeads {snapshot with scope := foreignScope}
      foreignSource (rowsWith foreignSource 9) sent = false := by decide

end Hibana.NullableLeafContext
