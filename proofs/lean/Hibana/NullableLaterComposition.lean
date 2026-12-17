import Hibana.NullableLaterPermanence

set_option autoImplicit false

namespace Hibana.NullableLaterComposition
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody
open NullableControlledReceipt NullableFutureCatalogue NullableLaterClosure
open NullableLaterPermanence

/- Complete original origin templates are checked for every future path and
every retained region. A fresh visit supplies its actual Instance and empty
word. Only the source path's shape is transported to that Instance; no old
acceptance, receipt, completion bit or enclosing stamp is transported. -/

def referenceBody (scope : StaticRoll) : Body :=
  ⟨⟨scope.site, []⟩, scope.origin, scope.origin + scope.body.eventCount⟩

def regions (snapshot : NullableLaterClosure.Snapshot) (source : Source) : List StaticRoll :=
  snapshot.scope :: (sourceRolls source [] 0).filter (descendant snapshot.scope)

structure OriginPackage where
  scope : StaticRoll
  bindings : Rows
  origins : List (Nat × Witness)

def OriginPackage.check (package : OriginPackage) (source : Source)
    (nullable : Address → Bool) (coordinator : Nat) (scope : StaticRoll) (potential : Rows) : Bool :=
  decide (package.scope = scope ∧ package.bindings = potential) &&
    rootedOrigins source nullable potential (referenceBody scope) coordinator
      (originalHeads source scope potential) package.origins

def originCatalogue (snapshot : NullableLaterClosure.Snapshot) (source : Source)
    (nullable : Address → Bool) (packages : List OriginPackage) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      (regions snapshot source).all fun scope =>
        packages.any fun package => package.check source nullable snapshot.coordinator scope path.bindings

theorem every_possible_original_region_has_its_own_checked_origin_template
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {packages : List OriginPackage} {potential : Rows} {scope : StaticRoll}
    (checked : originCatalogue snapshot source nullable packages = true)
    (original : originalPath source potential = true) (region : scope ∈ regions snapshot source) :
    ∃ package, package ∈ packages ∧ package.scope = scope ∧ package.bindings = potential ∧
      rootedOrigins source nullable potential (referenceBody scope) snapshot.coordinator
        (originalHeads source scope potential) package.origins = true := by
  obtain ⟨normalized, path, found, present, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path => (regions snapshot source).all fun scope =>
      packages.any fun package => package.check source nullable snapshot.coordinator scope path.bindings) = true :=
    by simpa [originCatalogue, found] using checked
  have scopes := List.all_eq_true.mp paths path present
  rw [same] at scopes
  obtain ⟨package, member, good⟩ := List.any_eq_true.mp (List.all_eq_true.mp scopes scope region)
  have fields := Bool.and_eq_true_iff.mp good
  have identity : package.scope = scope ∧ package.bindings = potential := of_decide_eq_true fields.1
  exact ⟨package, member, identity.1, identity.2, fields.2⟩

theorem a_hard_source_path_transports_only_its_shape_to_the_actual_instance
    {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {before after : Body} (first : before.first = after.first) (stop : before.stop = after.stop)
    (target current : Point) (rest : List Point) :
    hardPath source nullable bindings before target current rest =
      hardPath source nullable bindings after target current rest := by
  induction rest generalizing current with
  | nil => simp only [hardPath, Body.contains, first, stop]
  | cons next rest ih => simp only [hardPath, Body.contains, first, stop, ih]

theorem rebinding_a_witness_checks_the_actual_instance_identity
    {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {before after : Body} {coordinator : Nat} {target : Point} {witness : Witness}
    (first : before.first = after.first) (stop : before.stop = after.stop)
    (checked : checkedWitness witness source nullable bindings before coordinator target = true) :
    checkedWitness {witness with identity := after.identity} source nullable bindings
      after coordinator target = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have actor := (Bool.and_eq_true_iff.mp fields.1).2
  have path := fields.2
  rw [a_hard_source_path_transports_only_its_shape_to_the_actual_instance first stop] at path
  simp only [checkedWitness, decide_true, Bool.true_and]
  exact Bool.and_eq_true_iff.mpr ⟨actor, path⟩

theorem checked_outer_heads_cover_themselves_without_an_empty_head_assumption
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {current potential : Rows}
    {actuallySent : Nat → Bool}
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (original : originalPath source potential = true) :
    coveredHeads potential snapshot.coordinator (originalHeads source snapshot.scope potential)
      (originalHeads source snapshot.scope potential) = true := by
  apply List.all_eq_true.mpr
  intro head member
  obtain ⟨departure, _present, good⟩ :=
    every_original_possible_head_has_a_current_actual_retirement checked original member
  have key := (a_checked_head_keeps_its_actual_send_and_unpruned_full_key_catalogue good).1
  simp only [key]
  apply List.any_eq_true.mpr
  exact ⟨head, member, decide_eq_true key⟩

theorem every_checked_original_region_uses_the_actual_permanent_outer_keys
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {actuallySent : Nat → Bool} {scope : StaticRoll}
    (heads : allPotentialHeads snapshot source current actuallySent = true)
    (children : descendantsCovered snapshot source nullable = true)
    (original : originalPath source potential = true) (region : scope ∈ regions snapshot source) :
    coveredHeads potential snapshot.coordinator (originalHeads source snapshot.scope potential)
      (originalHeads source scope potential) = true := by
  have cases : scope = snapshot.scope ∨ scope ∈ (sourceRolls source [] 0).filter (descendant snapshot.scope) := by
    simpa only [regions, List.mem_cons] using region
  rcases cases with same | child
  · subst scope
    exact checked_outer_heads_cover_themselves_without_an_empty_head_assumption heads original
  · have actual := List.mem_filter.mp child
    exact (every_retained_original_child_is_positive_and_uses_the_same_retired_keys
      children original actual.1 actual.2).2

structure Leaf where
  snapshot : NullableLaterClosure.Snapshot
  originPackages : List OriginPackage

def Leaf.check (leaf : Leaf) (source : Source) (nullable : Address → Bool)
    (current : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) : Bool :=
  leafCheck leaf.snapshot source nullable current parent coordinator location actuallySent &&
    originCatalogue leaf.snapshot source nullable leaf.originPackages

/-- This is an actual occurrence adapter, not a resident runtime certificate.
The original region and complete enclosing Instance are explicit. A future
child receives its own fresh history, even if an old outer word is complete.
Its per-step custody comes from real transfer suffixes, never today's value. -/
structure FreshVisit (leaf : Leaf) (source : Source) (nullable : Address → Bool)
    (current : Rows) (event : Nat) where
  scope : StaticRoll
  body : Body
  potential : Rows
  word : List Point
  row : Nat × Binding
  original : originalPath source potential = true
  region : scope ∈ regions leaf.snapshot source
  site : body.identity.site = scope.site
  first : body.first = scope.origin
  stop : body.stop = scope.origin + scope.body.eventCount
  present : row ∈ potential
  identity : row.1 = event
  inside : originalBodyDomain body row.1 = true
  history : MovingHistory leaf.snapshot source nullable current potential body
    (originalHeads source scope potential) word
  accepted : seen word (entryPoint row) = true

theorem a_checked_complete_leaf_has_no_actual_fresh_acceptance
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator event : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (checked : leaf.check source nullable current parent coordinator location actuallySent = true)
    (fresh : FreshVisit leaf source nullable current event) : False := by
  have fields := Bool.and_eq_true_iff.mp checked
  have leafFacts := a_leaf_never_replaces_the_existing_actual_terminal_cut fields.1
  have covered := every_checked_original_region_uses_the_actual_permanent_outer_keys
    leafFacts.1 leafFacts.2.1 fresh.original fresh.region
  obtain ⟨package, _present, _scope, _bindings, roots⟩ :=
    every_possible_original_region_has_its_own_checked_origin_template
      fields.2 fresh.original fresh.region
  have inside : originalBodyDomain (referenceBody fresh.scope) fresh.row.1 = true := by
    simpa only [originalBodyDomain, referenceBody, fresh.first, fresh.stop] using fresh.inside
  have member := original_row_catalogue_is_exact.mpr ⟨fresh.present, inside⟩
  have test := List.all_eq_true.mp roots fresh.row member
  cases found : witnessFor package.origins fresh.row.1 with
  | none => simp [found] at test
  | some witness =>
      have both : checkedWitness witness source nullable fresh.potential (referenceBody fresh.scope)
          leaf.snapshot.coordinator (entryPoint fresh.row) = true ∧
          (originalHeads source fresh.scope fresh.potential).any (fun head =>
            decide (witness.seed = .accepted head) &&
              (headCarrier fresh.potential leaf.snapshot.coordinator head).isSome) = true := by
        simpa [found] using test
      have realWitness := rebinding_a_witness_checks_the_actual_instance_identity
        (before := referenceBody fresh.scope) (after := fresh.body)
        (by simpa only [referenceBody] using fresh.first.symm)
        (by simpa only [referenceBody] using fresh.stop.symm) both.1
      obtain ⟨head, headPresent, headFact⟩ := List.any_eq_true.mp both.2
      have seed : witness.seed = .accepted head := of_decide_eq_true (Bool.and_eq_true_iff.mp headFact).1
      have path := (Bool.and_eq_true_iff.mp realWitness).2
      have seenSeed := hard_path_preserves_actual_observation
        (admitted_history_preserves_exact_required_body_edges
          (moving_history_preserves_the_original_body_order fresh.history)) path fresh.accepted
      have absent := no_future_actual_location_can_admit_a_fresh_outer_or_covered_child_head
        leafFacts.1 fresh.original covered fresh.history headPresent
      simp only [seed, absent, Bool.false_eq_true] at seenSeed

def erased (source : Source) (nullable : Address → Bool) (current : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (leaves : List Leaf) (event : Nat) : Bool :=
  leaves.any fun leaf => contains leaf.snapshot.scope event &&
    leaf.check source nullable current parent coordinator location actuallySent

def remaining (source : Source) (nullable : Address → Bool) (current : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (leaves : List Leaf) (departure : Option Nat) : List Nat :=
  (originalFuture source parent departure).filter fun event =>
    !erased source nullable current parent coordinator location actuallySent leaves event

/-- Current already-completed occurrences must first be excluded by the
existing actual occurrence freshness rule. Any remaining attempt in an
omitted region is mapped to its own original fresh visit by that adapter.
This premise names that exact bridge; it contains no permanent-head claim. -/
def OccurrenceAdapter (source : Source) (nullable : Address → Bool) (current : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (leaves : List Leaf) (event : Nat) : Prop :=
  ∀ leaf ∈ leaves, contains leaf.snapshot.scope event = true →
    leaf.check source nullable current parent coordinator location actuallySent = true →
    Nonempty (FreshVisit leaf source nullable current event)

theorem actual_future_acceptance_stays_in_the_checked_remaining_catalogue
    {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator event : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool} {leaves : List Leaf} {departure : Option Nat}
    (listed : event ∈ originalFuture source parent departure)
    (actual : OccurrenceAdapter source nullable current parent coordinator location actuallySent leaves event) :
    event ∈ remaining source nullable current parent coordinator location actuallySent leaves departure := by
  apply List.mem_filter.mpr
  refine ⟨listed, ?_⟩
  cases result : erased source nullable current parent coordinator location actuallySent leaves event with
  | false => rfl
  | true =>
      obtain ⟨leaf, present, good⟩ := List.any_eq_true.mp result
      have checks := Bool.and_eq_true_iff.mp good
      obtain ⟨fresh⟩ := actual leaf present checks.1 checks.2
      exact False.elim (a_checked_complete_leaf_has_no_actual_fresh_acceptance checks.2 fresh)

inductive CheckedSuffix (source : Source) (nullable : Address → Bool) (current : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (leaves : List Leaf) (departure : Option Nat)
    (resource : EndpointKey) : Location → Location → Prop where
  | here (value : Location) : CheckedSuffix source nullable current parent coordinator
      location actuallySent leaves departure resource value value
  | accepted {initial before after : Location} {event : Nat} {potential : Rows}
      (prior : CheckedSuffix source nullable current parent coordinator location actuallySent
        leaves departure resource initial before)
      (original : originalPath source potential = true)
      (listed : event ∈ originalFuture source parent departure)
      (occurrence : OccurrenceAdapter source nullable current parent coordinator location actuallySent leaves event)
      (actual : acceptTransfer potential resource event before = some after) :
      CheckedSuffix source nullable current parent coordinator location actuallySent leaves departure resource initial after
  | received {initial before after : Location} {event : Nat} {potential : Rows}
      (prior : CheckedSuffix source nullable current parent coordinator location actuallySent
        leaves departure resource initial before)
      (original : originalPath source potential = true)
      (actual : receiveTransfer potential resource event before = some after) :
      CheckedSuffix source nullable current parent coordinator location actuallySent leaves departure resource initial after

theorem refined_actual_suffix_preserves_away_custody_of_the_same_affine_value
    {source : Source} {nullable : Address → Bool} {current : Rows} {parent : StaticRoll}
    {coordinator excluded : Nat} {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    {leaves : List Leaf} {departure : Option Nat} {resource : EndpointKey} {initial final : Location}
    (catalogue : potentialCatalogue source resource excluded
      (remaining source nullable current parent coordinator location actuallySent leaves departure) = true)
    (away : destinedAway excluded initial = true)
    (history : CheckedSuffix source nullable current parent coordinator location actuallySent
      leaves departure resource initial final) : destinedAway excluded final = true := by
  induction history with
  | here => exact away
  | accepted _prior original listed occurrence actual _ih =>
      exact every_actual_original_acceptance_keeps_the_same_value_away catalogue original
        (actual_future_acceptance_stays_in_the_checked_remaining_catalogue listed occurrence) actual
  | received _prior _original actual ih =>
      exact receiving_that_same_actual_transfer_preserves_away_custody ih actual

def zeroPackage : OriginPackage :=
  ⟨laterScope, NullableLaterClosure.fixtureRows, laterOrigins⟩
def zeroLeaf : Leaf := ⟨zeroLater, [zeroPackage]⟩

theorem complete_zero_leaf_keeps_the_original_source_and_all_origin_templates :
    zeroLeaf.check NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable
      NullableLaterClosure.fixtureRows commonScope 0 NullableLaterClosure.fixtureLocation fixtureSent = true := by decide

theorem omitted_or_mismatched_origin_templates_cannot_erase_the_later_restoration :
    ({zeroLeaf with originPackages := []}).check NullableLaterClosure.fixtureSource
      NullableLaterClosure.fixtureNullable NullableLaterClosure.fixtureRows commonScope 0
      NullableLaterClosure.fixtureLocation fixtureSent = false ∧
    ({zeroLeaf with originPackages := [{zeroPackage with bindings := []}]}).check
      NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable
      NullableLaterClosure.fixtureRows commonScope 0 NullableLaterClosure.fixtureLocation fixtureSent = false := by decide

theorem the_complete_zero_leaf_removes_only_the_actual_later_body_restoration :
    potentialCatalogue NullableLaterClosure.fixtureSource ⟨0,12⟩ 1
      (originalFuture NullableLaterClosure.fixtureSource commonScope none) = false ∧
    potentialCatalogue NullableLaterClosure.fixtureSource ⟨0,12⟩ 1
      (remaining NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable
        NullableLaterClosure.fixtureRows commonScope 0 NullableLaterClosure.fixtureLocation
        fixtureSent [zeroLeaf] none) = true := by decide

end Hibana.NullableLaterComposition
