import Hibana.NullableLeafContext
import Hibana.NullableWithdrawalContext

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Hibana.NullableCrossPathHeads
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody
open NullableControlledReceipt NullableFutureCatalogue NullableLaterClosure
open NullableLaterPermanence NullableLaterComposition NullableObservedHeadPrefix
open NullableExpansionWeave NullableOccurrenceOnce

/- Private draft. This changes only which original path may supply a matching
outer head. It never equates role numbers, current owners or occurrence stamps:
the match is the same full EndpointKey at the same physical coordinator.
Every matching path is extracted from normalize source, and its retirement is
obtained from the existing allPotentialHeads check. Existing theorems and native
sources are untouched. Native raw-head/normalized-head correspondence remains
an explicit source adapter obligation, not a Rust extraction claim. -/

def coveredHeadsAcrossOriginalPaths (source : Source) (scope : StaticRoll)
    (coordinator : Nat) (potential : Rows) (inner : List Nat) : Bool :=
  match normalize source with
  | none => false
  | some normalized => inner.all fun head =>
      match headCarrier potential coordinator head with
      | none => false
      | some carrier => normalized.paths.any fun path =>
          (originalHeads source scope path.bindings).any fun prior =>
            decide (headCarrier path.bindings coordinator prior = some carrier)

theorem a_successful_union_search_extracts_a_genuine_original_full_key_head
    {source : Source} {scope : StaticRoll} {coordinator : Nat}
    {potential : Rows} {inner : List Nat} {head : Nat}
    (checked : coveredHeadsAcrossOriginalPaths source scope coordinator potential inner = true)
    (member : head ∈ inner) :
    ∃ carrier other prior,
      headCarrier potential coordinator head = some carrier ∧
      originalPath source other = true ∧
      prior ∈ originalHeads source scope other ∧
      headCarrier other coordinator prior = some carrier := by
  cases found : normalize source with
  | none => simp [coveredHeadsAcrossOriginalPaths, found] at checked
  | some normalized =>
      have heads := checked
      simp only [coveredHeadsAcrossOriginalPaths, found] at heads
      have matched := List.all_eq_true.mp heads head member
      cases key : headCarrier potential coordinator head with
      | none => simp [key] at matched
      | some carrier =>
          have candidates : (normalized.paths.any fun path =>
              (originalHeads source scope path.bindings).any fun prior =>
                decide (headCarrier path.bindings coordinator prior = some carrier)) = true := by
            simpa [key] using matched
          obtain ⟨path, present, heads⟩ := List.any_eq_true.mp candidates
          obtain ⟨prior, listed, same⟩ := List.any_eq_true.mp heads
          exact ⟨carrier, path.bindings, prior, rfl,
            NullableLeafContext.normalized_member_is_an_original_path found present,
            listed, of_decide_eq_true same⟩

theorem same_path_coverage_is_a_special_case
    {source : Source} {scope : StaticRoll} {coordinator : Nat}
    {potential : Rows} {inner : List Nat}
    (original : originalPath source potential = true)
    (covered : coveredHeads potential coordinator (originalHeads source scope potential) inner = true) :
    coveredHeadsAcrossOriginalPaths source scope coordinator potential inner = true := by
  obtain ⟨normalized, path, found, present, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  simp only [coveredHeadsAcrossOriginalPaths, found]
  apply List.all_eq_true.mpr
  intro head member
  have matchHead := List.all_eq_true.mp covered head member
  cases key : headCarrier potential coordinator head with
  | none => simp [key] at matchHead
  | some carrier =>
      have candidates : ((originalHeads source scope potential).any fun prior =>
          decide (headCarrier potential coordinator prior = some carrier)) = true := by
        simpa [key] using matchHead
      apply List.any_eq_true.mpr
      exact ⟨path, present, by simpa only [same] using candidates⟩

theorem full_key_union_coverage_transports_actual_retirement
    {source : Source} {scope : StaticRoll} {coordinator : Nat}
    {potential : Rows} {inner : List Nat} {location : EndpointKey → Location}
    (covered : coveredHeadsAcrossOriginalPaths source scope coordinator potential inner = true)
    (retired : ∀ other, originalPath source other = true →
      allHeadsRetired other coordinator (originalHeads source scope other) location = true) :
    allHeadsRetired potential coordinator inner location = true := by
  apply List.all_eq_true.mpr
  intro head member
  obtain ⟨carrier, other, prior, key, original, listed, same⟩ :=
    a_successful_union_search_extracts_a_genuine_original_full_key_head covered member
  have unavailable := List.all_eq_true.mp (retired other original) prior listed
  simpa [key, same] using unavailable

def descendantsCoveredAcrossOriginalPaths (snapshot : NullableLaterClosure.Snapshot)
    (source : Source) (nullable : Address → Bool) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      (sourceRolls source [] 0).all fun child =>
        if descendant snapshot.scope child then
          !nullable child.site && coveredHeadsAcrossOriginalPaths source snapshot.scope
            snapshot.coordinator path.bindings (originalHeads source child path.bindings)
        else true

theorem every_retained_child_remains_positive_and_has_original_union_coverage
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {potential : Rows} {child : StaticRoll}
    (checked : descendantsCoveredAcrossOriginalPaths snapshot source nullable = true)
    (original : originalPath source potential = true)
    (member : child ∈ sourceRolls source [] 0)
    (nested : descendant snapshot.scope child = true) :
    nullable child.site = false ∧
      coveredHeadsAcrossOriginalPaths source snapshot.scope snapshot.coordinator
        potential (originalHeads source child potential) = true := by
  obtain ⟨normalized, path, found, present, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path => (sourceRolls source [] 0).all fun child =>
      if descendant snapshot.scope child then !nullable child.site &&
        coveredHeadsAcrossOriginalPaths source snapshot.scope snapshot.coordinator
          path.bindings (originalHeads source child path.bindings)
      else true) = true := by
    simpa [descendantsCoveredAcrossOriginalPaths, found] using checked
  have row := List.all_eq_true.mp (List.all_eq_true.mp paths path present) child member
  simp only [nested, ↓reduceIte, same, Bool.and_eq_true_iff] at row
  have positive : nullable child.site = false := by
    cases result : nullable child.site <;> simp_all
  exact ⟨positive, row.2⟩

theorem every_checked_original_region_has_full_key_union_coverage
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {actuallySent : Nat → Bool} {scope : StaticRoll}
    (heads : allPotentialHeads snapshot source current actuallySent = true)
    (children : descendantsCoveredAcrossOriginalPaths snapshot source nullable = true)
    (original : originalPath source potential = true)
    (region : scope ∈ regions snapshot source) :
    coveredHeadsAcrossOriginalPaths source snapshot.scope snapshot.coordinator
      potential (originalHeads source scope potential) = true := by
  have cases : scope = snapshot.scope ∨
      scope ∈ (sourceRolls source [] 0).filter (descendant snapshot.scope) := by
    simpa only [regions, List.mem_cons] using region
  rcases cases with same | child
  · subst scope
    exact same_path_coverage_is_a_special_case original
      (checked_outer_heads_cover_themselves_without_an_empty_head_assumption heads original)
  · have actual := List.mem_filter.mp child
    exact (every_retained_child_remains_positive_and_has_original_union_coverage
      children original actual.1 actual.2).2

def check (leaf : Leaf) (source : Source) (nullable : Address → Bool)
    (current : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) : Bool :=
  (((originalPath source current && leaf.snapshot.matches source nullable) &&
    (strictlyLater source parent leaf.snapshot.scope && decide (leaf.snapshot.coordinator = coordinator))) &&
    ((allPotentialHeads leaf.snapshot source current actuallySent &&
      descendantsCoveredAcrossOriginalPaths leaf.snapshot source nullable) &&
      NullableTerminalClosure.closed source nullable current leaf.snapshot.body leaf.snapshot.coordinator
        (originalHeads source leaf.snapshot.scope current) location leaf.snapshot.origins
        leaf.snapshot.finishes leaf.snapshot.word leaf.snapshot.unpublished)) &&
    originCatalogue leaf.snapshot source nullable leaf.originPackages

theorem the_union_check_keeps_the_original_geometry_permanence_origins_and_current_cut
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (checked : check leaf source nullable current parent coordinator location actuallySent = true) :
    originalPath source current = true ∧ leaf.snapshot.matches source nullable = true ∧
    strictlyLater source parent leaf.snapshot.scope = true ∧ leaf.snapshot.coordinator = coordinator ∧
    allPotentialHeads leaf.snapshot source current actuallySent = true ∧
    descendantsCoveredAcrossOriginalPaths leaf.snapshot source nullable = true ∧
    NullableTerminalClosure.closed source nullable current leaf.snapshot.body leaf.snapshot.coordinator
      (originalHeads source leaf.snapshot.scope current) location leaf.snapshot.origins
      leaf.snapshot.finishes leaf.snapshot.word leaf.snapshot.unpublished = true ∧
    originCatalogue leaf.snapshot source nullable leaf.originPackages = true := by
  simp only [check, Bool.and_eq_true_iff] at checked
  rcases checked with ⟨⟨⟨⟨original, matching⟩, ⟨later, same⟩⟩,
    ⟨⟨heads, children⟩, currentCut⟩⟩, origins⟩
  exact ⟨original, matching, later, of_decide_eq_true same, heads, children, currentCut, origins⟩

theorem a_fresh_head_cannot_reuse_another_original_paths_retired_full_key
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {body : Body} {heads : List Nat} {word : List Point}
    {actuallySent : Nat → Bool}
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (covered : coveredHeadsAcrossOriginalPaths source snapshot.scope snapshot.coordinator potential heads = true)
    (history : MovingHistory snapshot source nullable current potential body heads word)
    {head : Nat} (member : head ∈ heads) : seen word (.accepted head) = false := by
  induction history with
  | empty => rfl
  | @step word next prior location actual ready admitted ih =>
      have retired := full_key_union_coverage_transports_actual_retirement covered
        (fun other original =>
          every_future_original_path_has_actually_unavailable_heads checked original actual)
      by_cases same : next = .accepted head
      · have atHead := List.all_eq_true.mp admitted head member
        simp only [same, ↓reduceIte] at atHead
        have unavailable := List.all_eq_true.mp retired head member
        cases found : headCarrier potential snapshot.coordinator head with
        | none => simp [found] at atHead
        | some carrier =>
            have noPublish : carrierCanPublish (location carrier) snapshot.coordinator = false := by
              simpa [found] using unavailable
            simp [found, noPublish] at atHead
      · have reverse : (.accepted head : Point) ≠ next := Ne.symm same
        simpa [seen, reverse] using ih

theorem a_fresh_head_cannot_reuse_another_paths_actual_received_prefix
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {snapshot : NullableLaterClosure.Snapshot} {current potential : Rows} {body : Body}
    {heads : List Nat} {priorTrace : List ReplayPoint} {word : List Point} {actuallySent : Nat → Bool}
    (valid : BoundaryHistory priorTrace)
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (raw : allObservedHeads snapshot source (selectedRows choices newTree 0) priorTrace = true)
    (covered : coveredHeadsAcrossOriginalPaths source snapshot.scope snapshot.coordinator potential heads = true)
    (history : ObservedMovingHistory snapshot source nullable current potential body heads
      (selectedRows choices newTree 0) priorTrace word)
    {head : Nat} (member : head ∈ heads) : seen word (.accepted head) = false := by
  induction history with
  | empty => rfl
  | @step word next prior location actual ready admitted ih =>
      have retired := full_key_union_coverage_transports_actual_retirement covered
        (fun other original =>
          each_future_original_path_uses_the_actual_unavailable_head_values
            image valid checked raw original actual)
      by_cases same : next = .accepted head
      · have atHead := List.all_eq_true.mp admitted head member
        simp only [same, ↓reduceIte] at atHead
        have unavailable := List.all_eq_true.mp retired head member
        cases found : headCarrier potential snapshot.coordinator head with
        | none => simp [found] at atHead
        | some carrier =>
            have noPublish : carrierCanPublish (location carrier) snapshot.coordinator = false := by
              simpa [found] using unavailable
            simp [found, noPublish] at atHead
      · have reverse : (.accepted head : Point) ≠ next := Ne.symm same
        simpa [seen, reverse] using ih

theorem a_checked_union_leaf_excludes_every_actual_fresh_body_acceptance
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator event : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (checked : check leaf source nullable current parent coordinator location actuallySent = true)
    (fresh : FreshVisit leaf source nullable current event) : False := by
  have facts := the_union_check_keeps_the_original_geometry_permanence_origins_and_current_cut checked
  have covered := every_checked_original_region_has_full_key_union_coverage
    facts.2.2.2.2.1 facts.2.2.2.2.2.1 fresh.original fresh.region
  obtain ⟨package, _present, _scope, _bindings, roots⟩ :=
    every_possible_original_region_has_its_own_checked_origin_template
      facts.2.2.2.2.2.2.2 fresh.original fresh.region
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
      have seenSeed := hard_path_preserves_actual_observation
        (admitted_history_preserves_exact_required_body_edges
          (moving_history_preserves_the_original_body_order fresh.history))
        (Bool.and_eq_true_iff.mp realWitness).2 fresh.accepted
      have absent := a_fresh_head_cannot_reuse_another_original_paths_retired_full_key
        facts.2.2.2.2.1 covered fresh.history headPresent
      simp only [seed, absent, Bool.false_eq_true] at seenSeed

theorem a_checked_union_leaf_and_actual_received_prefix_exclude_every_fresh_acceptance
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {leaf : Leaf} {current : Rows} {parent : StaticRoll} {coordinator event : Nat}
    {priorTrace : List ReplayPoint} {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (valid : BoundaryHistory priorTrace)
    (checked : check leaf source nullable current parent coordinator location actuallySent = true)
    (raw : allObservedHeads leaf.snapshot source (selectedRows choices newTree 0) priorTrace = true)
    (fresh : ObservedFreshVisit leaf source nullable current
      (selectedRows choices newTree 0) priorTrace event) : False := by
  have facts := the_union_check_keeps_the_original_geometry_permanence_origins_and_current_cut checked
  have covered := every_checked_original_region_has_full_key_union_coverage
    facts.2.2.2.2.1 facts.2.2.2.2.2.1 fresh.original fresh.region
  obtain ⟨package, _member, _scope, _bindings, roots⟩ :=
    every_possible_original_region_has_its_own_checked_origin_template
      facts.2.2.2.2.2.2.2 fresh.original fresh.region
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
      have seenSeed := hard_path_preserves_actual_observation
        (admitted_history_preserves_exact_required_body_edges
          (observed_moving_history_keeps_all_original_internal_body_edges fresh.history))
        (Bool.and_eq_true_iff.mp realWitness).2 fresh.accepted
      have absent := a_fresh_head_cannot_reuse_another_paths_actual_received_prefix
        image valid facts.2.2.2.2.1 raw covered fresh.history headPresent
      simp only [seed, absent, Bool.false_eq_true] at seenSeed

theorem current_accepted_work_still_requires_its_actual_receive
    {leaf : Leaf} {source : Source} {nullable : Address → Bool} {current : Rows}
    {parent : StaticRoll} {coordinator : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool}
    (checked : check leaf source nullable current parent coordinator location actuallySent = true)
    (history : NullableHardOrigins.History source nullable current leaf.snapshot.body leaf.snapshot.word)
    {row : Nat × Binding} (present : row ∈ current)
    (inside : originalBodyDomain leaf.snapshot.body row.1 = true)
    (accepted : seen leaf.snapshot.word (entryPoint row) = true) :
    seen leaf.snapshot.word (receivePoint row) = true := by
  have facts := the_union_check_keeps_the_original_geometry_permanence_origins_and_current_cut checked
  exact NullableTerminalClosure.a_closed_ancestor_has_no_accepted_unreceived_body_message
    history facts.2.2.2.2.2.2.1 present inside accepted

theorem unpublished_acceptance_still_refuses_every_union_leaf
    (leaf : Leaf) (source : Source) (nullable : Address → Bool) (current : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) :
    check {leaf with snapshot := {leaf.snapshot with unpublished := true}}
      source nullable current parent coordinator location actuallySent = false := by
  simp [check, NullableTerminalClosure.closed]

/- Exact source constructors and labels of core nullable/later_choice_tests.rs
ChoiceSteps. These calculations establish original-path/key coverage and real
retirement inputs. They do not claim a captured execution or a fabricated
current closure word. The actual public EPF word fixture is separate. -/
namespace ChoiceSteps

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver role : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key role)⟩

def common : Source :=
  .seq (.send (wire 11 3 100))
    (.seq (.send (loan 12 3 13))
      (.seq (.roll (.seq (.send (wire 13 12 101)) (.send (wire 12 13 102))))
        (.seq (.send (loan 3 12 13)) (.send (wire 3 12 103)))))
def tail : Source :=
  .seq (.roll (.seq (.send (wire 15 3 111)) (.send (wire 3 15 112))))
    (.seq (.send (loan 12 3 13))
      (.seq (.send (wire 13 12 113)) (.send (loan 3 12 13))))
def later : Source := .route none (.seq (.send (wire 15 3 110)) tail)
  (.seq (.send (wire 16 3 114)) tail)
def bootstrap : Source :=
  .seq (.seq (.send (loan 0 1 11))
    (.seq (.send (loan 0 1 12)) (.send (loan 0 1 15)))) (.send (loan 0 1 16))
def returns : Source :=
  .seq (.send (loan 1 0 11))
    (.seq (.send (loan 1 0 15))
      (.seq (.send (loan 1 0 16))
        (.seq (.send (wire 1 4 120))
          (.seq (.send (loan 1 0 13)) (.send (loan 1 0 12))))))
def source : Source := .seq bootstrap (.seq (.roll common) (.seq (.roll later) returns))
def parent : StaticRoll := ⟨[0, 1], common, 4⟩
def scope : StaticRoll := ⟨[0, 1, 1], later, 10⟩
def childBody : Source := .seq (.send (wire 15 3 111)) (.send (wire 3 15 112))
def rightChild : StaticRoll :=
  ((sourceRolls source [] 0).find? fun child => child.origin == 17).getD
    ⟨[], childBody, 17⟩
def nullable (site : Address) : Bool := site == parent.site || site == scope.site
def leftRows : Rows := NullableLeafContext.rowsWith source 10
def rightRows : Rows := NullableLeafContext.rowsWith source 16
def snapshot : NullableLaterClosure.Snapshot :=
  ⟨scope, ⟨⟨scope.site, []⟩, 10, 22⟩, 1, [], [],
    [⟨23, key 15, 1, 0⟩, ⟨24, key 16, 1, 0⟩], [], false⟩
def sent (event : Nat) : Bool := event == 23 || event == 24

theorem the_exact_choice_steps_source_has_the_two_original_bindings :
    source.eventCount = 28 ∧
    (NullableLeafContext.pathsOf source).length = 2 ∧
    originalPath source leftRows = true ∧ originalPath source rightRows = true ∧
    originalHeads source scope leftRows = [10] ∧
    originalHeads source scope rightRows = [16] ∧
    rightChild ∈ sourceRolls source [] 0 ∧ rightChild.origin = 17 ∧
    originalHeads source rightChild rightRows = [17] ∧
    headCarrier leftRows 1 10 = some (key 15) ∧
    headCarrier rightRows 1 16 = some (key 16) ∧
    headCarrier rightRows 1 17 = some (key 15) := by decide

theorem the_right_child_uses_the_left_original_full_key_without_selecting_that_path :
    coveredHeads rightRows 1 (originalHeads source scope rightRows)
      (originalHeads source rightChild rightRows) = false ∧
    coveredHeadsAcrossOriginalPaths source scope 1 rightRows
      (originalHeads source rightChild rightRows) = true ∧
    descendantsCovered snapshot source nullable = false ∧
    descendantsCoveredAcrossOriginalPaths snapshot source nullable = true ∧
    NullableLeafContext.pointContext source 4 10 10 = false := by decide

theorem both_original_head_retirements_still_require_the_real_current_departures :
    allPotentialHeads snapshot source leftRows sent = true ∧
    allPotentialHeads snapshot source rightRows sent = true ∧
    allPotentialHeads snapshot source rightRows (fun event => event == 24) = false ∧
    allPotentialHeads snapshot source leftRows (fun event => event == 23) = false ∧
    acceptTransfer rightRows (key 15) 23 (.held 1) = some (.inFlight 23 1 0) ∧
    receiveTransfer rightRows (key 15) 23 (.inFlight 23 1 0) = some (.held 0) := by decide

/- A different component with the same role number is deliberately not the same
key. This local one-row input is a negative lookup, not an original source
path or a purported execution. -/
def wrongComponentRows : Rows :=
  rightRows.map fun row =>
    if row.1 == 17 then
      (row.1, {row.2 with message := {row.2.message with sender := ⟨1, 15⟩}})
    else row

theorem a_foreign_full_key_cannot_borrow_the_matching_role_number :
    headCarrier wrongComponentRows 1 17 = some ⟨1, 15⟩ ∧
    coveredHeadsAcrossOriginalPaths source scope 1 wrongComponentRows [17] = false := by decide

end ChoiceSteps

end Hibana.NullableCrossPathHeads
