import Hibana.NullableLaterClosure
import Hibana.NullableFutureCatalogue

set_option autoImplicit false

namespace Hibana.NullableLaterPermanence
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody
open NullableControlledReceipt NullableFutureCatalogue NullableLaterClosure

/- A leaf's entry carriers must stay away through actual future transfers.
Unlike the first conditional LaterClosure model, every attempted step below
has its own real Location and full-key OriginalSuffix. The original body is
included in the head catalogue: its closure is not a premise for its heads'
permanence. Only nonrepeating strict predecessors of the leaf's start are
omitted. Original occurrence/once-only membership remains an explicit adapter
boundary, as in NullableFutureCatalogue; no runtime progress field is added. -/

def headFuture (source : Source) (scope : StaticRoll) : List Nat :=
  (List.range source.eventCount).filter fun event =>
    !(!repeats source event && source.before event scope.origin)

theorem every_repeatable_original_event_remains_in_the_head_catalogue
    {source : Source} {scope : StaticRoll} {event : Nat}
    (bounded : event < source.eventCount) (retained : repeats source event = true) :
    event ∈ headFuture source scope := by
  simp [headFuture, bounded, retained]

def headCheck (snapshot : NullableLaterClosure.Snapshot) (source : Source) (current potential : Rows)
    (actuallySent : Nat → Bool) (head : Nat) (departure : Retirement) : Bool :=
  ((decide (headCarrier potential snapshot.coordinator head = some departure.carrier ∧
      departure.owner = snapshot.coordinator) &&
    checkedDeparture departure current snapshot.coordinator) &&
    (!repeats source departure.event && prefixBefore source snapshot.scope departure.event)) &&
    (actuallySent departure.event &&
      potentialCatalogue source departure.carrier snapshot.coordinator
        (headFuture source snapshot.scope))

def allPotentialHeads (snapshot : NullableLaterClosure.Snapshot) (source : Source) (current : Rows)
    (actuallySent : Nat → Bool) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      (originalHeads source snapshot.scope path.bindings).all fun head =>
        snapshot.departures.any (headCheck snapshot source current path.bindings actuallySent head)

theorem a_checked_head_keeps_its_actual_send_and_unpruned_full_key_catalogue
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {current potential : Rows}
    {actuallySent : Nat → Bool} {head : Nat} {departure : Retirement}
    (checked : headCheck snapshot source current potential actuallySent head departure = true) :
    headCarrier potential snapshot.coordinator head = some departure.carrier ∧
      departure.owner = snapshot.coordinator ∧
      checkedDeparture departure current snapshot.coordinator = true ∧
      repeats source departure.event = false ∧
      prefixBefore source snapshot.scope departure.event = true ∧
      actuallySent departure.event = true ∧
      potentialCatalogue source departure.carrier snapshot.coordinator
        (headFuture source snapshot.scope) = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have geometry := Bool.and_eq_true_iff.mp fields.1
  have real := Bool.and_eq_true_iff.mp geometry.1
  have order := Bool.and_eq_true_iff.mp geometry.2
  have future := Bool.and_eq_true_iff.mp fields.2
  have keys : headCarrier potential snapshot.coordinator head = some departure.carrier ∧
      departure.owner = snapshot.coordinator := of_decide_eq_true real.1
  have once : repeats source departure.event = false := by
    cases result : repeats source departure.event <;> simp_all
  exact ⟨keys.1, keys.2, real.2, once, order.2, future.1, future.2⟩

theorem every_original_possible_head_has_a_current_actual_retirement
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {current potential : Rows}
    {actuallySent : Nat → Bool} {head : Nat}
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (original : originalPath source potential = true)
    (member : head ∈ originalHeads source snapshot.scope potential) :
    ∃ departure, departure ∈ snapshot.departures ∧
      headCheck snapshot source current potential actuallySent head departure = true := by
  obtain ⟨normalized, path, found, present, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path =>
      (originalHeads source snapshot.scope path.bindings).all fun head =>
        snapshot.departures.any (headCheck snapshot source current path.bindings actuallySent head)) = true :=
    by simpa [allPotentialHeads, found] using checked
  have selected := List.all_eq_true.mp paths path present
  rw [same] at selected
  exact List.any_eq_true.mp (List.all_eq_true.mp selected head member)

def HeadSuffix (snapshot : NullableLaterClosure.Snapshot) (source : Source) (current : Rows)
    (departure : Retirement) (final : Location) : Prop :=
  ∃ sent, acceptTransfer current departure.carrier departure.event (.held departure.owner) = some sent ∧
    OriginalSuffix source departure.carrier (headFuture source snapshot.scope) sent final

def ActualHeadsAt (snapshot : NullableLaterClosure.Snapshot) (source : Source) (current : Rows)
    (location : EndpointKey → Location) : Prop :=
  ∀ departure ∈ snapshot.departures,
    HeadSuffix snapshot source current departure (location departure.carrier)

theorem actual_future_custody_is_away_even_while_a_transfer_is_in_flight
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {current potential : Rows}
    {actuallySent : Nat → Bool} {head : Nat} {departure : Retirement} {final : Location}
    (checked : headCheck snapshot source current potential actuallySent head departure = true)
    (history : HeadSuffix snapshot source current departure final) :
    destinedAway snapshot.coordinator final = true := by
  have fields := a_checked_head_keeps_its_actual_send_and_unpruned_full_key_catalogue checked
  have moves := a_checked_third_party_departure_keeps_the_same_value_away fields.2.2.1
  obtain ⟨sent, actual, suffix⟩ := history
  have same : sent = .inFlight departure.event departure.owner departure.receiver :=
    Option.some.inj (actual.symm.trans moves.1)
  subst sent
  exact the_complete_potential_catalogue_preserves_actual_future_custody
    fields.2.2.2.2.2.2 moves.2.2.1 suffix

theorem every_future_original_path_has_actually_unavailable_heads
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {current potential : Rows}
    {actuallySent : Nat → Bool} {location : EndpointKey → Location}
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (original : originalPath source potential = true)
    (actual : ActualHeadsAt snapshot source current location) :
    allHeadsRetired potential snapshot.coordinator
      (originalHeads source snapshot.scope potential) location = true := by
  apply List.all_eq_true.mpr
  intro head member
  obtain ⟨departure, present, good⟩ :=
    every_original_possible_head_has_a_current_actual_retirement checked original member
  have key := (a_checked_head_keeps_its_actual_send_and_unpruned_full_key_catalogue good).1
  have away := actual_future_custody_is_away_even_while_a_transfer_is_in_flight
    good (actual departure present)
  have unavailable := an_away_value_cannot_publish_at_the_old_foreign_actor away
  simp [key, unavailable]

/-- A retained child's original first-head keys must be actual outer head
keys at the same physical coordinator. Equal role numbers alone are not used.
An unrelated/foreign child cannot obtain old outer invocation credit. -/
def coveredHeads (bindings : Rows) (coordinator : Nat) (outer inner : List Nat) : Bool :=
  inner.all fun head => match headCarrier bindings coordinator head with
    | none => false
    | some carrier => outer.any fun prior =>
        decide (headCarrier bindings coordinator prior = some carrier)

theorem full_key_coverage_transports_actual_retirement_to_each_child_head
    {bindings : Rows} {coordinator : Nat} {outer inner : List Nat}
    {location : EndpointKey → Location}
    (covered : coveredHeads bindings coordinator outer inner = true)
    (retired : allHeadsRetired bindings coordinator outer location = true) :
    allHeadsRetired bindings coordinator inner location = true := by
  apply List.all_eq_true.mpr
  intro head member
  have coverage := List.all_eq_true.mp covered head member
  cases found : headCarrier bindings coordinator head with
  | none => simp [found] at coverage
  | some carrier =>
      have candidates : (outer.any fun prior =>
          decide (headCarrier bindings coordinator prior = some carrier)) = true :=
        by simpa [found] using coverage
      obtain ⟨prior, present, same⟩ := List.any_eq_true.mp candidates
      have key : headCarrier bindings coordinator prior = some carrier := of_decide_eq_true same
      have unavailable := List.all_eq_true.mp retired prior present
      simpa [found, key] using unavailable

def descendant (parent child : StaticRoll) : Bool :=
  decide (child ≠ parent ∧ parent.origin ≤ child.origin ∧
    child.origin + child.body.eventCount ≤ parent.origin + parent.body.eventCount)

def descendantsCovered (snapshot : NullableLaterClosure.Snapshot) (source : Source)
    (nullable : Address → Bool) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      (sourceRolls source [] 0).all fun child =>
        if descendant snapshot.scope child then
          !nullable child.site && coveredHeads path.bindings snapshot.coordinator
            (originalHeads source snapshot.scope path.bindings)
            (originalHeads source child path.bindings)
        else true

theorem every_retained_original_child_is_positive_and_uses_the_same_retired_keys
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {potential : Rows} {child : StaticRoll}
    (checked : descendantsCovered snapshot source nullable = true)
    (original : originalPath source potential = true)
    (member : child ∈ sourceRolls source [] 0)
    (nested : descendant snapshot.scope child = true) :
    nullable child.site = false ∧ coveredHeads potential snapshot.coordinator
      (originalHeads source snapshot.scope potential) (originalHeads source child potential) = true := by
  obtain ⟨normalized, path, found, present, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path => (sourceRolls source [] 0).all fun child =>
      if descendant snapshot.scope child then !nullable child.site &&
        coveredHeads path.bindings snapshot.coordinator
          (originalHeads source snapshot.scope path.bindings) (originalHeads source child path.bindings)
      else true) = true := by simpa [descendantsCovered, found] using checked
  have row := List.all_eq_true.mp (List.all_eq_true.mp paths path present) child member
  simp only [nested, ↓reduceIte, same, Bool.and_eq_true_iff] at row
  have positive : nullable child.site = false := by
    cases result : nullable child.site <;> simp_all
  exact ⟨positive, row.2⟩

/-- Every step uses the actual later location of the same affine values.
The original readiness condition is unchanged, and each visit starts empty.
This applies separately to a fresh outer visit and to a fresh retained-child
visit; an old outer word is never substituted for a child's fresh word. -/
inductive MovingHistory (snapshot : NullableLaterClosure.Snapshot) (source : Source)
    (nullable : Address → Bool) (current potential : Rows) (body : Body)
    (heads : List Nat) : List Point → Prop where
  | empty : MovingHistory snapshot source nullable current potential body heads []
  | step {word : List Point} {next : Point}
      (prior : MovingHistory snapshot source nullable current potential body heads word)
      (location : EndpointKey → Location)
      (actual : ActualHeadsAt snapshot source current location)
      (ready : NullableHardOrigins.ready source nullable potential body word next = true)
      (admitted : headAdmitted potential snapshot.coordinator heads location next = true) :
      MovingHistory snapshot source nullable current potential body heads (next :: word)

theorem moving_history_preserves_the_original_body_order
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {body : Body} {heads : List Nat} {word : List Point}
    (history : MovingHistory snapshot source nullable current potential body heads word) :
    NullableHardOrigins.History source nullable potential body word := by
  induction history with
  | empty => exact .empty
  | step _ _ _ ready _ ih => exact .step ih ready

theorem no_future_actual_location_can_admit_a_fresh_outer_or_covered_child_head
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {body : Body} {heads : List Nat} {word : List Point}
    {actuallySent : Nat → Bool}
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (original : originalPath source potential = true)
    (covered : coveredHeads potential snapshot.coordinator
      (originalHeads source snapshot.scope potential) heads = true)
    (history : MovingHistory snapshot source nullable current potential body heads word)
    {head : Nat} (member : head ∈ heads) : seen word (.accepted head) = false := by
  induction history with
  | empty => rfl
  | @step word next prior location actual ready admitted ih =>
      have retired := full_key_coverage_transports_actual_retirement_to_each_child_head covered
        (every_future_original_path_has_actually_unavailable_heads checked original actual)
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

theorem checked_original_paths_prohibit_every_fresh_body_acceptance
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {body : Body} {heads : List Nat} {word : List Point}
    {origins : List (Nat × Witness)} {actuallySent : Nat → Bool}
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (original : originalPath source potential = true)
    (covered : coveredHeads potential snapshot.coordinator
      (originalHeads source snapshot.scope potential) heads = true)
    (rooted : rootedOrigins source nullable potential body snapshot.coordinator heads origins = true)
    (history : MovingHistory snapshot source nullable current potential body heads word)
    {row : Nat × Binding} (present : row ∈ potential)
    (inside : originalBodyDomain body row.1 = true) :
    seen word (entryPoint row) = false := by
  have member := original_row_catalogue_is_exact.mpr ⟨present, inside⟩
  have test := List.all_eq_true.mp rooted row member
  cases found : witnessFor origins row.1 with
  | none => simp [found] at test
  | some witness =>
      have both : checkedWitness witness source nullable potential body snapshot.coordinator (entryPoint row) = true ∧
          heads.any (fun head => decide (witness.seed = .accepted head) &&
            (headCarrier potential snapshot.coordinator head).isSome) = true := by simpa [found] using test
      obtain ⟨head, headPresent, headFact⟩ := List.any_eq_true.mp both.2
      have seed : witness.seed = .accepted head := of_decide_eq_true (Bool.and_eq_true_iff.mp headFact).1
      have path := (Bool.and_eq_true_iff.mp both.1).2
      cases observed : seen word (entryPoint row) with
      | false => rfl
      | true =>
          have seenSeed := hard_path_preserves_actual_observation
            (admitted_history_preserves_exact_required_body_edges
              (moving_history_preserves_the_original_body_order history)) path observed
          have absent := no_future_actual_location_can_admit_a_fresh_outer_or_covered_child_head
            checked original covered history headPresent
          simp [seed, absent] at seenSeed

def leafCheck (snapshot : NullableLaterClosure.Snapshot) (source : Source) (nullable : Address → Bool)
    (current : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) : Bool :=
  ((originalPath source current && snapshot.matches source nullable) &&
    (strictlyLater source parent snapshot.scope && decide (snapshot.coordinator = coordinator))) &&
    ((allPotentialHeads snapshot source current actuallySent && descendantsCovered snapshot source nullable) &&
      NullableTerminalClosure.closed source nullable current snapshot.body snapshot.coordinator
        (originalHeads source snapshot.scope current) location snapshot.origins snapshot.finishes
        snapshot.word snapshot.unpublished)

theorem a_leaf_never_replaces_the_existing_actual_terminal_cut
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current : Rows} {parent : StaticRoll} {coordinator : Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (checked : leafCheck snapshot source nullable current parent coordinator location actuallySent = true) :
    allPotentialHeads snapshot source current actuallySent = true ∧
      descendantsCovered snapshot source nullable = true ∧
      NullableTerminalClosure.closed source nullable current snapshot.body snapshot.coordinator
        (originalHeads source snapshot.scope current) location snapshot.origins snapshot.finishes
        snapshot.word snapshot.unpublished = true := by
  have tail := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2
  have heads := Bool.and_eq_true_iff.mp tail.1
  exact ⟨heads.1, heads.2, tail.2⟩

theorem the_original_leaf_cut_still_receives_every_actual_accepted_message
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current : Rows} {parent : StaticRoll} {coordinator : Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (checked : leafCheck snapshot source nullable current parent coordinator location actuallySent = true)
    (history : NullableHardOrigins.History source nullable current snapshot.body snapshot.word)
    {row : Nat × Binding} (present : row ∈ current)
    (inside : originalBodyDomain snapshot.body row.1 = true)
    (accepted : seen snapshot.word (entryPoint row) = true) :
    seen snapshot.word (receivePoint row) = true :=
  NullableTerminalClosure.a_closed_ancestor_has_no_accepted_unreceived_body_message
    history (a_leaf_never_replaces_the_existing_actual_terminal_cut checked).2.2 present inside accepted

theorem pending_unpublished_acceptance_still_refuses_a_leaf
    (snapshot : NullableLaterClosure.Snapshot) (source : Source) (nullable : Address → Bool)
    (current : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) :
    leafCheck {snapshot with unpublished := true} source nullable current parent
      coordinator location actuallySent = false := by
  simp [leafCheck, NullableTerminalClosure.closed]

theorem the_original_zero_leaf_passes_with_its_own_body_still_in_the_head_catalogue :
    leafCheck zeroLater NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable NullableLaterClosure.fixtureRows commonScope 0
      NullableLaterClosure.fixtureLocation fixtureSent = true ∧
    8 ∈ headFuture NullableLaterClosure.fixtureSource laterScope ∧ 9 ∈ headFuture NullableLaterClosure.fixtureSource laterScope ∧
    10 ∈ headFuture NullableLaterClosure.fixtureSource laterScope ∧ 11 ∈ headFuture NullableLaterClosure.fixtureSource laterScope := by decide

theorem an_earlier_retained_roll_is_not_removed_from_head_permanence :
    4 ∈ headFuture NullableLaterClosure.fixtureSource laterScope ∧ 7 ∈ headFuture NullableLaterClosure.fixtureSource laterScope := by decide

theorem original_accepted_unreceived_and_unsent_heads_remain_rejected :
    leafCheck {zeroLater with word := [.accepted 8]} NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable
      NullableLaterClosure.fixtureRows commonScope 0 NullableLaterClosure.fixtureLocation fixtureSent = false ∧
    leafCheck zeroLater NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable NullableLaterClosure.fixtureRows commonScope 0
      NullableLaterClosure.fixtureLocation (fun _ => false) = false := by decide

theorem an_earlier_or_other_coordinator_cannot_supply_a_leaf :
    leafCheck zeroLater NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable NullableLaterClosure.fixtureRows laterScope 0
      NullableLaterClosure.fixtureLocation fixtureSent = false ∧
    leafCheck zeroLater NullableLaterClosure.fixtureSource NullableLaterClosure.fixtureNullable NullableLaterClosure.fixtureRows commonScope 1
      NullableLaterClosure.fixtureLocation fixtureSent = false := by decide

theorem a_foreign_child_key_cannot_reuse_the_outer_retirement :
    coveredHeads NullableLaterClosure.fixtureRows 0 [8] [5] = false ∧
    coveredHeads NullableLaterClosure.fixtureRows 0 [8] [8] = true := by decide

end Hibana.NullableLaterPermanence
