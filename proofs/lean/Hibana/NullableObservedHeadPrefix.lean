import Hibana.NullableLaterComposition
import Hibana.NullableOccurrenceOnce

set_option autoImplicit false

namespace Hibana.NullableObservedHeadPrefix
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullableExpansionBinding
open NullableExpansionWeave NullableOccurrenceOnce NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody
open NullableControlledReceipt NullableFutureCatalogue NullableLaterClosure
open NullableLaterPermanence NullableLaterComposition

/-!
The leaf's raw head catalogue includes every original normalized path. A
restoring row is excluded only after its actual selected receiver commit,
outside every original roll and before the later scope. The checked capture
priorTrace and any future attempt are expressed in one exact WeaveImage layout.
Earlier graft/weave preservation supplies that common layout; numeric slots
from different candidate layouts are never equated.

BoundaryHistory is the membership/freshness/acceptance projection of the
existing complete replay. It does not replace provenance, Binding, resource,
source-order, or admission checks. Its receive-to-accept implication is
derived, rather than an arbitrary Boolean receipt oracle. Actual future
custody below enumerates the same affine value's real accept/receive moves.
No assumption says that source.before alone removes an actual future move.
-/

inductive BoundaryHistory : List ReplayPoint → Prop where
  | empty : BoundaryHistory []
  | append {history : List ReplayPoint} {next : ReplayPoint}
      (prior : BoundaryHistory history)
      (ready : boundaryReady history next = true) :
      BoundaryHistory (history ++ [next])

theorem every_observed_receiver_commit_has_its_actual_earlier_acceptance
    {history : List ReplayPoint} {event : Nat}
    (valid : BoundaryHistory history)
    (received : (event, Phase.committed .receive) ∈ history) :
    (event, Phase.accepted) ∈ history := by
  induction valid with
  | empty => simp at received
  | @append before next prior ready ih =>
      rcases List.mem_append.mp received with earlier | last
      · exact List.mem_append_left _ (ih earlier)
      · have same : (event, Phase.committed .receive) = next := List.mem_singleton.mp last
        subst next
        exact List.mem_append_left _
          (a_receiver_commit_requires_its_same_occurrence_acceptance before event ready)

def receivedOriginal (layout : List (Nat × Occurrence))
    (priorTrace : List ReplayPoint) (event : Nat) : Bool :=
  layout.any fun row => decide (row.2.origin = event) &&
    priorTrace.contains (row.1, .committed .receive)

theorem a_checked_original_receipt_names_a_real_selected_layout_row
    {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint} {event : Nat}
    (checked : receivedOriginal layout priorTrace event = true) :
    ∃ row, row ∈ layout ∧ row.2.origin = event ∧
      (row.1, Phase.committed .receive) ∈ priorTrace := by
  obtain ⟨row, present, good⟩ := List.any_eq_true.mp checked
  have fields := Bool.and_eq_true_iff.mp good
  exact ⟨row, present, of_decide_eq_true fields.1, List.contains_iff_mem.mp fields.2⟩

theorem the_same_received_nonrepeating_origin_cannot_be_accepted_in_any_suffix
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {priorTrace between : List ReplayPoint} {event : Nat} {next : Nat × Occurrence}
    (valid : BoundaryHistory priorTrace)
    (received : receivedOriginal (selectedRows choices newTree 0) priorTrace event = true)
    (once : repeats source event = false)
    (selected : next ∈ selectedRows choices newTree 0)
    (origin : next.2.origin = event) :
    boundaryReady (priorTrace ++ between) (next.1, Phase.accepted) = false := by
  obtain ⟨prior, present, same, committed⟩ :=
    a_checked_original_receipt_names_a_real_selected_layout_row received
  have accepted := every_observed_receiver_commit_has_its_actual_earlier_acceptance valid committed
  have outside := the_existing_any_roll_test_supplies_the_full_nonrepeat_condition source event once
  have priorOutside : OutsideAllRolls source [] 0 prior.2.origin := by
    simpa only [same] using outside
  exact a_woven_nonrepeating_event_cannot_be_accepted_again image prior next present selected
    (same.trans origin.symm) priorOutside priorTrace between accepted

/-- Every restoring original Binding needs the observed, nonrepeating priorTrace.
All other receivers remain in the raw catalogue. In particular a currently
unselected original arm cannot disappear because its receipt is absent. -/
def rawRowPermits (source : Source) (scope : StaticRoll)
    (resource : EndpointKey) (blocked : Nat) (layout : List (Nat × Occurrence))
    (priorTrace : List ReplayPoint) (row : Nat × Binding) : Bool :=
  if row.2.message.payload = .endpoint resource then
    decide (row.2.receiverActor ≠ blocked) ||
      ((!repeats source row.1 && source.before row.1 scope.origin) &&
        receivedOriginal layout priorTrace row.1)
  else true

def rawCatalogue (source : Source) (scope : StaticRoll)
    (resource : EndpointKey) (blocked : Nat) (layout : List (Nat × Occurrence))
    (priorTrace : List ReplayPoint) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      path.bindings.all (rawRowPermits source scope resource blocked layout priorTrace)

theorem every_original_path_keeps_the_complete_observed_prefix_guard
    {source : Source} {scope : StaticRoll} {resource : EndpointKey} {blocked event : Nat}
    {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint}
    {potential : Rows} {binding : Binding}
    (checked : rawCatalogue source scope resource blocked layout priorTrace = true)
    (original : originalPath source potential = true)
    (found : row? potential event = some binding) :
    rawRowPermits source scope resource blocked layout priorTrace (event, binding) = true := by
  obtain ⟨normalized, path, sourcePath, member, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path =>
      path.bindings.all (rawRowPermits source scope resource blocked layout priorTrace)) = true := by
    simpa [rawCatalogue, sourcePath] using checked
  have rows : potential.all (rawRowPermits source scope resource blocked layout priorTrace) = true := by
    simpa [same] using List.all_eq_true.mp paths path member
  exact List.all_eq_true.mp rows (event, binding)
    (a_located_binding_has_its_exact_original_row found)

theorem an_actual_future_acceptance_cannot_use_an_observed_restoring_prefix
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {scope : StaticRoll} {resource : EndpointKey} {blocked : Nat}
    {priorTrace between : List ReplayPoint} {potential : Rows} {next : Nat × Occurrence}
    {binding : Binding}
    (valid : BoundaryHistory priorTrace)
    (checked : rawCatalogue source scope resource blocked
      (selectedRows choices newTree 0) priorTrace = true)
    (original : originalPath source potential = true)
    (selected : next ∈ selectedRows choices newTree 0)
    (found : row? potential next.2.origin = some binding)
    (payload : binding.message.payload = .endpoint resource)
    (fresh : boundaryReady (priorTrace ++ between) (next.1, Phase.accepted) = true) :
    binding.receiverActor ≠ blocked := by
  intro restores
  have all := every_original_path_keeps_the_complete_observed_prefix_guard checked original found
  have guard : ((!repeats source next.2.origin && source.before next.2.origin scope.origin) &&
      receivedOriginal (selectedRows choices newTree 0) priorTrace next.2.origin) = true := by
    simpa [rawRowPermits, payload, restores] using all
  have fields := Bool.and_eq_true_iff.mp guard
  have negated := (Bool.and_eq_true_iff.mp fields.1).1
  have once : repeats source next.2.origin = false := by
    cases repeated : repeats source next.2.origin <;> simp_all
  have refused := the_same_received_nonrepeating_origin_cannot_be_accepted_in_any_suffix
    image valid fields.2 once selected rfl (between := between)
  rw [refused] at fresh
  contradiction

theorem every_actual_future_transfer_acceptance_has_an_away_receiver
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {scope : StaticRoll} {resource : EndpointKey} {blocked : Nat}
    {priorTrace between : List ReplayPoint} {potential : Rows} {next : Nat × Occurrence}
    {before after : Location}
    (valid : BoundaryHistory priorTrace)
    (checked : rawCatalogue source scope resource blocked
      (selectedRows choices newTree 0) priorTrace = true)
    (original : originalPath source potential = true)
    (selected : next ∈ selectedRows choices newTree 0)
    (fresh : boundaryReady (priorTrace ++ between) (next.1, Phase.accepted) = true)
    (actual : acceptTransfer potential resource next.2.origin before = some after) :
    destinedAway blocked after = true := by
  cases found : row? potential next.2.origin with
  | none => simp [acceptTransfer, found] at actual
  | some binding =>
      by_cases payload : binding.message.payload = .endpoint resource
      · have different := an_actual_future_acceptance_cannot_use_an_observed_restoring_prefix
          image valid checked original selected found payload fresh
        have excludes : excludesRestore potential resource blocked next.2.origin = true := by
          simp [excludesRestore, found, payload, different]
        exact a_catalogued_actual_acceptance_has_an_away_receiver excludes actual
      · simp [acceptTransfer, found, payload] at actual

/-- The interpretation enumerates each real transition of this one full key.
Each acceptance names its actual selected slot and the real replay suffix at
that time. Unrelated trace points may occur in `between`; the original priorTrace
is retained. Receives preserve the exact in-flight event and affine value.
There is no future event-membership assumption derived from source.before. -/
inductive ObservedSuffix (source : Source) (layout : List (Nat × Occurrence))
    (priorTrace : List ReplayPoint) (resource : EndpointKey) : Location → Location → Prop where
  | here (location : Location) : ObservedSuffix source layout priorTrace resource location location
  | accepted {initial before after : Location} {potential : Rows}
      {next : Nat × Occurrence} {between : List ReplayPoint}
      (prior : ObservedSuffix source layout priorTrace resource initial before)
      (original : originalPath source potential = true)
      (selected : next ∈ layout)
      (fresh : boundaryReady (priorTrace ++ between) (next.1, Phase.accepted) = true)
      (actual : acceptTransfer potential resource next.2.origin before = some after) :
      ObservedSuffix source layout priorTrace resource initial after
  | received {initial before after : Location} {event : Nat} {potential : Rows}
      (prior : ObservedSuffix source layout priorTrace resource initial before)
      (original : originalPath source potential = true)
      (actual : receiveTransfer potential resource event before = some after) :
      ObservedSuffix source layout priorTrace resource initial after

theorem actual_custody_stays_away_at_every_later_accept_and_receive
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {scope : StaticRoll} {resource : EndpointKey} {blocked : Nat}
    {priorTrace : List ReplayPoint} {initial final : Location}
    (valid : BoundaryHistory priorTrace)
    (checked : rawCatalogue source scope resource blocked
      (selectedRows choices newTree 0) priorTrace = true)
    (away : destinedAway blocked initial = true)
    (history : ObservedSuffix source (selectedRows choices newTree 0) priorTrace resource initial final) :
    destinedAway blocked final = true := by
  induction history with
  | here => exact away
  | accepted _prior original selected fresh actual _ih =>
      exact every_actual_future_transfer_acceptance_has_an_away_receiver
        image valid checked original selected fresh actual
  | received _prior _original actual ih =>
      exact receiving_that_same_actual_transfer_preserves_away_custody ih actual

def allObservedHeads (snapshot : NullableLaterClosure.Snapshot) (source : Source)
    (layout : List (Nat × Occurrence)) (priorTrace : List ReplayPoint) : Bool :=
  snapshot.departures.all fun departure =>
    rawCatalogue source snapshot.scope departure.carrier snapshot.coordinator layout priorTrace

def ActualObservedHeadsAt (snapshot : NullableLaterClosure.Snapshot) (source : Source)
    (current : Rows) (layout : List (Nat × Occurrence)) (priorTrace : List ReplayPoint)
    (location : EndpointKey → Location) : Prop :=
  ∀ departure ∈ snapshot.departures, ∃ sent,
    acceptTransfer current departure.carrier departure.event (.held departure.owner) = some sent ∧
    ObservedSuffix source layout priorTrace departure.carrier sent (location departure.carrier)

theorem each_future_original_path_uses_the_actual_unavailable_head_values
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {snapshot : NullableLaterClosure.Snapshot} {current potential : Rows}
    {actuallySent : Nat → Bool} {priorTrace : List ReplayPoint} {location : EndpointKey → Location}
    (valid : BoundaryHistory priorTrace)
    (heads : allPotentialHeads snapshot source current actuallySent = true)
    (raw : allObservedHeads snapshot source (selectedRows choices newTree 0) priorTrace = true)
    (original : originalPath source potential = true)
    (actual : ActualObservedHeadsAt snapshot source current
      (selectedRows choices newTree 0) priorTrace location) :
    allHeadsRetired potential snapshot.coordinator
      (originalHeads source snapshot.scope potential) location = true := by
  apply List.all_eq_true.mpr
  intro head member
  obtain ⟨departure, present, good⟩ :=
    every_original_possible_head_has_a_current_actual_retirement heads original member
  have fields := a_checked_head_keeps_its_actual_send_and_unpruned_full_key_catalogue good
  have moves := a_checked_third_party_departure_keeps_the_same_value_away fields.2.2.1
  obtain ⟨sent, accepted, suffix⟩ := actual departure present
  have same : sent = .inFlight departure.event departure.owner departure.receiver :=
    Option.some.inj (accepted.symm.trans moves.1)
  subst sent
  have checked := List.all_eq_true.mp raw departure present
  have away := actual_custody_stays_away_at_every_later_accept_and_receive
    image valid checked moves.2.2.1 suffix
  have unavailable := an_away_value_cannot_publish_at_the_old_foreign_actor away
  simp [fields.1, unavailable]

/-- The actual location may change at every attempted body step. The new
premise is a real accepted/received transfer suffix from the checked retired
value, using the observed priorTrace above. It is not a fixed unavailable owner
assumption and not an old completed body word. -/
inductive ObservedMovingHistory (snapshot : NullableLaterClosure.Snapshot) (source : Source)
    (nullable : Address → Bool) (current potential : Rows) (body : Body)
    (heads : List Nat) (layout : List (Nat × Occurrence)) (priorTrace : List ReplayPoint) :
    List Point → Prop where
  | empty : ObservedMovingHistory snapshot source nullable current potential body heads layout priorTrace []
  | step {word : List Point} {next : Point}
      (prior : ObservedMovingHistory snapshot source nullable current potential body heads layout priorTrace word)
      (location : EndpointKey → Location)
      (actual : ActualObservedHeadsAt snapshot source current layout priorTrace location)
      (ready : NullableHardOrigins.ready source nullable potential body word next = true)
      (admitted : headAdmitted potential snapshot.coordinator heads location next = true) :
      ObservedMovingHistory snapshot source nullable current potential body heads layout priorTrace (next :: word)

theorem observed_moving_history_keeps_all_original_internal_body_edges
    {snapshot : NullableLaterClosure.Snapshot} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {body : Body} {heads : List Nat}
    {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint} {word : List Point}
    (history : ObservedMovingHistory snapshot source nullable current potential body heads layout priorTrace word) :
    NullableHardOrigins.History source nullable potential body word := by
  induction history with
  | empty => exact .empty
  | step _ _ _ ready _ ih => exact .step ih ready

theorem a_fresh_outer_or_covered_child_head_cannot_reuse_observed_prefix_credit
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {snapshot : NullableLaterClosure.Snapshot} {current potential : Rows} {body : Body}
    {heads : List Nat} {priorTrace : List ReplayPoint} {word : List Point} {actuallySent : Nat → Bool}
    (valid : BoundaryHistory priorTrace)
    (checked : allPotentialHeads snapshot source current actuallySent = true)
    (raw : allObservedHeads snapshot source (selectedRows choices newTree 0) priorTrace = true)
    (original : originalPath source potential = true)
    (covered : coveredHeads potential snapshot.coordinator
      (originalHeads source snapshot.scope potential) heads = true)
    (history : ObservedMovingHistory snapshot source nullable current potential body heads
      (selectedRows choices newTree 0) priorTrace word)
    {head : Nat} (member : head ∈ heads) : seen word (.accepted head) = false := by
  induction history with
  | empty => rfl
  | @step word next prior location actual ready admitted ih =>
      have retired := full_key_coverage_transports_actual_retirement_to_each_child_head covered
        (each_future_original_path_uses_the_actual_unavailable_head_values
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

structure ObservedFreshVisit (leaf : Leaf) (source : Source) (nullable : Address → Bool)
    (current : Rows) (layout : List (Nat × Occurrence)) (priorTrace : List ReplayPoint) (event : Nat) where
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
  history : ObservedMovingHistory leaf.snapshot source nullable current potential body
    (originalHeads source scope potential) layout priorTrace word
  accepted : seen word (entryPoint row) = true

theorem a_checked_leaf_and_observed_raw_prefix_exclude_every_actual_fresh_body_acceptance
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {leaf : Leaf} {current : Rows} {parent : StaticRoll} {coordinator event : Nat}
    {priorTrace : List ReplayPoint} {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (valid : BoundaryHistory priorTrace)
    (checked : leaf.check source nullable current parent coordinator location actuallySent = true)
    (raw : allObservedHeads leaf.snapshot source (selectedRows choices newTree 0) priorTrace = true)
    (fresh : ObservedFreshVisit leaf source nullable current (selectedRows choices newTree 0) priorTrace event) :
    False := by
  have fields := Bool.and_eq_true_iff.mp checked
  have facts := a_leaf_never_replaces_the_existing_actual_terminal_cut fields.1
  have covered := every_checked_original_region_uses_the_actual_permanent_outer_keys
    facts.1 facts.2.1 fresh.original fresh.region
  obtain ⟨package, _member, _scope, _bindings, roots⟩ :=
    every_possible_original_region_has_its_own_checked_origin_template fields.2 fresh.original fresh.region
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
      have absent := a_fresh_outer_or_covered_child_head_cannot_reuse_observed_prefix_credit
        image valid facts.1 raw fresh.original covered fresh.history headPresent
      simp only [seed, absent, Bool.false_eq_true] at seenSeed

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def transfer (sender receiver : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key 10)⟩
private def workMessage : Message := ⟨key 1, key 2, 100, .wire 0⟩
private def prefixSource : Source :=
  .seq (.send (transfer 0 1)) (.seq (.roll (.send workMessage)) (.send (transfer 1 0)))
private def prefixScope : StaticRoll := ⟨[0, 1], .send workMessage, 1⟩
private def prefixRows : List (Nat × Occurrence) :=
  [(0, ⟨⟨[0], []⟩, 0, transfer 0 1⟩)]
private def observedPrefix : List ReplayPoint :=
  [(0, .accepted), (0, .committed .receive)]

theorem the_prefix_fixture_uses_an_actual_accepted_then_received_boundary :
    BoundaryHistory observedPrefix := by
  exact .append (.append .empty (by decide)) (by decide)

theorem a_real_received_nonrepeating_bootstrap_passes_the_raw_catalogue :
    rawCatalogue prefixSource prefixScope (key 10) 1 prefixRows observedPrefix = true := by decide

theorem source_order_without_actual_selected_receive_cannot_omit_the_prefix :
    rawCatalogue prefixSource prefixScope (key 10) 1 [] observedPrefix = false ∧
    rawCatalogue prefixSource prefixScope (key 10) 1 prefixRows [] = false ∧
    rawCatalogue prefixSource prefixScope (key 10) 1 prefixRows [(0, .accepted)] = false ∧
    rawCatalogue prefixSource prefixScope (key 10) 1 prefixRows
      [(0, .accepted), (0, .committed .send)] = false := by decide

theorem an_earlier_roll_receipt_is_not_a_nonrepeating_bootstrap :
    rawCatalogue (.seq (.roll (.seq (.send (transfer 0 1)) (.send (transfer 1 0))))
      (.roll (.send workMessage)))
      ⟨[1], .send workMessage, 2⟩ (key 10) 1 prefixRows observedPrefix = false := by decide

theorem a_later_restoration_remains_in_the_raw_catalogue_even_if_a_receipt_is_claimed :
    rawRowPermits prefixSource prefixScope (key 10) 1
      [(2, ⟨⟨[1, 1], []⟩, 2, transfer 0 1⟩)]
      [(2, .accepted), (2, .committed .receive)] (2, ⟨transfer 0 1, 0, 1⟩) = false := by decide

end Hibana.NullableObservedHeadPrefix
