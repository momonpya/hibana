import Hibana.NullableLeafContext
import Hibana.NullableHeadWithdrawal

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Hibana.NullableWithdrawalContext
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullableExpansionBinding
open NullableExpansionWeave NullableOccurrenceOnce NullablePredecessors
open NullableTerminalCut NullableTerminalCustody NullableControlledReceipt
open NullableFutureCatalogue NullableObservedHeadPrefix NullableHeadWithdrawal

/- The second use of the first-atom query is an intermediate affine-value
withdrawal. It neither closes the earlier body nor bypasses the later body's
current resource cut. This module reconstructs its existing full certificate
from raw original paths, then reuses the actual custody/trace theorems. -/

structure WithdrawalFacts (withdrawal : Withdrawal) (source : Source)
    (nullable : Address → Bool) (current : Rows)
    (layout : List (Nat × Occurrence)) (priorTrace : List ReplayPoint) : Prop where
  currentOriginal : originalPath source current = true
  earlierOriginal : withdrawal.earlier ∈ sourceRolls source [] 0
  laterOriginal : withdrawal.later ∈ sourceRolls source [] 0
  earlierNullable : nullable withdrawal.earlier.site = true
  laterNullable : nullable withdrawal.later.site = true
  prefixToLeaf : prefixBefore source withdrawal.earlier withdrawal.later.origin = true
  prefixToDeparture : prefixBefore source withdrawal.later withdrawal.departure.event = true
  unconditionalDeparture : unconditionalOnce source withdrawal.departure.event = true
  absentFullKey : withdrawal.departure.carrier ∉ withdrawal.earlier.body.uses
  originalHead : ∃ potential, originalPath source potential = true ∧
    ∃ head ∈ originalHeads source withdrawal.later potential,
      headCarrier potential withdrawal.departure.owner head = some withdrawal.departure.carrier
  departureBinding : ∃ binding,
    row? current withdrawal.departure.event = some binding ∧
    binding.message.payload = .endpoint withdrawal.departure.carrier ∧
    binding.senderActor = withdrawal.departure.owner ∧
    binding.receiverActor = withdrawal.departure.receiver
  departureAway : withdrawal.departure.receiver ≠ withdrawal.departure.owner
  everyRawReceiver : ∀ potential, originalPath source potential = true →
    ∀ row ∈ potential, row.2.message.payload = .endpoint withdrawal.departure.carrier →
      row.2.receiverActor ≠ withdrawal.departure.owner ∨
        (repeats source row.1 = false ∧ source.before row.1 withdrawal.later.origin = true ∧
          receivedOriginal layout priorTrace row.1 = true)

theorem complete_original_withdrawal_facts_construct_the_existing_certificate
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {current : Rows} {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint}
    (facts : WithdrawalFacts withdrawal source nullable current layout priorTrace) :
    withdrawal.check source nullable current layout priorTrace = true := by
  obtain ⟨normalized, _path, found, _member, _same⟩ :=
    checked_rows_come_from_the_original_unique_issuance facts.currentOriginal
  have head : potentialHead source withdrawal.later withdrawal.departure.owner
      withdrawal.departure.carrier = true := by
    obtain ⟨potential, original, head, member, key⟩ := facts.originalHead
    obtain ⟨normal, path, pathSource, present, same⟩ :=
      checked_rows_come_from_the_original_unique_issuance original
    simp only [potentialHead, pathSource]
    apply List.any_eq_true.mpr
    refine ⟨path, present, ?_⟩
    rw [same]
    exact List.any_eq_true.mpr ⟨head, member, decide_eq_true key⟩
  have geometry : withdrawal.geometry source nullable = true := by
    have unused : unusedBy withdrawal.earlier.body withdrawal.departure.carrier = true :=
      decide_eq_true facts.absentFullKey
    simp only [Withdrawal.geometry, facts.earlierOriginal, facts.laterOriginal,
      and_self, decide_true, facts.earlierNullable, facts.laterNullable,
      facts.prefixToLeaf, facts.prefixToDeparture, facts.unconditionalDeparture,
      unused, head, Bool.and_true]
  have departure : checkedDeparture withdrawal.departure current withdrawal.departure.owner = true := by
    obtain ⟨binding, row, payload, sender, receiver⟩ := facts.departureBinding
    have reverse : withdrawal.departure.owner ≠ withdrawal.departure.receiver :=
      Ne.symm facts.departureAway
    simp [checkedDeparture, Retirement.check, row, payload, sender, receiver,
      facts.departureAway, reverse]
  have raw : rawCatalogue source withdrawal.later withdrawal.departure.carrier
      withdrawal.departure.owner layout priorTrace = true := by
    simp only [rawCatalogue, found]
    apply List.all_eq_true.mpr
    intro path member
    apply List.all_eq_true.mpr
    intro row present
    by_cases payload : row.2.message.payload = .endpoint withdrawal.departure.carrier
    · obtain away | ⟨once, before, received⟩ := facts.everyRawReceiver path.bindings
        (NullableLeafContext.normalized_member_is_an_original_path found member) row present payload
      · simp [rawRowPermits, payload, away]
      · simp [rawRowPermits, payload, once, before, received]
    · simp [rawRowPermits, payload]
  simp only [Withdrawal.check, facts.currentOriginal, geometry, departure, raw, Bool.true_and]

theorem intermediate_withdrawal_preserves_all_actual_earlier_body_observations
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {current : Rows} {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint}
    (facts : WithdrawalFacts withdrawal source nullable current layout priorTrace)
    {trace : List (Occurrence × Phase)} {event : Occurrence} {phase : Phase}
    (original : event.origin = withdrawal.departure.event) :
    bodyTrace withdrawal.earlier (trace ++ [(event, phase)]) =
      bodyTrace withdrawal.earlier trace := by
  have geometry := (the_new_classification_keeps_real_retirement_and_all_raw_future_paths
    (complete_original_withdrawal_facts_construct_the_existing_certificate facts)).2.1
  exact a_withdrawal_cannot_erase_an_accepted_or_publish_a_missing_body_receipt geometry original

theorem accepting_the_actual_withdrawal_preserves_every_used_earlier_full_key
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {current : Rows} {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint}
    (facts : WithdrawalFacts withdrawal source nullable current layout priorTrace)
    {before after : EndpointKey → Location}
    (actual : acceptValue current withdrawal.departure.event withdrawal.departure.carrier before = some after) :
    sameBodyCustody withdrawal.earlier.body before after := by
  exact accepting_the_independent_value_preserves_the_complete_raw_body_custody
    (by simpa only [unusedBy] using decide_eq_true facts.absentFullKey) actual

theorem receiving_the_actual_withdrawal_preserves_every_used_earlier_full_key
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {current : Rows} {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint}
    (facts : WithdrawalFacts withdrawal source nullable current layout priorTrace)
    {before after : EndpointKey → Location}
    (actual : receiveValue current withdrawal.departure.event withdrawal.departure.carrier before = some after) :
    sameBodyCustody withdrawal.earlier.body before after := by
  exact receiving_the_independent_value_preserves_the_complete_raw_body_custody
    (by simpa only [unusedBy] using decide_eq_true facts.absentFullKey) actual

theorem actual_future_withdrawal_custody_stays_away_without_a_point_context_premise
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {withdrawal : Withdrawal} {current : Rows} {priorTrace : List ReplayPoint} {final : Location}
    (valid : BoundaryHistory priorTrace)
    (facts : WithdrawalFacts withdrawal source nullable current (selectedRows choices newTree 0) priorTrace)
    (history : ObservedSuffix source (selectedRows choices newTree 0) priorTrace
      withdrawal.departure.carrier
      (.inFlight withdrawal.departure.event withdrawal.departure.owner withdrawal.departure.receiver)
      final) : destinedAway withdrawal.departure.owner final = true := by
  exact the_real_withdrawal_keeps_its_head_away_through_every_actual_later_move image valid
    (complete_original_withdrawal_facts_construct_the_existing_certificate facts) history

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def loan (sender receiver resource : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key resource)⟩
def leftWithdrawal : Withdrawal :=
  ⟨NullableLeafContext.parentScope, NullableLeafContext.choiceScope, ⟨15, key 11, 0, 21⟩⟩
def rightWithdrawal : Withdrawal :=
  ⟨NullableLeafContext.parentScope, NullableLeafContext.choiceScope, ⟨16, key 16, 0, 23⟩⟩
def bootstrapLayout : List (Nat × Occurrence) := [
  (1, ⟨⟨[0, 1, 0], []⟩, 1, loan 21 0 11⟩),
  (2, ⟨⟨[0, 1, 1, 0], []⟩, 2, loan 23 0 16⟩)]
def receivedBootstraps : List ReplayPoint := [
  (1, .accepted), (1, .committed .receive),
  (2, .accepted), (2, .committed .receive)]

theorem real_original_head_bootstraps_have_accepted_then_received_boundaries :
    BoundaryHistory receivedBootstraps := by
  exact .append (.append (.append (.append .empty (by decide)) (by decide)) (by decide)) (by decide)

theorem either_original_alternative_head_withdrawal_has_a_complete_certificate :
    leftWithdrawal.check NullableLeafContext.choiceSource NullableLeafContext.nullable
      NullableLeafContext.leftRows bootstrapLayout receivedBootstraps = true ∧
    rightWithdrawal.check NullableLeafContext.choiceSource NullableLeafContext.nullable
      NullableLeafContext.leftRows bootstrapLayout receivedBootstraps = true ∧
    NullableLeafContext.pointContext NullableLeafContext.choiceSource 4 9 9 = false := by decide

theorem the_bootstrap_and_departure_are_actual_transfers_of_the_same_full_keys :
    acceptTransfer NullableLeafContext.leftRows (key 11) 1 (.held 21) = some (.inFlight 1 21 0) ∧
    receiveTransfer NullableLeafContext.leftRows (key 11) 1 (.inFlight 1 21 0) = some (.held 0) ∧
    acceptTransfer NullableLeafContext.leftRows (key 16) 2 (.held 23) = some (.inFlight 2 23 0) ∧
    receiveTransfer NullableLeafContext.leftRows (key 16) 2 (.inFlight 2 23 0) = some (.held 0) ∧
    acceptTransfer NullableLeafContext.leftRows (key 11) 15 (.held 0) = some (.inFlight 15 0 21) ∧
    acceptTransfer NullableLeafContext.leftRows (key 16) 16 (.held 0) = some (.inFlight 16 0 23) := by decide

theorem neither_source_order_nor_queued_bootstraps_supply_an_actual_receipt :
    leftWithdrawal.check NullableLeafContext.choiceSource NullableLeafContext.nullable
      NullableLeafContext.leftRows bootstrapLayout [] = false ∧
    rightWithdrawal.check NullableLeafContext.choiceSource NullableLeafContext.nullable
      NullableLeafContext.leftRows bootstrapLayout [(2, .accepted)] = false ∧
    leftWithdrawal.check NullableLeafContext.choiceSource NullableLeafContext.nullable
      NullableLeafContext.leftRows [] receivedBootstraps = false := by decide

theorem a_used_resource_or_wrong_actual_owner_still_refuses_withdrawal :
    ({leftWithdrawal with departure := ⟨17, key 12, 0, 22⟩}).check
      NullableLeafContext.choiceSource NullableLeafContext.nullable NullableLeafContext.leftRows
      bootstrapLayout receivedBootstraps = false ∧
    ({leftWithdrawal with departure := ⟨15, key 11, 1, 21⟩}).check
      NullableLeafContext.choiceSource NullableLeafContext.nullable NullableLeafContext.leftRows
      bootstrapLayout receivedBootstraps = false := by decide

end Hibana.NullableWithdrawalContext
