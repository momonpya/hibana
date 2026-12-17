import Hibana.NullableTerminalClosure

set_option autoImplicit false

namespace Hibana.NullableTerminalCustody
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableTerminalCut
open NullableExpansionAdapter NullablePredecessors

/- An actual returned carrier may be retired again to a third actor. A
terminal certificate must not forget that the original foreign child sender
still lacks that same affine value. This model interprets the actual value;
it is not a proposed resident owner/progress field. -/

def destinedAway (blocked : Nat) (location : Location) : Bool :=
  match location with
  | .held actor => decide (actor ≠ blocked)
  | .inFlight _ _ receiver => decide (receiver ≠ blocked)

theorem an_away_value_cannot_publish_at_the_old_foreign_actor
    {blocked : Nat} {location : Location} (away : destinedAway blocked location = true) :
    carrierCanPublish location blocked = false := by
  cases location with
  | held actor =>
      have different : actor ≠ blocked := of_decide_eq_true away
      simp [carrierCanPublish, different]
  | inFlight event sender receiver => rfl

def checkedDeparture (retirement : Retirement) (bindings : Rows) (blocked : Nat) : Bool :=
  retirement.check bindings && decide (retirement.receiver ≠ blocked)

theorem a_checked_third_party_departure_keeps_the_same_value_away
    {retirement : Retirement} {bindings : Rows} {blocked : Nat}
    (checked : checkedDeparture retirement bindings blocked = true) :
    acceptTransfer bindings retirement.carrier retirement.event (.held retirement.owner) =
      some (.inFlight retirement.event retirement.owner retirement.receiver) ∧
    receiveTransfer bindings retirement.carrier retirement.event
      (.inFlight retirement.event retirement.owner retirement.receiver) =
      some (.held retirement.receiver) ∧
    destinedAway blocked (.inFlight retirement.event retirement.owner retirement.receiver) = true ∧
    destinedAway blocked (.held retirement.receiver) = true := by
  have checks := Bool.and_eq_true_iff.mp checked
  have different : retirement.receiver ≠ blocked := of_decide_eq_true checks.2
  have moves := a_checked_retirement_moves_the_same_real_entry_carrier checks.1
  exact ⟨moves.1, moves.2.1, by simp [destinedAway, different], by simp [destinedAway, different]⟩

def excludesRestore (bindings : Rows) (resource : EndpointKey) (blocked event : Nat) : Bool :=
  match row? bindings event with
  | none => false
  | some binding =>
      if binding.message.payload = .endpoint resource then decide (binding.receiverActor ≠ blocked)
      else true

def futureCatalogue (bindings : Rows) (resource : EndpointKey)
    (blocked : Nat) (events : List Nat) : Bool :=
  events.all (excludesRestore bindings resource blocked)

/-- An earlier retained roll is a possible future occurrence. Static ordinal
order alone is not a retirement fence. Only an outside nonrepeating strict
predecessor can be removed from the future source catalogue. -/
def repeats (source : Source) (event : Nat) : Bool :=
  (sourceRolls source [] 0).any fun scope => contains scope event

def futureSourceEvents (source : Source) (closedBody : StaticRoll) (departure : Nat) : List Nat :=
  (List.range source.eventCount).filter fun event =>
    !contains closedBody event && !(!repeats source event && source.before event departure)

theorem a_real_enclosing_roll_makes_the_original_event_repeatable
    {source : Source} {scope : StaticRoll} {event : Nat}
    (original : scope ∈ sourceRolls source [] 0) (inside : contains scope event = true) :
    repeats source event = true :=
  List.any_eq_true.mpr ⟨scope, original, inside⟩

theorem an_earlier_retained_roll_cannot_disappear_from_the_future_catalogue
    {source : Source} {closedBody : StaticRoll} {event departure : Nat}
    (bounded : event < source.eventCount) (outside : contains closedBody event = false)
    (repeated : repeats source event = true) :
    event ∈ futureSourceEvents source closedBody departure := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr bounded, by simp [outside, repeated]⟩

theorem an_independent_or_later_occurrence_stays_in_the_future_catalogue
    {source : Source} {closedBody : StaticRoll} {event departure : Nat}
    (bounded : event < source.eventCount) (outside : contains closedBody event = false)
    (notBefore : source.before event departure = false) :
    event ∈ futureSourceEvents source closedBody departure := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr bounded, by simp [outside, notBefore]⟩

theorem a_catalogued_actual_acceptance_has_an_away_receiver
    {bindings : Rows} {resource : EndpointKey} {blocked event : Nat}
    {before after : Location}
    (checked : excludesRestore bindings resource blocked event = true)
    (actual : acceptTransfer bindings resource event before = some after) :
    destinedAway blocked after = true := by
  cases found : row? bindings event with
  | none => simp [acceptTransfer, found] at actual
  | some binding =>
      by_cases payload : binding.message.payload = .endpoint resource
      · have different : binding.receiverActor ≠ blocked :=
          of_decide_eq_true (by simpa [excludesRestore, found, payload] using checked)
        by_cases owned : before = .held binding.senderActor
        · have moved : after = .inFlight event binding.senderActor binding.receiverActor := by
            simpa [acceptTransfer, found, payload, owned] using actual.symm
          simp [moved, destinedAway, different]
        · simp [acceptTransfer, found, payload, owned] at actual
      · simp [acceptTransfer, found, payload] at actual

theorem receiving_that_same_actual_transfer_preserves_away_custody
    {bindings : Rows} {resource : EndpointKey} {event blocked : Nat}
    {before after : Location}
    (away : destinedAway blocked before = true)
    (actual : receiveTransfer bindings resource event before = some after) :
    destinedAway blocked after = true := by
  cases found : row? bindings event with
  | none => simp [receiveTransfer, found] at actual
  | some binding =>
      by_cases admissible : binding.message.payload = .endpoint resource ∧
          before = .inFlight event binding.senderActor binding.receiverActor
      · have moved : after = .held binding.receiverActor := by
          simpa [receiveTransfer, found, admissible] using actual.symm
        have different : binding.receiverActor ≠ blocked :=
          of_decide_eq_true (by simpa [admissible.2, destinedAway] using away)
        simp [moved, destinedAway, different]
      · simp [receiveTransfer, found, admissible] at actual

/- Each accepted later transfer names an actual original event in the complete
future source catalogue. Receive only follows that same full-key in-flight
value. Neither transition can issue a second value or invent a holder. -/
inductive ActualSuffix (bindings : Rows) (resource : EndpointKey) (events : List Nat) :
    Location → Location → Prop where
  | here (location : Location) : ActualSuffix bindings resource events location location
  | accepted {initial before after : Location} {event : Nat}
      (prior : ActualSuffix bindings resource events initial before)
      (listed : event ∈ events)
      (actual : acceptTransfer bindings resource event before = some after) :
      ActualSuffix bindings resource events initial after
  | received {initial before after : Location} {event : Nat}
      (prior : ActualSuffix bindings resource events initial before)
      (actual : receiveTransfer bindings resource event before = some after) :
      ActualSuffix bindings resource events initial after

theorem the_checked_future_source_cannot_restore_the_old_foreign_sender
    {bindings : Rows} {resource : EndpointKey} {events : List Nat} {blocked : Nat}
    {initial final : Location}
    (catalogue : futureCatalogue bindings resource blocked events = true)
    (away : destinedAway blocked initial = true)
    (history : ActualSuffix bindings resource events initial final) :
    destinedAway blocked final = true := by
  induction history with
  | here => exact away
  | accepted _prior listed actual _ih =>
      exact a_catalogued_actual_acceptance_has_an_away_receiver
        (List.all_eq_true.mp catalogue _ listed) actual
  | received prior actual ih =>
      exact receiving_that_same_actual_transfer_preserves_away_custody ih actual

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver resource label : Nat) : Message :=
  ⟨key sender, key receiver, label, .endpoint (key resource)⟩

def thirdPartyRows : Rows := [
  (0, ⟨loan 1 0 13 88, 1, 0⟩),
  (1, ⟨loan 0 2 13 89, 0, 2⟩),
  (2, ⟨loan 2 3 13 90, 2, 3⟩)]

def thirdPartySource : Source :=
  .seq (.send (loan 1 0 13 88))
    (.seq (.send (loan 0 2 13 89)) (.send (loan 2 3 13 90)))

theorem the_fixture_binds_the_original_source_issuance_and_physical_actors :
    normalize thirdPartySource = some ⟨[⟨key 13, 1⟩], [⟨[], thirdPartyRows⟩]⟩ := by decide

theorem actual_third_party_retirement_does_not_reenable_the_old_borrower :
    checkedDeparture ⟨0, key 13, 1, 0⟩ thirdPartyRows 3 = true ∧
    acceptTransfer thirdPartyRows (key 13) 0 (.held 1) = some (.inFlight 0 1 0) ∧
    receiveTransfer thirdPartyRows (key 13) 0 (.inFlight 0 1 0) = some (.held 0) ∧
    carrierCanPublish (.held 0) 3 = false ∧
    futureCatalogue thirdPartyRows (key 13) 3 [1] = true := by decide

theorem a_later_real_transfer_back_to_the_old_borrower_is_not_permanent_retirement :
    futureCatalogue thirdPartyRows (key 13) 3 [1, 2] = false ∧
    checkedDeparture ⟨2, key 13, 2, 3⟩ thirdPartyRows 3 = false := by decide

theorem a_missing_or_wrong_key_original_transfer_is_not_departure_evidence :
    checkedDeparture ⟨8, key 13, 1, 0⟩ thirdPartyRows 3 = false ∧
    checkedDeparture ⟨0, key 12, 1, 0⟩ thirdPartyRows 3 = false := by decide

def earlierLoopSource : Source :=
  .seq (.roll (.seq (.send (loan 1 3 13 91)) (.send (loan 3 1 13 92))))
    (.seq (.roll (.send (wire 11 1 93))) (.send (loan 1 0 13 94)))
def earlierLoopRows : Rows := [
  (0, ⟨loan 1 3 13 91, 1, 3⟩), (1, ⟨loan 3 1 13 92, 3, 1⟩),
  (2, ⟨wire 11 1 93, 11, 1⟩), (3, ⟨loan 1 0 13 94, 1, 0⟩)]
def closedMiddle : StaticRoll := ⟨[0, 1], .send (wire 11 1 93), 2⟩

theorem the_earlier_loop_negative_is_an_original_normalized_source :
    normalize earlierLoopSource = some ⟨[⟨key 13, 1⟩], [⟨[], earlierLoopRows⟩]⟩ ∧
    closedMiddle ∈ sourceRolls earlierLoopSource [] 0 := by decide

theorem an_earlier_retained_restoration_rejects_a_false_permanence_claim :
    earlierLoopSource.before 0 3 = true ∧ repeats earlierLoopSource 0 = true ∧
    0 ∈ futureSourceEvents earlierLoopSource closedMiddle 3 ∧
    futureCatalogue earlierLoopRows (key 13) 3
      (futureSourceEvents earlierLoopSource closedMiddle 3) = false := by decide

end Hibana.NullableTerminalCustody
