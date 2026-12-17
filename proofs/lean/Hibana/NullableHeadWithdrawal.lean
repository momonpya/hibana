import Hibana.NullableObservedHeadPrefix

set_option autoImplicit false

namespace Hibana.NullableHeadWithdrawal
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullableExpansionBinding
open NullableExpansionWeave NullableOccurrenceOnce NullablePredecessors
open NullableTerminalCut NullableTerminalCustody NullableControlledReceipt
open NullableFutureCatalogue NullableObservedHeadPrefix

/-!
A source-later nullable head may have to leave before an earlier body's
foreign-child future catalogue can close. Its actual transfer is an
intermediate withdrawal, not a terminal receipt for that earlier body.

This sufficient subset requires a real original later head, no use of its
full key anywhere in the earlier raw body, and an unconditional nonrepeating
target. The original raw no-restore catalogue is still checked. The later
body's current resource cut, ordinary source/affine admission, and every
real terminal operation remain independent mandatory obligations.

The interpretation below appends actual transport/publication observations
and changes only the one transferred affine value. It does not manufacture
a body observation, reset, receipt, completion, selection or visit credit.
-/

/-- All original roll/route reset domains, including unselected arms. -/
def resetRegions : Source → Nat → List (Nat × Nat)
  | .send _, _ => []
  | .seq left right, first | .par left right, first =>
      resetRegions left first ++ resetRegions right (first + left.eventCount)
  | .route _ left right, first =>
      (first, first + left.eventCount + right.eventCount) ::
        (resetRegions left first ++ resetRegions right (first + left.eventCount))
  | .roll body, first =>
      (first, first + body.eventCount) :: resetRegions body first

def possibleResets (source : Source) (event : Nat) : List (Nat × Nat) :=
  (resetRegions source 0).filter fun bounds =>
    decide (bounds.1 ≤ event ∧ event < bounds.2)

def unconditionalOnce (source : Source) (event : Nat) : Bool :=
  decide (event < source.eventCount) && (possibleResets source event).isEmpty

theorem an_unconditional_original_target_has_no_route_or_roll_reset
    {source : Source} {event : Nat}
    (checked : unconditionalOnce source event = true) :
    possibleResets source event = [] := by
  exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp checked).2

theorem no_original_ancestor_can_reset_an_earlier_body
    {source : Source} {event : Nat} {bounds : Nat × Nat}
    (checked : unconditionalOnce source event = true)
    (original : bounds ∈ resetRegions source 0) :
    ¬(bounds.1 ≤ event ∧ event < bounds.2) := by
  intro inside
  have member : bounds ∈ possibleResets source event :=
    List.mem_filter.mpr ⟨original, by simpa using inside⟩
  rw [an_unconditional_original_target_has_no_route_or_roll_reset checked] at member
  simp at member

/-- This is the raw AST footprint, before any current route selection or
dormant erasure. Source.uses includes both arms and every nested roll. -/
def unusedBy (body : Source) (resource : EndpointKey) : Bool :=
  decide (resource ∉ body.uses)

theorem a_full_key_absent_from_the_raw_body_is_absent_from_both_arms
    {left right : Source} {resource : EndpointKey}
    (checked : unusedBy (.route none left right) resource = true) :
    resource ∉ left.uses ∧ resource ∉ right.uses := by
  simpa [unusedBy, Source.uses] using of_decide_eq_true checked

theorem a_nested_retained_body_cannot_hide_the_withdrawn_key
    (body : Source) (resource : EndpointKey) :
    unusedBy (.roll body) resource = unusedBy body resource := rfl

def potentialHead (source : Source) (later : StaticRoll)
    (coordinator : Nat) (resource : EndpointKey) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.any fun path =>
      (originalHeads source later path.bindings).any fun head =>
        decide (headCarrier path.bindings coordinator head = some resource)

theorem a_withdrawable_head_is_a_real_original_message_and_full_key
    {source : Source} {later : StaticRoll} {coordinator : Nat} {resource : EndpointKey}
    (checked : potentialHead source later coordinator resource = true) :
    ∃ normalized path head, normalize source = some normalized ∧
      path ∈ normalized.paths ∧ head ∈ originalHeads source later path.bindings ∧
      headCarrier path.bindings coordinator head = some resource := by
  cases found : normalize source with
  | none => simp [potentialHead, found] at checked
  | some normalized =>
      have paths : (normalized.paths.any fun path =>
          (originalHeads source later path.bindings).any fun head =>
            decide (headCarrier path.bindings coordinator head = some resource)) = true :=
        by simpa [potentialHead, found] using checked
      obtain ⟨path, present, heads⟩ := List.any_eq_true.mp paths
      obtain ⟨head, member, same⟩ := List.any_eq_true.mp heads
      exact ⟨normalized, path, head, rfl, present, member, of_decide_eq_true same⟩

structure Withdrawal where
  earlier : StaticRoll
  later : StaticRoll
  departure : Retirement
  deriving Repr, DecidableEq

def Withdrawal.geometry (withdrawal : Withdrawal) (source : Source)
    (nullable : Address → Bool) : Bool :=
  decide (withdrawal.earlier ∈ sourceRolls source [] 0 ∧
    withdrawal.later ∈ sourceRolls source [] 0) &&
  nullable withdrawal.earlier.site && nullable withdrawal.later.site &&
  prefixBefore source withdrawal.earlier withdrawal.later.origin &&
  prefixBefore source withdrawal.later withdrawal.departure.event &&
  unconditionalOnce source withdrawal.departure.event &&
  unusedBy withdrawal.earlier.body withdrawal.departure.carrier &&
  potentialHead source withdrawal.later withdrawal.departure.owner withdrawal.departure.carrier

def Withdrawal.check (withdrawal : Withdrawal) (source : Source)
    (nullable : Address → Bool) (current : Rows)
    (layout : List (Nat × Occurrence)) (priorTrace : List ReplayPoint) : Bool :=
  originalPath source current && withdrawal.geometry source nullable &&
  checkedDeparture withdrawal.departure current withdrawal.departure.owner &&
  rawCatalogue source withdrawal.later withdrawal.departure.carrier
    withdrawal.departure.owner layout priorTrace

theorem the_new_classification_keeps_real_retirement_and_all_raw_future_paths
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {current : Rows} {layout : List (Nat × Occurrence)} {priorTrace : List ReplayPoint}
    (checked : withdrawal.check source nullable current layout priorTrace = true) :
    originalPath source current = true ∧ withdrawal.geometry source nullable = true ∧
    checkedDeparture withdrawal.departure current withdrawal.departure.owner = true ∧
    rawCatalogue source withdrawal.later withdrawal.departure.carrier
      withdrawal.departure.owner layout priorTrace = true := by
  simpa only [Withdrawal.check, Bool.and_eq_true_iff, and_assoc] using checked

theorem the_withdrawn_value_is_unused_and_cannot_reset_the_earlier_body
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    (checked : withdrawal.geometry source nullable = true) :
    withdrawal.departure.carrier ∉ withdrawal.earlier.body.uses ∧
    possibleResets source withdrawal.departure.event = [] ∧
    contains withdrawal.earlier withdrawal.departure.event = false := by
  simp only [Withdrawal.geometry, Bool.and_eq_true_iff] at checked
  have unused : withdrawal.departure.carrier ∉ withdrawal.earlier.body.uses :=
    of_decide_eq_true checked.1.2
  have once := an_unconditional_original_target_has_no_route_or_roll_reset checked.1.1.2
  have before := of_decide_eq_true (Bool.and_eq_true_iff.mp checked.1.1.1.1.2).1
  have later := of_decide_eq_true (Bool.and_eq_true_iff.mp checked.1.1.1.2).1
  refine ⟨unused, once, ?_⟩
  simp only [contains, decide_eq_false_iff_not]
  omega

/-- A proof interpretation of the existing one-value move. As in the
original ownership elaborator's withOwner, there is no transitive movement
of keys merely mentioned by the carrier's surrounding protocol. -/
def replaceLocation (locations : EndpointKey → Location)
    (resource : EndpointKey) (next : Location) : EndpointKey → Location :=
  fun key => if key = resource then next else locations key

def acceptValue (bindings : Rows) (event : Nat) (resource : EndpointKey)
    (locations : EndpointKey → Location) : Option (EndpointKey → Location) := do
  let next ← acceptTransfer bindings resource event (locations resource)
  pure (replaceLocation locations resource next)

def receiveValue (bindings : Rows) (event : Nat) (resource : EndpointKey)
    (locations : EndpointKey → Location) : Option (EndpointKey → Location) := do
  let next ← receiveTransfer bindings resource event (locations resource)
  pure (replaceLocation locations resource next)

theorem moving_one_actual_value_preserves_every_other_full_key
    {locations : EndpointKey → Location} {resource key : EndpointKey} {next : Location}
    (different : key ≠ resource) :
    replaceLocation locations resource next key = locations key := by
  simp [replaceLocation, different]

theorem the_original_normalizer_also_moves_only_the_payload_key
    {owners : OwnerMap} {resource key : EndpointKey} {next : OwnerExpr}
    (different : key ≠ resource) : withOwner owners resource next key = owners key := by
  simp [withOwner, different]

def sameBodyCustody (body : Source) (before after : EndpointKey → Location) : Prop :=
  ∀ key ∈ body.uses, after key = before key

theorem accepting_the_independent_value_preserves_the_complete_raw_body_custody
    {body : Source} {bindings : Rows} {event : Nat} {resource : EndpointKey}
    {before after : EndpointKey → Location}
    (unused : unusedBy body resource = true)
    (actual : acceptValue bindings event resource before = some after) :
    sameBodyCustody body before after := by
  cases moved : acceptTransfer bindings resource event (before resource) with
  | none => simp [acceptValue, moved] at actual
  | some next =>
      have same : after = replaceLocation before resource next := by
        simpa [acceptValue, moved] using actual.symm
      intro key present
      have absent : resource ∉ body.uses := of_decide_eq_true unused
      have different : key ≠ resource := by intro equal; exact absent (equal ▸ present)
      simp [same, replaceLocation, different]

theorem receiving_the_independent_value_preserves_the_complete_raw_body_custody
    {body : Source} {bindings : Rows} {event : Nat} {resource : EndpointKey}
    {before after : EndpointKey → Location}
    (unused : unusedBy body resource = true)
    (actual : receiveValue bindings event resource before = some after) :
    sameBodyCustody body before after := by
  cases moved : receiveTransfer bindings resource event (before resource) with
  | none => simp [receiveValue, moved] at actual
  | some next =>
      have same : after = replaceLocation before resource next := by
        simpa [receiveValue, moved] using actual.symm
      intro key present
      have absent : resource ∉ body.uses := of_decide_eq_true unused
      have different : key ≠ resource := by intro equal; exact absent (equal ▸ present)
      simp [same, replaceLocation, different]

theorem all_current_body_carrier_admissions_keep_their_actual_value
    {body : Source} {before after : EndpointKey → Location}
    (same : sameBodyCustody body before after) {key : EndpointKey}
    (used : key ∈ body.uses) (actor : Nat) :
    carrierCanPublish (after key) actor = carrierCanPublish (before key) actor := by
  rw [same key used]

/-- Occurrences retain their actual full identity and source origin. This
filter includes every current/retained invocation of the raw earlier body.
The existing checked layout adapter supplies actual occurrences; this
operation never copies an old stamp onto a new visit. -/
def bodyTrace (body : StaticRoll) (trace : List (Occurrence × Phase)) :
    List (Occurrence × Phase) := trace.filter fun point => contains body point.1.origin

theorem an_external_observation_preserves_all_earlier_actual_body_occurrences
    {body : StaticRoll} {trace : List (Occurrence × Phase)} {event : Occurrence} {phase : Phase}
    (outside : contains body event.origin = false) :
    bodyTrace body (trace ++ [(event, phase)]) = bodyTrace body trace := by
  simp [bodyTrace, List.filter_append, outside]

theorem a_withdrawal_cannot_erase_an_accepted_or_publish_a_missing_body_receipt
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {trace : List (Occurrence × Phase)} {event : Occurrence} {phase : Phase}
    (checked : withdrawal.geometry source nullable = true)
    (original : event.origin = withdrawal.departure.event) :
    bodyTrace withdrawal.earlier (trace ++ [(event, phase)]) =
      bodyTrace withdrawal.earlier trace := by
  have outside := (the_withdrawn_value_is_unused_and_cannot_reset_the_earlier_body checked).2.2
  apply an_external_observation_preserves_all_earlier_actual_body_occurrences
  simpa [original] using outside

theorem earlier_body_predicates_are_not_set_by_intermediate_withdrawal
    {withdrawal : Withdrawal} {source : Source} {nullable : Address → Bool}
    {trace : List (Occurrence × Phase)} {event : Occurrence} {phase : Phase}
    (checked : withdrawal.geometry source nullable = true)
    (original : event.origin = withdrawal.departure.event)
    (predicate : List (Occurrence × Phase) → Bool) :
    predicate (bodyTrace withdrawal.earlier (trace ++ [(event, phase)])) =
      predicate (bodyTrace withdrawal.earlier trace) := by
  rw [a_withdrawal_cannot_erase_an_accepted_or_publish_a_missing_body_receipt checked original]

theorem the_real_withdrawal_keeps_its_head_away_through_every_actual_later_move
    {nullable : Address → Bool} {source : Source} {choices : Choices}
    {oldTree newTree : Padded}
    (image : WeaveImage nullable source choices oldTree newTree)
    {withdrawal : Withdrawal} {current : Rows} {priorTrace : List ReplayPoint}
    {final : Location}
    (valid : BoundaryHistory priorTrace)
    (checked : withdrawal.check source nullable current
      (selectedRows choices newTree 0) priorTrace = true)
    (history : ObservedSuffix source (selectedRows choices newTree 0) priorTrace
      withdrawal.departure.carrier
      (.inFlight withdrawal.departure.event withdrawal.departure.owner withdrawal.departure.receiver)
      final) :
    destinedAway withdrawal.departure.owner final = true := by
  have facts := the_new_classification_keeps_real_retirement_and_all_raw_future_paths checked
  have actual := a_checked_third_party_departure_keeps_the_same_value_away facts.2.2.1
  exact actual_custody_stays_away_at_every_later_accept_and_receive
    image valid facts.2.2.2 actual.2.2.1 history

/-- The new classification replaces only the earlier body's terminal gate
at this intermediate target. Every other admission obligation is retained. -/
def intermediateAdmission (classified ordinary laterResource pendingIo : Bool) : Bool :=
  classified && ordinary && laterResource && pendingIo

theorem intermediate_withdrawal_does_not_override_the_later_current_resource_cut
    (classified ordinary pendingIo : Bool) :
    intermediateAdmission classified ordinary false pendingIo = false := by
  simp [intermediateAdmission]

theorem intermediate_withdrawal_does_not_override_actual_pending_io
    (classified ordinary laterResource : Bool) :
    intermediateAdmission classified ordinary laterResource false = false := by
  simp [intermediateAdmission]

def guardedTerminal (intermediate terminalCut : Bool) : Bool := intermediate || terminalCut

theorem an_unclassified_wire_or_service_cut_still_requires_the_original_terminal_cut
    (terminalCut : Bool) : guardedTerminal false terminalCut = terminalCut := rfl

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver resource : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key resource)⟩
private def earlierBody : Source :=
  .seq (.send (wire 11 3 100)) (.send (wire 3 12 103))
private def laterBody : Source :=
  .seq (.send (wire 15 3 110)) (.send (wire 3 15 112))
private def fixtureSource : Source :=
  .seq (.seq (.send (loan 0 1 11))
      (.seq (.send (loan 0 1 12)) (.send (loan 0 1 15))))
    (.seq (.roll earlierBody) (.seq (.roll laterBody)
      (.seq (.send (loan 1 0 11)) (.seq (.send (loan 1 0 15))
        (.seq (.send (wire 1 4 120)) (.send (loan 1 0 12)))))))
private def earlierScope : StaticRoll := ⟨[0, 1], earlierBody, 3⟩
private def laterScope : StaticRoll := ⟨[0, 1, 1], laterBody, 5⟩
private def fixtureNullable (site : Address) : Bool :=
  site == earlierScope.site || site == laterScope.site
private def fixtureRows : Rows := [
  (0, ⟨loan 0 1 11, 0, 1⟩), (1, ⟨loan 0 1 12, 0, 1⟩),
  (2, ⟨loan 0 1 15, 0, 1⟩),
  (3, ⟨wire 11 3 100, 1, 3⟩), (4, ⟨wire 3 12 103, 3, 1⟩),
  (5, ⟨wire 15 3 110, 1, 3⟩), (6, ⟨wire 3 15 112, 3, 1⟩),
  (7, ⟨loan 1 0 11, 1, 0⟩), (8, ⟨loan 1 0 15, 1, 0⟩),
  (9, ⟨wire 1 4 120, 1, 4⟩), (10, ⟨loan 1 0 12, 1, 0⟩)]
private def fixtureLayout : List (Nat × Occurrence) :=
  [(2, ⟨⟨[1, 1, 0], []⟩, 2, loan 0 1 15⟩)]
private def fixtureTrace : List ReplayPoint :=
  [(2, .accepted), (2, .committed .receive)]
private def fixtureWithdrawal : Withdrawal :=
  ⟨earlierScope, laterScope, ⟨8, key 15, 1, 0⟩⟩

theorem the_small_fixture_uses_the_original_issuance_and_physical_bindings :
    originalPath fixtureSource fixtureRows = true := by decide

theorem a_later_real_head_can_retire_without_declaring_the_earlier_body_complete :
    fixtureWithdrawal.check fixtureSource fixtureNullable
      fixtureRows fixtureLayout fixtureTrace = true ∧
    acceptTransfer fixtureRows (key 15) 8 (.held 1) = some (.inFlight 8 1 0) ∧
    receiveTransfer fixtureRows (key 15) 8 (.inFlight 8 1 0) = some (.held 0) := by decide

theorem a_wire_stop_or_an_unrelated_resource_return_is_not_an_intermediate_head :
    ({fixtureWithdrawal with departure := ⟨9, key 15, 1, 4⟩}).check
      fixtureSource fixtureNullable fixtureRows fixtureLayout fixtureTrace = false ∧
    ({fixtureWithdrawal with departure := ⟨10, key 12, 1, 0⟩}).check
      fixtureSource fixtureNullable fixtureRows fixtureLayout fixtureTrace = false ∧
    potentialHead fixtureSource laterScope 1 (key 35) = false := by decide

theorem a_body_use_in_an_unselected_or_nested_arm_refuses_the_classification :
    unusedBy (.route none earlierBody (.roll (.send (wire 15 3 130)))) (key 15) = false ∧
    unusedBy (.route none earlierBody (.roll (.send (loan 1 3 15)))) (key 15) = false := by decide

theorem a_repeating_or_conditional_departure_has_no_reset_free_exception :
    unconditionalOnce (.roll (.send (loan 1 0 15))) 0 = false ∧
    unconditionalOnce (.route none (.send (loan 1 0 15)) (.send (loan 1 2 15))) 0 = false := by
  decide

theorem a_parallel_scope_or_wrong_physical_owner_does_not_supply_the_certificate :
    prefixBefore (.par (.roll earlierBody) (.roll laterBody))
      ⟨[0], earlierBody, 0⟩ 2 = false ∧
    potentialHead fixtureSource laterScope 3 (key 15) = false := by decide

theorem a_bootstrap_send_or_old_source_order_is_not_the_required_actual_receipt :
    fixtureWithdrawal.check fixtureSource fixtureNullable fixtureRows fixtureLayout [] = false ∧
    fixtureWithdrawal.check fixtureSource fixtureNullable fixtureRows fixtureLayout
      [(2, .accepted)] = false ∧
    fixtureWithdrawal.check fixtureSource fixtureNullable fixtureRows [] fixtureTrace = false := by
  decide

theorem a_same_role_in_another_component_does_not_alias_the_body_key :
    unusedBy (.send ⟨⟨1, 15⟩, key 3, 140, .wire 0⟩) (key 15) = true ∧
    unusedBy (.send ⟨key 15, key 3, 140, .wire 0⟩) (key 15) = false := by decide

end Hibana.NullableHeadWithdrawal
