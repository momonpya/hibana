import Hibana.NullableControlledReceipt

set_option autoImplicit false

namespace Hibana.NullableLaterClosure
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody
open NullableControlledReceipt

/- A one-level, read-only refinement. A later original scope must pass the
original unpruned custody and current terminal checks. No two scopes assume
each other's closure, and no closure bit or invocation credit is stored. -/

def strictlyLater (source : Source) (parent child : StaticRoll) : Bool :=
  decide (parent ∈ sourceRolls source [] 0 ∧ child ∈ sourceRolls source [] 0 ∧
    0 < parent.body.eventCount ∧ 0 < child.body.eventCount ∧
    parent.origin + parent.body.eventCount ≤ child.origin ∧
    child.origin + child.body.eventCount ≤ source.eventCount) &&
  prefixBefore source parent child.origin

theorem a_later_dependency_strictly_increases_original_rank
    {source : Source} {parent child : StaticRoll}
    (checked : strictlyLater source parent child = true) :
    parent.origin < child.origin ∧ child.origin < source.eventCount := by
  have geometry := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨_, _, parentNonempty, childNonempty, following, bounded⟩ := geometry
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right parentNonempty) following,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right childNonempty) bounded⟩

theorem a_later_dependency_cannot_close_itself_or_an_earlier_scope
    {source : Source} {parent child : StaticRoll}
    (earlier : child.origin ≤ parent.origin) :
    strictlyLater source parent child = false := by
  cases result : strictlyLater source parent child with
  | false => rfl
  | true =>
      have order := a_later_dependency_strictly_increases_original_rank result
      exact False.elim (Nat.not_lt_of_ge earlier order.1)

theorem two_later_dependencies_cannot_form_a_cycle
    {source : Source} {parent child : StaticRoll}
    (checked : strictlyLater source parent child = true) :
    strictlyLater source child parent = false := by
  have order := a_later_dependency_strictly_increases_original_rank checked
  exact a_later_dependency_cannot_close_itself_or_an_earlier_scope (Nat.le_of_lt order.1)

structure Snapshot where
  scope : StaticRoll
  body : Body
  coordinator : Nat
  origins : List (Nat × Witness)
  finishes : List (Nat × FinishWitness)
  departures : List Retirement
  word : List Point
  unpublished : Bool

def Snapshot.matches (snapshot : Snapshot) (source : Source)
    (nullable : Address → Bool) : Bool :=
  decide (snapshot.scope ∈ sourceRolls source [] 0) && nullable snapshot.scope.site &&
    decide (snapshot.body.identity.site = snapshot.scope.site ∧
      snapshot.body.first = snapshot.scope.origin ∧
      snapshot.body.stop = snapshot.scope.origin + snapshot.scope.body.eventCount)

def Snapshot.headRetirement (snapshot : Snapshot) (source : Source) (bindings : Rows)
    (actuallySent : Nat → Bool) (head : Nat) (departure : Retirement) : Bool :=
  (decide (headCarrier bindings snapshot.coordinator head = some departure.carrier ∧
    departure.owner = snapshot.coordinator) && departure.check bindings &&
    !repeats source departure.event && prefixBefore source snapshot.scope departure.event) &&
    (actuallySent departure.event && futureCatalogue bindings departure.carrier snapshot.coordinator
      (futureSourceEvents source snapshot.scope departure.event))

def Snapshot.permanentHeads (snapshot : Snapshot) (source : Source)
    (bindings : Rows) (actuallySent : Nat → Bool) : Bool :=
  (originalHeads source snapshot.scope bindings).all fun head =>
    snapshot.departures.any (snapshot.headRetirement source bindings actuallySent head)

def Snapshot.check (snapshot : Snapshot) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) : Bool :=
  (originalPath source bindings && snapshot.matches source nullable) &&
    ((strictlyLater source parent snapshot.scope && decide (snapshot.coordinator = coordinator)) &&
    (snapshot.permanentHeads source bindings actuallySent &&
    NullableTerminalClosure.closed source nullable bindings snapshot.body snapshot.coordinator
      (originalHeads source snapshot.scope bindings) location snapshot.origins snapshot.finishes
      snapshot.word snapshot.unpublished))

theorem a_checked_later_scope_has_the_original_actual_closed_cut
    {snapshot : Snapshot} {source : Source} {nullable : Address → Bool}
    {bindings : Rows} {parent : StaticRoll} {coordinator : Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (checked : snapshot.check source nullable bindings parent coordinator location actuallySent = true) :
    strictlyLater source parent snapshot.scope = true ∧ snapshot.coordinator = coordinator ∧
    snapshot.permanentHeads source bindings actuallySent = true ∧
    NullableTerminalClosure.closed source nullable bindings snapshot.body snapshot.coordinator
      (originalHeads source snapshot.scope bindings) location snapshot.origins snapshot.finishes
      snapshot.word snapshot.unpublished = true := by
  simp only [Snapshot.check, Bool.and_eq_true_iff] at checked
  exact ⟨checked.2.1.1, of_decide_eq_true checked.2.1.2, checked.2.2.1, checked.2.2.2⟩

theorem every_checked_head_keeps_its_unpruned_future_catalogue
    {snapshot : Snapshot} {source : Source} {nullable : Address → Bool}
    {bindings : Rows} {parent : StaticRoll} {coordinator : Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (checked : snapshot.check source nullable bindings parent coordinator location actuallySent = true)
    {head : Nat} (member : head ∈ originalHeads source snapshot.scope bindings) :
    ∃ departure, departure ∈ snapshot.departures ∧ actuallySent departure.event = true ∧
      futureCatalogue bindings departure.carrier snapshot.coordinator
        (futureSourceEvents source snapshot.scope departure.event) = true := by
  have permanent := (a_checked_later_scope_has_the_original_actual_closed_cut checked).2.2.1
  obtain ⟨departure, listed, valid⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp permanent head member)
  have tail := (Bool.and_eq_true_iff.mp valid).2
  exact ⟨departure, listed, (Bool.and_eq_true_iff.mp tail).1, (Bool.and_eq_true_iff.mp tail).2⟩

theorem current_accepted_work_is_received_before_the_scope_can_be_omitted
    {snapshot : Snapshot} {source : Source} {nullable : Address → Bool}
    {bindings : Rows} {parent : StaticRoll} {coordinator : Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool}
    (checked : snapshot.check source nullable bindings parent coordinator location actuallySent = true)
    (history : NullableHardOrigins.History source nullable bindings snapshot.body snapshot.word)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain snapshot.body row.1 = true)
    (accepted : seen snapshot.word (entryPoint row) = true) :
    seen snapshot.word (receivePoint row) = true := by
  exact NullableTerminalClosure.a_closed_ancestor_has_no_accepted_unreceived_body_message
    history (a_checked_later_scope_has_the_original_actual_closed_cut checked).2.2.2
    present inside accepted

theorem an_unpublished_attempt_cannot_supply_a_later_closure
    (snapshot : Snapshot) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (parent : StaticRoll) (coordinator : Nat)
    (location : EndpointKey → Location) (actuallySent : Nat → Bool) :
    ({ snapshot with unpublished := true }).check source nullable bindings parent
      coordinator location actuallySent = false := by
  simp [Snapshot.check, NullableTerminalClosure.closed]

/- A later acceptance inside an already drained original occurrence must be
an actual fresh invocation. This remains an explicit correspondence to the
once-only acceptance and original checked expansion/Binding adapter. Old
completion rows are never passed as the fresh word. -/
structure FreshAcceptance (snapshot : Snapshot) (source : Source)
    (nullable : Address → Bool) (bindings : Rows) (location : EndpointKey → Location)
    (event : Nat) where
  row : Nat × Binding
  word : List Point
  present : row ∈ bindings
  identity : row.1 = event
  inside : originalBodyDomain snapshot.body row.1 = true
  history : RetiredHistory source nullable bindings snapshot.body snapshot.coordinator
    (originalHeads source snapshot.scope bindings) location word
  accepted : seen word (entryPoint row) = true

theorem no_checked_later_scope_has_an_actual_fresh_acceptance
    {snapshot : Snapshot} {source : Source} {nullable : Address → Bool}
    {bindings : Rows} {parent : StaticRoll} {coordinator : Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool} {event : Nat}
    (checked : snapshot.check source nullable bindings parent coordinator location actuallySent = true)
    (fresh : FreshAcceptance snapshot source nullable bindings location event) : False := by
  have cut := (a_checked_later_scope_has_the_original_actual_closed_cut checked).2.2.2
  simp only [NullableTerminalClosure.closed, Bool.and_eq_true_iff] at cut
  have absent := actual_head_retirement_prevents_a_new_body_invocation
    fresh.history cut.1.1.2 cut.1.2 fresh.present fresh.inside
  have accepted := fresh.accepted
  simp [absent] at accepted

def erasedBy (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (snapshots : List Snapshot) (event : Nat) : Bool :=
  snapshots.any fun snapshot => contains snapshot.scope event &&
    snapshot.check source nullable bindings parent coordinator location actuallySent

def originalFuture (source : Source) (parent : StaticRoll) : Option Nat → List Nat
  | none => (List.range source.eventCount).filter fun event => !contains parent event
  | some departure => futureSourceEvents source parent departure

def remainingEvents (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (snapshots : List Snapshot) (departure : Option Nat) : List Nat :=
  (originalFuture source parent departure).filter fun event =>
    !erasedBy source nullable bindings parent coordinator location actuallySent snapshots event

theorem every_omitted_original_event_has_a_complete_actual_later_certificate
    {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {parent : StaticRoll} {coordinator : Nat} {location : EndpointKey → Location}
    {actuallySent : Nat → Bool} {snapshots : List Snapshot} {event : Nat}
    (erased : erasedBy source nullable bindings parent coordinator location actuallySent
      snapshots event = true) :
    ∃ snapshot, snapshot ∈ snapshots ∧ contains snapshot.scope event = true ∧
      snapshot.check source nullable bindings parent coordinator location actuallySent = true := by
  obtain ⟨snapshot, present, checked⟩ := List.any_eq_true.mp erased
  exact ⟨snapshot, present, (Bool.and_eq_true_iff.mp checked).1,
    (Bool.and_eq_true_iff.mp checked).2⟩

def FreshCorrespondence (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (snapshots : List Snapshot) (event : Nat) : Prop :=
  ∀ snapshot ∈ snapshots, contains snapshot.scope event = true →
    snapshot.check source nullable bindings parent coordinator location actuallySent = true →
    Nonempty (FreshAcceptance snapshot source nullable bindings location event)

theorem actual_future_acceptance_remains_in_the_unerased_original_catalogue
    {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {parent : StaticRoll} {coordinator event : Nat} {departure : Option Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool} {snapshots : List Snapshot}
    (listed : event ∈ originalFuture source parent departure)
    (actual : FreshCorrespondence source nullable bindings parent coordinator location
      actuallySent snapshots event) :
    event ∈ remainingEvents source nullable bindings parent coordinator location
      actuallySent snapshots departure := by
  apply List.mem_filter.mpr
  refine ⟨listed, ?_⟩
  cases erased : erasedBy source nullable bindings parent coordinator location actuallySent snapshots event with
  | false => rfl
  | true =>
      obtain ⟨snapshot, member, inside, checked⟩ :=
        every_omitted_original_event_has_a_complete_actual_later_certificate erased
      obtain ⟨fresh⟩ := actual snapshot member inside checked
      exact False.elim (no_checked_later_scope_has_an_actual_fresh_acceptance checked fresh)

/- The raw original catalogue stays in the actual trace premise. Receives
still follow the same full-key in-flight value, including an earlier send. -/
inductive AdmittedSuffix (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (parent : StaticRoll) (coordinator : Nat) (location : EndpointKey → Location)
    (actuallySent : Nat → Bool) (snapshots : List Snapshot) (departure : Option Nat)
    (resource : EndpointKey) : Location → Location → Prop where
  | here (value : Location) : AdmittedSuffix source nullable bindings parent coordinator
      location actuallySent snapshots departure resource value value
  | accepted {initial before after : Location} {event : Nat}
      (prior : AdmittedSuffix source nullable bindings parent coordinator location
        actuallySent snapshots departure resource initial before)
      (listed : event ∈ originalFuture source parent departure)
      (fresh : FreshCorrespondence source nullable bindings parent coordinator location
        actuallySent snapshots event)
      (actual : acceptTransfer bindings resource event before = some after) :
      AdmittedSuffix source nullable bindings parent coordinator location actuallySent
        snapshots departure resource initial after
  | received {initial before after : Location} {event : Nat}
      (prior : AdmittedSuffix source nullable bindings parent coordinator location
        actuallySent snapshots departure resource initial before)
      (actual : receiveTransfer bindings resource event before = some after) :
      AdmittedSuffix source nullable bindings parent coordinator location actuallySent
        snapshots departure resource initial after

theorem pruning_a_checked_closed_later_scope_preserves_actual_away_custody
    {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {parent : StaticRoll} {coordinator blocked : Nat} {departure : Option Nat}
    {location : EndpointKey → Location} {actuallySent : Nat → Bool} {snapshots : List Snapshot}
    {resource : EndpointKey} {initial final : Location}
    (catalogue : futureCatalogue bindings resource blocked
      (remainingEvents source nullable bindings parent coordinator location
        actuallySent snapshots departure) = true)
    (away : destinedAway blocked initial = true)
    (history : AdmittedSuffix source nullable bindings parent coordinator location
      actuallySent snapshots departure resource initial final) :
    destinedAway blocked final = true := by
  induction history with
  | here => exact away
  | accepted _prior listed fresh actual _ih =>
      have kept := actual_future_acceptance_remains_in_the_unerased_original_catalogue listed fresh
      exact a_catalogued_actual_acceptance_has_an_away_receiver
        (List.all_eq_true.mp catalogue _ kept) actual
  | received _prior actual ih =>
      exact receiving_that_same_actual_transfer_preserves_away_custody ih actual

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver role : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key role)⟩

def commonBody : Source :=
  .seq (.send (wire 10 1 60))
    (.seq (.send (loan 0 1 12))
      (.seq (.roll (.seq (.send (wire 12 3 61)) (.send (wire 3 12 62))))
        (.send (loan 1 0 12))))
def laterBody : Source :=
  .seq (.send (wire 11 1 70))
    (.seq (.send (loan 0 1 12))
      (.seq (.send (wire 12 0 71)) (.send (loan 1 0 12))))
def fixtureSource : Source :=
  .seq (.seq (.send (loan 20 0 10))
    (.seq (.send (loan 21 0 11)) (.send (loan 22 0 12))))
    (.seq (.roll commonBody) (.seq (.roll laterBody)
      (.seq (.send (loan 0 20 10))
        (.seq (.send (loan 0 21 11)) (.send (loan 0 22 12))))))
def fixtureRows : Rows := [
  (0, ⟨loan 20 0 10, 20, 0⟩), (1, ⟨loan 21 0 11, 21, 0⟩),
  (2, ⟨loan 22 0 12, 22, 0⟩), (3, ⟨wire 10 1 60, 0, 1⟩),
  (4, ⟨loan 0 1 12, 0, 1⟩), (5, ⟨wire 12 3 61, 1, 3⟩),
  (6, ⟨wire 3 12 62, 3, 1⟩), (7, ⟨loan 1 0 12, 1, 0⟩),
  (8, ⟨wire 11 1 70, 0, 1⟩), (9, ⟨loan 0 1 12, 0, 1⟩),
  (10, ⟨wire 12 0 71, 1, 0⟩), (11, ⟨loan 1 0 12, 1, 0⟩),
  (12, ⟨loan 0 20 10, 0, 20⟩), (13, ⟨loan 0 21 11, 0, 21⟩),
  (14, ⟨loan 0 22 12, 0, 22⟩)]
def commonScope : StaticRoll := ⟨[0, 1], commonBody, 3⟩
def laterScope : StaticRoll := ⟨[0, 1, 1], laterBody, 8⟩
def fixtureNullable (site : Address) : Bool := site == commonScope.site || site == laterScope.site
def laterInvocation : Body := ⟨⟨laterScope.site, []⟩, 8, 12⟩
def laterOrigins : List (Nat × Witness) := [
  (8, ⟨laterInvocation.identity, .accepted 8, []⟩),
  (9, ⟨laterInvocation.identity, .accepted 8, [.committed ⟨8, .send⟩, .accepted 9]⟩),
  (10, ⟨laterInvocation.identity, .accepted 8, [.committed ⟨8, .receive⟩, .accepted 10]⟩),
  (11, ⟨laterInvocation.identity, .accepted 8, [.committed ⟨8, .receive⟩, .accepted 11]⟩)]
def laterFinishes : List (Nat × FinishWitness) := [
  (8, ⟨laterInvocation.identity, ⟨11, .receive⟩, [.accepted 11, .committed ⟨11, .receive⟩]⟩),
  (9, ⟨laterInvocation.identity, ⟨11, .receive⟩, [.accepted 11, .committed ⟨11, .receive⟩]⟩),
  (10, ⟨laterInvocation.identity, ⟨10, .receive⟩, []⟩),
  (11, ⟨laterInvocation.identity, ⟨11, .receive⟩, []⟩)]
def zeroLater : Snapshot := ⟨laterScope, laterInvocation, 0, laterOrigins, laterFinishes,
  [⟨13, key 11, 0, 21⟩], [], false⟩
def fixtureLocation (resource : EndpointKey) : Location :=
  if resource = key 11 then .held 21 else .held 0
def fixtureSent (event : Nat) : Bool := event == 13

theorem fixture_uses_original_source_and_real_unique_issuance :
    originalPath fixtureSource fixtureRows = true ∧
    commonScope ∈ sourceRolls fixtureSource [] 0 ∧ laterScope ∈ sourceRolls fixtureSource [] 0 ∧
    strictlyLater fixtureSource commonScope laterScope = true := by decide

theorem real_head_departure_has_the_same_actual_affine_custody :
    acceptTransfer fixtureRows (key 11) 13 (.held 0) = some (.inFlight 13 0 21) ∧
    receiveTransfer fixtureRows (key 11) 13 (.inFlight 13 0 21) = some (.held 21) ∧
    fixtureLocation (key 11) = .held 21 := by decide

theorem a_zero_later_body_with_real_retired_head_passes_the_base_closure :
    zeroLater.check fixtureSource fixtureNullable fixtureRows commonScope 0
      fixtureLocation fixtureSent = true := by decide

theorem the_real_later_restoration_stays_visible_until_that_closure :
    9 ∈ originalFuture fixtureSource commonScope none ∧
    futureCatalogue fixtureRows (key 12) 1 (originalFuture fixtureSource commonScope none) = false ∧
    futureCatalogue fixtureRows (key 12) 1
      (remainingEvents fixtureSource fixtureNullable fixtureRows commonScope 0
        fixtureLocation fixtureSent [zeroLater] none) = true := by decide

theorem wrong_coordinator_or_unretired_actual_head_never_erases_the_restoration :
    zeroLater.check fixtureSource fixtureNullable fixtureRows commonScope 1
      fixtureLocation fixtureSent = false ∧
    zeroLater.check fixtureSource fixtureNullable fixtureRows commonScope 0
      (fun _ => .held 0) fixtureSent = false ∧
    zeroLater.check fixtureSource fixtureNullable fixtureRows commonScope 0
      fixtureLocation (fun _ => false) = false := by decide

theorem an_accepted_unreceived_later_request_is_not_a_closed_body :
    ({ zeroLater with word := [.accepted 8] }).check fixtureSource fixtureNullable
      fixtureRows commonScope 0 fixtureLocation fixtureSent = false := by decide

theorem an_earlier_retained_restoration_is_not_pruned_by_the_later_rule :
    strictlyLater fixtureSource laterScope commonScope = false ∧
    4 ∈ originalFuture fixtureSource laterScope none ∧
    futureCatalogue fixtureRows (key 12) 1
      (remainingEvents fixtureSource fixtureNullable fixtureRows laterScope 0
        fixtureLocation fixtureSent [zeroLater] none) = false := by decide

end Hibana.NullableLaterClosure
