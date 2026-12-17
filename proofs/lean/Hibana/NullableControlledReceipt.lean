import Hibana.NullableTerminalCustody

set_option autoImplicit false

namespace Hibana.NullableControlledReceipt
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody

/- A genuine outside wire receipt can carry a terminal cut checked by its
sender. The resource owner need not pretend that the sender's body entry was
its own origin. Source geometry, guarded transport acceptance, and the actual
receiver publication are separate checks.

The history below is proof-only. It records existing transport/publication
facts; it does not add a runtime certificate flag, completion credit or owner table.
The original selected Binding path and actual enclosing invocation are still
supplied by the existing checked expansion adapter. In particular a fresh
invocation is not identified with the old body merely by equal static rows.
-/

def originalPath (source : Source) (bindings : Rows) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.any fun path => decide (path.bindings = bindings)

theorem checked_rows_come_from_the_original_unique_issuance
    {source : Source} {bindings : Rows} (checked : originalPath source bindings = true) :
    ∃ normalized path, normalize source = some normalized ∧ path ∈ normalized.paths ∧
      path.bindings = bindings := by
  cases found : normalize source with
  | none => simp [originalPath, found] at checked
  | some normalized =>
      have membership : (normalized.paths.any fun path => decide (path.bindings = bindings)) = true :=
        by simpa only [originalPath, found] using checked
      obtain ⟨path, member, same⟩ := List.any_eq_true.mp membership
      exact ⟨normalized, path, rfl, member, of_decide_eq_true same⟩

/-- Derive the heads from the immutable source and selected original rows;
the caller cannot provide an empty head list. Construction checks every
original normalized path, so other route alternatives retain their heads. -/
def originalHeads (source : Source) (scope : StaticRoll) (bindings : Rows) : List Nat :=
  (bindings.filter fun row => contains scope row.1 &&
    (List.range scope.body.eventCount).all fun offset =>
      !source.before (scope.origin + offset) row.1).map Prod.fst

structure Seal where
  scope : StaticRoll
  coordinator : Nat
  event : Nat
  retirement : Retirement
  heads : List Retirement
  deriving Repr, DecidableEq

def Seal.bodyMatches (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (body : Body) : Bool :=
  decide (certificate.scope ∈ sourceRolls source [] 0) && nullable certificate.scope.site &&
    decide (body.identity.site = certificate.scope.site ∧ body.first = certificate.scope.origin ∧
      body.stop = certificate.scope.origin + certificate.scope.body.eventCount)

def Seal.wireGeometry (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) : Bool :=
  match row? bindings certificate.event with
  | none => false
  | some binding =>
      (match binding.message.payload with | .wire _ => true | .endpoint _ => false) &&
      decide (binding.message.sender ≠ binding.message.receiver ∧
        binding.senderActor = certificate.coordinator ∧
        binding.receiverActor = certificate.retirement.owner ∧
        certificate.coordinator ≠ certificate.retirement.owner) &&
      !repeats source certificate.event && !repeats source certificate.retirement.event &&
      prefixBefore source certificate.scope certificate.event && certificate.retirement.check bindings &&
      hardDepends source nullable bindings (.committed ⟨certificate.event, .receive⟩)
        (.accepted certificate.retirement.event)

def Seal.headCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (head : Nat) (departure : Retirement) : Bool :=
  decide (headCarrier bindings certificate.coordinator head = some departure.carrier ∧
      departure.owner = certificate.coordinator) && departure.check bindings &&
    !repeats source departure.event && prefixBefore source certificate.scope departure.event &&
    hardDepends source nullable bindings (.committed ⟨departure.event, .send⟩)
      (.accepted certificate.event) &&
    futureCatalogue bindings departure.carrier certificate.coordinator
      (futureSourceEvents source certificate.scope departure.event)

def Seal.headsCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) : Bool :=
  (originalHeads source certificate.scope bindings).all fun head =>
    certificate.heads.any (certificate.headCheck source nullable bindings head)

def sinksCompatible (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (finishes : List (Nat × FinishWitness)) : Bool :=
  (originalRows bindings body).all fun row =>
    match finishFor finishes row.1 with
    | none => false
    | some witness => witness.check source nullable bindings body owner (receivePoint row)

def Seal.check (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) : Bool :=
  originalPath source bindings && certificate.bodyMatches source nullable body &&
    certificate.wireGeometry source nullable bindings && certificate.headsCheck source nullable bindings &&
    rootedOrigins source nullable bindings body certificate.coordinator
      (originalHeads source certificate.scope bindings) origins &&
    sinksCompatible source nullable bindings body certificate.coordinator finishes

theorem every_original_head_has_a_real_hard_retirement_before_the_certificate
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    (checked : certificate.headsCheck source nullable bindings = true)
    {head : Nat} (member : head ∈ originalHeads source certificate.scope bindings) :
    ∃ departure, departure ∈ certificate.heads ∧ departure.check bindings = true ∧
      repeats source departure.event = false ∧
      hardDepends source nullable bindings (.committed ⟨departure.event, .send⟩)
        (.accepted certificate.event) = true ∧
      futureCatalogue bindings departure.carrier certificate.coordinator
        (futureSourceEvents source certificate.scope departure.event) = true := by
  obtain ⟨departure, present, valid⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp checked head member)
  simp only [Seal.headCheck, Bool.and_eq_true_iff] at valid
  have nonrepeating : repeats source departure.event = false := by
    cases value : repeats source departure.event <;> simp_all
  exact ⟨departure, present, valid.1.1.1.1.2, nonrepeating, valid.1.2, valid.2⟩

theorem the_checked_wire_is_nonrepeatable_and_precedes_the_same_resource_departure
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    (checked : certificate.wireGeometry source nullable bindings = true) :
    repeats source certificate.event = false ∧ repeats source certificate.retirement.event = false ∧
      certificate.retirement.check bindings = true ∧
      hardDepends source nullable bindings (.committed ⟨certificate.event, .receive⟩)
        (.accepted certificate.retirement.event) = true := by
  cases found : row? bindings certificate.event with
  | none => simp [Seal.wireGeometry, found] at checked
  | some binding =>
      simp only [Seal.wireGeometry, found, Bool.and_eq_true_iff] at checked
      have wireNonrepeating : repeats source certificate.event = false := by
        cases value : repeats source certificate.event <;> simp_all
      have departureNonrepeating : repeats source certificate.retirement.event = false := by
        cases value : repeats source certificate.retirement.event <;> simp_all
      exact ⟨wireNonrepeating, departureNonrepeating, checked.1.2, checked.2⟩

/-- A good last certificate cannot waive a different earlier R transfer. The
constructor applies this coverage check to all actual later departures. -/
def departuresCovered (source : Source) (scope : StaticRoll) (bindings : Rows)
    (resource : EndpointKey) (owner : Nat) (certificates : List Seal)
    (nullable : Address → Bool) (body : Body) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) : Bool :=
  bindings.all fun row =>
    if row.2.message.payload = .endpoint resource ∧ row.2.senderActor = owner ∧
        prefixBefore source scope row.1 = true then
      certificates.any fun certificate => decide (certificate.scope = scope ∧ certificate.retirement.event = row.1 ∧
        certificate.retirement.carrier = resource ∧ certificate.retirement.owner = owner) &&
          certificate.wireGeometry source nullable bindings &&
          certificate.check source nullable bindings body origins finishes
    else true

theorem each_later_departure_keeps_its_own_received_certificate_dependency
    {source : Source} {scope : StaticRoll} {bindings : Rows} {resource : EndpointKey}
    {owner : Nat} {certificates : List Seal} {nullable : Address → Bool}
    {body : Body} {origins : List (Nat × Witness)} {finishes : List (Nat × FinishWitness)}
    (checked : departuresCovered source scope bindings resource owner certificates nullable
      body origins finishes = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (payload : row.2.message.payload = .endpoint resource)
    (sender : row.2.senderActor = owner) (later : prefixBefore source scope row.1 = true) :
    ∃ certificate, certificate ∈ certificates ∧ certificate.retirement.event = row.1 ∧
      certificate.check source nullable bindings body origins finishes = true ∧
      hardDepends source nullable bindings (.committed ⟨certificate.event, .receive⟩)
        (.accepted row.1) = true := by
  have test := List.all_eq_true.mp checked row present
  simp only [payload, sender, later, and_self, ↓reduceIte] at test
  obtain ⟨certificate, member, good⟩ := List.any_eq_true.mp test
  have facts := Bool.and_eq_true_iff.mp good
  have initial := Bool.and_eq_true_iff.mp facts.1
  have geometry := the_checked_wire_is_nonrepeatable_and_precedes_the_same_resource_departure initial.2
  have identity : certificate.scope = scope ∧ certificate.retirement.event = row.1 ∧
      certificate.retirement.carrier = resource ∧ certificate.retirement.owner = owner :=
    of_decide_eq_true initial.1
  exact ⟨certificate, member, identity.2.1, facts.2,
    by simpa [identity.2.1] using geometry.2.2.2⟩

/- The relay is deliberately not a protocol-completion model. Current-body
history remains the existing checked body history. Actual accepted certificate and
actual receive/publication are separate constructors. The accepted certificate
captures an ordinary terminal check, and receives cannot invent acceptance.
The sender's unpublished body-plan observation comes from the existing
pending/prepared kernel scan, not a user-supplied progress mode. -/
inductive Record where
  | body (point : Point)
  | accepted
  | received
  | published
  deriving Repr, DecidableEq

def bodyWord : List Record → List Point
  | [] => []
  | .body point :: prior => point :: bodyWord prior
  | _ :: prior => bodyWord prior

def Seal.acceptanceCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (location : EndpointKey → Location)
    (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness))
    (word : List Point) (unpublished : Bool) : Bool :=
  certificate.check source nullable bindings body origins finishes &&
    NullableTerminalClosure.closed source nullable bindings body certificate.coordinator
      (originalHeads source certificate.scope bindings) location origins finishes word unpublished

inductive Relay (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (location : EndpointKey → Location)
    (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness)) :
    List Record → Prop where
  | empty : Relay certificate source nullable bindings body location origins finishes []
  | body {prior : List Record} {point : Point}
      (history : Relay certificate source nullable bindings body location origins finishes prior)
      (ready : NullableHardOrigins.ready source nullable bindings body (bodyWord prior) point = true) :
      Relay certificate source nullable bindings body location origins finishes (.body point :: prior)
  | accept {prior : List Record} {unpublished : Bool}
      (history : Relay certificate source nullable bindings body location origins finishes prior)
      (fresh : Record.accepted ∉ prior)
      (checked : certificate.acceptanceCheck source nullable bindings body location origins finishes
        (bodyWord prior) unpublished = true) :
      Relay certificate source nullable bindings body location origins finishes (.accepted :: prior)
  | receive {prior : List Record}
      (history : Relay certificate source nullable bindings body location origins finishes prior)
      (accepted : Record.accepted ∈ prior) :
      Relay certificate source nullable bindings body location origins finishes (.received :: prior)
  | publish {prior : List Record}
      (history : Relay certificate source nullable bindings body location origins finishes prior)
      (accepted : Record.accepted ∈ prior) :
      Relay certificate source nullable bindings body location origins finishes (.published :: prior)

theorem relay_preserves_the_actual_body_history
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : Relay certificate source nullable bindings body location origins finishes trace) :
    NullableHardOrigins.History source nullable bindings body (bodyWord trace) := by
  induction history with
  | empty => exact .empty
  | body _ ready ih => exact .step ih ready
  | accept _ _ _ ih | receive _ _ ih | publish _ _ ih => exact ih

theorem actual_receipt_requires_the_actual_transport_acceptance
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : Relay certificate source nullable bindings body location origins finishes trace)
    (received : Record.received ∈ trace) : Record.accepted ∈ trace := by
  induction history with
  | empty => simp at received
  | body _ _ ih | publish _ _ ih =>
      exact List.mem_cons_of_mem _ (ih (by simpa using received))
  | accept => exact List.mem_cons_self
  | receive _ accepted _ => exact List.mem_cons_of_mem _ accepted

theorem accepted_certificate_retains_the_exact_checked_sender_cut
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : Relay certificate source nullable bindings body location origins finishes trace)
    (accepted : Record.accepted ∈ trace) :
    ∃ word unpublished, NullableHardOrigins.History source nullable bindings body word ∧
      certificate.acceptanceCheck source nullable bindings body location origins finishes word unpublished = true ∧
      ∀ point ∈ word, point ∈ bodyWord trace := by
  induction history with
  | empty => simp at accepted
  | @body prior point old ready ih =>
      obtain ⟨word, unpublished, bodyHistory, checked, preserved⟩ := ih (by simpa using accepted)
      exact ⟨word, unpublished, bodyHistory, checked,
        fun p member => List.mem_cons_of_mem _ (preserved p member)⟩
  | @accept prior unpublished old fresh checked ih =>
      exact ⟨bodyWord prior, unpublished, relay_preserves_the_actual_body_history old,
        checked, fun _ member => member⟩
  | receive _ _ ih | publish _ _ ih => exact ih (by simpa using accepted)

theorem a_received_certificate_carries_no_accepted_unreceived_body_input
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : Relay certificate source nullable bindings body location origins finishes trace)
    (received : Record.received ∈ trace) :
    ∃ word unpublished, certificate.acceptanceCheck source nullable bindings body location
        origins finishes word unpublished = true ∧
      (∀ point ∈ word, point ∈ bodyWord trace) ∧
      ∀ row ∈ bindings, originalBodyDomain body row.1 = true →
        seen word (entryPoint row) = true → seen (bodyWord trace) (receivePoint row) = true := by
  obtain ⟨word, unpublished, bodyHistory, checked, preserved⟩ :=
    accepted_certificate_retains_the_exact_checked_sender_cut history
      (actual_receipt_requires_the_actual_transport_acceptance history received)
  refine ⟨word, unpublished, checked, preserved, ?_⟩
  intro row present inside accepted
  have actual := NullableTerminalClosure.a_closed_ancestor_has_no_accepted_unreceived_body_message
    bodyHistory (Bool.and_eq_true_iff.mp checked).2 present inside accepted
  exact decide_eq_true (preserved _ (of_decide_eq_true actual))

theorem unpublished_body_or_fresh_reset_evidence_rejects_certificate_acceptance
    (certificate : Seal) (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (location : EndpointKey → Location) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) (word : List Point) :
    certificate.acceptanceCheck source nullable bindings body location origins finishes word true = false := by
  simp [Seal.acceptanceCheck, NullableTerminalClosure.closed]

/-- A genuinely fresh invocation gets a fresh body history. Old certificate/body
bits do not seed it. Actual retired affine carriers and the full root paths
therefore exclude every entry, including a remote first input. Custody02
separately preserves these unavailable carriers under the checked complete
future transfer catalogue. -/
theorem the_received_certificate_does_not_supply_credit_to_a_later_fresh_invocation
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {oldWord newWord : List Point}
    {unpublished : Bool}
    (checked : certificate.acceptanceCheck source nullable bindings body location origins finishes
      oldWord unpublished = true)
    (fresh : RetiredHistory source nullable bindings body certificate.coordinator
      (originalHeads source certificate.scope bindings) location newWord)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    seen newWord (entryPoint row) = false := by
  have cut := (Bool.and_eq_true_iff.mp checked).2
  simp only [NullableTerminalClosure.closed, Bool.and_eq_true_iff] at cut
  exact actual_head_retirement_prevents_a_new_body_invocation fresh
    cut.1.1.2 cut.1.2 present inside

def receiverPermit (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) (trace : List Record) : Bool :=
  certificate.check source nullable bindings body origins finishes && decide (Record.received ∈ trace)

theorem an_accepted_or_published_but_unreceived_certificate_grants_no_permission
    (certificate : Seal) (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness)) :
    receiverPermit certificate source nullable bindings body origins finishes [.accepted] = false ∧
    receiverPermit certificate source nullable bindings body origins finishes [.published, .accepted] = false := by
  simp [receiverPermit]

/- The exact three-bootstrap minimum source shared with the Rust fixture.
All loans are real Endpoint values; the reply sink12 permits one original
Stop future to wait while the independent real Reply is received. -/
private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver resource : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key resource)⟩

def fixtureBody : Source := .seq (.send (wire 10 11 100)) (.send (wire 11 12 101))
def fixtureBoot : Source := .seq (.send (loan 20 0 10))
  (.seq (.send (loan 21 1 11)) (.send (loan 22 0 12)))
def fixtureReturns : Source := .par (.send (loan 1 21 11)) (.send (loan 0 22 12))
def fixtureSource : Source := .seq fixtureBoot (.seq (.roll fixtureBody)
  (.seq (.send (loan 0 20 10)) (.seq (.send (wire 0 11 102)) fixtureReturns)))
def fixtureRows : Rows := [
  (0, ⟨loan 20 0 10, 20, 0⟩), (1, ⟨loan 21 1 11, 21, 1⟩),
  (2, ⟨loan 22 0 12, 22, 0⟩), (3, ⟨wire 10 11 100, 0, 1⟩),
  (4, ⟨wire 11 12 101, 1, 0⟩), (5, ⟨loan 0 20 10, 0, 20⟩),
  (6, ⟨wire 0 11 102, 0, 1⟩), (7, ⟨loan 1 21 11, 1, 21⟩),
  (8, ⟨loan 0 22 12, 0, 22⟩)]
def fixtureScope : StaticRoll := ⟨[0, 1], fixtureBody, 3⟩
def fixtureInvocation : Body := ⟨⟨[0, 1], []⟩, 3, 5⟩
def fixtureNullable (site : Address) : Bool := site == [0, 1]
def fixtureSeal : Seal := ⟨fixtureScope, 0, 6, ⟨7, key 11, 1, 21⟩,
  [⟨5, key 10, 0, 20⟩]⟩
def fixtureOrigins : List (Nat × Witness) := [
  (3, ⟨fixtureInvocation.identity, .accepted 3, []⟩),
  (4, ⟨fixtureInvocation.identity, .accepted 3, [.committed ⟨3, .receive⟩, .accepted 4]⟩)]
def fixtureFinishes : List (Nat × FinishWitness) := [
  (3, ⟨fixtureInvocation.identity, ⟨4, .receive⟩, [.accepted 4, .committed ⟨4, .receive⟩]⟩),
  (4, ⟨fixtureInvocation.identity, ⟨4, .receive⟩, []⟩)]
def fixtureLocation (resource : EndpointKey) : Location :=
  if resource = key 10 then .held 20 else .held 0

theorem the_minimum_fixture_keeps_original_issuance_and_physical_bindings :
    normalize fixtureSource = some ⟨[⟨key 10, 20⟩, ⟨key 11, 21⟩, ⟨key 12, 22⟩],
      [⟨[], fixtureRows⟩]⟩ ∧ originalHeads fixtureSource fixtureScope fixtureRows = [3] := by decide

theorem the_remote_terminal_fixture_has_the_explicit_new_certificate :
    fixtureSeal.check fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureOrigins fixtureFinishes = true := by decide

theorem true_zero_can_accept_the_real_certificate_only_after_actual_head_retirement :
    fixtureSeal.acceptanceCheck fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes [] false = true ∧
    fixtureSeal.acceptanceCheck fixtureSource fixtureNullable fixtureRows fixtureInvocation
      (fun _ => .held 0) fixtureOrigins fixtureFinishes [] false = false := by decide

def completedFixtureWord : List Point := [
  .committed ⟨4, .receive⟩, .committed ⟨4, .send⟩, .accepted 4,
  .committed ⟨3, .receive⟩, .committed ⟨3, .send⟩, .accepted 3]

theorem a_real_reply_closes_positive_work_but_queued_work_does_not :
    fixtureSeal.acceptanceCheck fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes completedFixtureWord false = true ∧
    fixtureSeal.acceptanceCheck fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes [.accepted 3] false = false ∧
    fixtureSeal.acceptanceCheck fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes
        [.accepted 4, .committed ⟨3, .receive⟩, .committed ⟨3, .send⟩, .accepted 3] false = false := by decide

theorem old_complete_rows_do_not_cover_an_unpublished_fresh_attempt :
    fixtureSeal.acceptanceCheck fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes completedFixtureWord true = false := by decide

theorem wrong_resource_and_unreceived_wire_are_rejected :
    ({ fixtureSeal with retirement := ⟨7, key 12, 1, 21⟩ }).check fixtureSource fixtureNullable
      fixtureRows fixtureInvocation fixtureOrigins fixtureFinishes = false ∧
    receiverPermit fixtureSeal fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureOrigins fixtureFinishes [.accepted] = false ∧
    receiverPermit fixtureSeal fixtureSource fixtureNullable fixtureRows fixtureInvocation
      fixtureOrigins fixtureFinishes [.received, .accepted] = true := by decide

def repeatSource : Source := .seq fixtureBoot (.seq (.roll fixtureBody)
  (.seq (.send (loan 0 20 10)) (.seq (.roll (.send (wire 0 11 102))) fixtureReturns)))
def parallelSealSource : Source := .seq fixtureBoot (.seq (.roll fixtureBody)
  (.seq (.par (.send (loan 0 20 10)) (.send (wire 0 11 102))) fixtureReturns))

theorem an_old_repeatable_certificate_and_a_parallel_head_retirement_are_not_certificates :
    fixtureSeal.wireGeometry repeatSource fixtureNullable fixtureRows = false ∧
    fixtureSeal.headsCheck parallelSealSource fixtureNullable fixtureRows = false := by decide

end Hibana.NullableControlledReceipt
