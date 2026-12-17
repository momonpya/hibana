import Hibana.NullableFutureCatalogue

set_option autoImplicit false

namespace Hibana.NullableControlledAlternatives
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableHardOrigins NullableTerminalCut NullableTerminalCustody NullableControlledReceipt
open NullableFutureCatalogue

/- A nonrepeating head return may occur in each arm of an earlier closing
route. No single row is mandatory in the joined wire's raw route context.
Construction must therefore cover every original normalized path; runtime
must use a real selected SEND commit, never just one possible source row.

Current receipts and retirement SEND rows belong to one actual normalized
path. Potential body heads and future transfers range over every original
normalized path. A selected body arm cannot hide a different future head,
and an absent row in this path cannot erase a restoring alternative.
-/

def headCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (current potential : Rows) (head : Nat) (departure : Retirement) : Bool :=
  decide (headCarrier potential certificate.coordinator head = some departure.carrier ∧
      departure.owner = certificate.coordinator) && departure.check current &&
    !repeats source departure.event && prefixBefore source certificate.scope departure.event &&
    hardDepends source nullable current (.committed ⟨departure.event, .send⟩)
      (.accepted certificate.event) &&
    potentialCatalogue source departure.carrier certificate.coordinator
      (futureSourceEvents source certificate.scope departure.event)

def headsCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (current : Rows) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      (originalHeads source certificate.scope path.bindings).all fun head =>
        certificate.heads.any (headCheck certificate source nullable current path.bindings head)

def sealCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) : Bool :=
  originalPath source bindings && certificate.bodyMatches source nullable body &&
    certificate.wireGeometry source nullable bindings && headsCheck certificate source nullable bindings &&
    rootedOrigins source nullable bindings body certificate.coordinator
      (originalHeads source certificate.scope bindings) origins &&
    sinksCompatible source nullable bindings body certificate.coordinator finishes

theorem every_potential_head_has_a_current_path_retirement_and_complete_future_catalogue
    {certificate : Seal} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {head : Nat}
    (checked : headsCheck certificate source nullable current = true)
    (original : originalPath source potential = true)
    (member : head ∈ originalHeads source certificate.scope potential) :
    ∃ departure, departure ∈ certificate.heads ∧
      headCheck certificate source nullable current potential head departure = true := by
  obtain ⟨normalized, path, found, present, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path =>
      (originalHeads source certificate.scope path.bindings).all fun head =>
        certificate.heads.any (headCheck certificate source nullable current path.bindings head)) = true :=
    by simpa [headsCheck, found] using checked
  have selected := List.all_eq_true.mp paths path present
  rw [same] at selected
  exact List.any_eq_true.mp (List.all_eq_true.mp selected head member)

theorem a_checked_head_uses_the_actual_full_key_and_nonrepeatable_send
    {certificate : Seal} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {head : Nat} {departure : Retirement}
    (checked : headCheck certificate source nullable current potential head departure = true) :
    headCarrier potential certificate.coordinator head = some departure.carrier ∧
      departure.owner = certificate.coordinator ∧ departure.check current = true ∧
      repeats source departure.event = false ∧
      hardDepends source nullable current (.committed ⟨departure.event, .send⟩)
        (.accepted certificate.event) = true ∧
      potentialCatalogue source departure.carrier certificate.coordinator
        (futureSourceEvents source certificate.scope departure.event) = true := by
  simp only [headCheck, Bool.and_eq_true_iff] at checked
  have key : headCarrier potential certificate.coordinator head = some departure.carrier ∧
      departure.owner = certificate.coordinator := of_decide_eq_true checked.1.1.1.1.1
  have once : repeats source departure.event = false := by
    cases value : repeats source departure.event <;> simp_all
  exact ⟨key.1, key.2, checked.1.1.1.1.2, once, checked.1.2, checked.2⟩

def coveredDepartures (source : Source) (scope : StaticRoll) (bindings : Rows)
    (resource : EndpointKey) (owner : Nat) (certificates : List Seal)
    (nullable : Address → Bool) (body : Body) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) : Bool :=
  bindings.all fun row =>
    if row.2.message.payload = .endpoint resource ∧ row.2.senderActor = owner ∧
        prefixBefore source scope row.1 = true then
      certificates.any fun certificate => decide (certificate.scope = scope ∧
        certificate.retirement.event = row.1 ∧ certificate.retirement.carrier = resource ∧
        certificate.retirement.owner = owner) && certificate.wireGeometry source nullable bindings &&
        sealCheck certificate source nullable bindings body origins finishes
    else true

theorem every_escaping_departure_keeps_its_own_checked_received_wire
    {source : Source} {scope : StaticRoll} {bindings : Rows} {resource : EndpointKey}
    {owner : Nat} {certificates : List Seal} {nullable : Address → Bool}
    {body : Body} {origins : List (Nat × Witness)} {finishes : List (Nat × FinishWitness)}
    (checked : coveredDepartures source scope bindings resource owner certificates nullable
      body origins finishes = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (payload : row.2.message.payload = .endpoint resource)
    (sender : row.2.senderActor = owner) (later : prefixBefore source scope row.1 = true) :
    ∃ certificate, certificate ∈ certificates ∧ certificate.retirement.event = row.1 ∧
      sealCheck certificate source nullable bindings body origins finishes = true ∧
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

structure Package where
  bindings : Rows
  certificates : List Seal
  origins : List (Nat × Witness)
  finishes : List (Nat × FinishWitness)
  deriving Repr, DecidableEq

def Package.check (package : Package) (source : Source) (nullable : Address → Bool)
    (scope : StaticRoll) (body : Body) (resource : EndpointKey) (owner : Nat)
    (bindings : Rows) : Bool :=
  decide (package.bindings = bindings) &&
    coveredDepartures source scope bindings resource owner package.certificates nullable
      body package.origins package.finishes

def everyOriginalPath (source : Source) (nullable : Address → Bool) (scope : StaticRoll)
    (body : Body) (resource : EndpointKey) (owner : Nat) (packages : List Package) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      packages.any fun package =>
        package.check source nullable scope body resource owner path.bindings

theorem every_original_normalized_path_has_its_own_complete_certificate
    {source : Source} {nullable : Address → Bool} {scope : StaticRoll} {body : Body}
    {resource : EndpointKey} {owner : Nat} {packages : List Package}
    {normalized : Normalization} {path : NormalizedPath}
    (checked : everyOriginalPath source nullable scope body resource owner packages = true)
    (original : normalize source = some normalized) (present : path ∈ normalized.paths) :
    ∃ package, package ∈ packages ∧ package.bindings = path.bindings ∧
      coveredDepartures source scope path.bindings resource owner package.certificates nullable
        body package.origins package.finishes = true := by
  have all : (normalized.paths.all fun path => packages.any fun package =>
      package.check source nullable scope body resource owner path.bindings) = true := by
    simpa [everyOriginalPath, original] using checked
  obtain ⟨package, member, good⟩ := List.any_eq_true.mp (List.all_eq_true.mp all path present)
  have fields := Bool.and_eq_true_iff.mp good
  exact ⟨package, member, of_decide_eq_true fields.1, fields.2⟩

theorem one_good_route_arm_cannot_supply_an_uncovered_arms_departure
    {source : Source} {nullable : Address → Bool} {scope : StaticRoll} {body : Body}
    {resource : EndpointKey} {owner : Nat} {packages : List Package}
    {normalized : Normalization} {path : NormalizedPath} {row : Nat × Binding}
    (checked : everyOriginalPath source nullable scope body resource owner packages = true)
    (original : normalize source = some normalized) (present : path ∈ normalized.paths)
    (actual : row ∈ path.bindings) (payload : row.2.message.payload = .endpoint resource)
    (sender : row.2.senderActor = owner) (later : prefixBefore source scope row.1 = true) :
    ∃ package certificate, package ∈ packages ∧ package.bindings = path.bindings ∧
      certificate ∈ package.certificates ∧ certificate.retirement.event = row.1 ∧
      sealCheck certificate source nullable path.bindings body package.origins package.finishes = true ∧
      hardDepends source nullable path.bindings (.committed ⟨certificate.event, .receive⟩)
        (.accepted row.1) = true := by
  obtain ⟨package, member, same, coverage⟩ :=
    every_original_normalized_path_has_its_own_complete_certificate checked original present
  obtain ⟨certificate, found, event, valid, edge⟩ :=
    every_escaping_departure_keeps_its_own_checked_received_wire coverage
      actual payload sender later
  exact ⟨package, certificate, member, same, found, event, valid, edge⟩

def actualHead (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (head : Nat) (departure : Retirement) (word : List Point) : Bool :=
  headCheck certificate source nullable bindings bindings head departure &&
    seen word (.committed ⟨departure.event, .send⟩)

theorem an_actual_selected_head_row_keeps_the_full_original_retirement_check
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {head : Nat} {departure : Retirement} {word : List Point}
    (checked : actualHead certificate source nullable bindings head departure word = true) :
    headCheck certificate source nullable bindings bindings head departure = true ∧
      .committed ⟨departure.event, .send⟩ ∈ word := by
  have fields := Bool.and_eq_true_iff.mp checked
  exact ⟨fields.1, of_decide_eq_true fields.2⟩

theorem no_actual_selected_send_means_no_retirement_permission
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {head : Nat} {departure : Retirement} {word : List Point}
    (absent : .committed ⟨departure.event, .send⟩ ∉ word) :
    actualHead certificate source nullable bindings head departure word = false := by
  simp [actualHead, seen, absent]

/-- The real accepted retirement is the first transition. The suffix keeps
each later full-key transfer on an original normalized Binding path. The
source/once-only boundary supplies membership in futureSourceEvents, as in
NullableFutureCatalogue; this proposition is not a runtime progress field. -/
def RetirementSuffix (source : Source) (scope : StaticRoll) (current : Rows)
    (departure : Retirement) (final : Location) : Prop :=
  ∃ sent, acceptTransfer current departure.carrier departure.event (.held departure.owner) = some sent ∧
    OriginalSuffix source departure.carrier
      (futureSourceEvents source scope departure.event) sent final

theorem the_actual_retirement_and_all_possible_future_transfers_keep_a_head_unavailable
    {certificate : Seal} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {head : Nat} {departure : Retirement} {final : Location}
    (checked : headCheck certificate source nullable current potential head departure = true)
    (history : RetirementSuffix source certificate.scope current departure final) :
    carrierCanPublish final certificate.coordinator = false := by
  obtain ⟨_carrier, owner, real, _once, _edge, catalogue⟩ :=
    a_checked_head_uses_the_actual_full_key_and_nonrepeatable_send checked
  have different : departure.receiver ≠ certificate.coordinator := by
    cases found : row? current departure.event with
    | none => simp [Retirement.check, found] at real
    | some binding =>
        have facts : departure.owner ≠ departure.receiver ∧
            binding.message.payload = .endpoint departure.carrier ∧
            binding.senderActor = departure.owner ∧ binding.receiverActor = departure.receiver :=
          of_decide_eq_true (by simpa [Retirement.check, found] using real)
        simpa [owner] using Ne.symm facts.1
  have awayCheck : checkedDeparture departure current certificate.coordinator = true := by
    simp [checkedDeparture, real, different]
  have moves := a_checked_third_party_departure_keeps_the_same_value_away awayCheck
  obtain ⟨sent, actual, suffix⟩ := history
  have same : sent = .inFlight departure.event departure.owner departure.receiver :=
    Option.some.inj (actual.symm.trans moves.1)
  subst sent
  exact no_future_original_transfer_reenables_the_excluded_actor catalogue moves.2.2.1 suffix

theorem every_original_future_body_path_keeps_all_its_entry_carriers_retired
    {certificate : Seal} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {location : EndpointKey → Location}
    (checked : headsCheck certificate source nullable current = true)
    (original : originalPath source potential = true)
    (actual : ∀ departure ∈ certificate.heads,
      RetirementSuffix source certificate.scope current departure (location departure.carrier)) :
    allHeadsRetired potential certificate.coordinator
      (originalHeads source certificate.scope potential) location = true := by
  apply List.all_eq_true.mpr
  intro head member
  obtain ⟨departure, present, good⟩ :=
    every_potential_head_has_a_current_path_retirement_and_complete_future_catalogue
      checked original member
  have fields := a_checked_head_uses_the_actual_full_key_and_nonrepeatable_send good
  have retired := the_actual_retirement_and_all_possible_future_transfers_keep_a_head_unavailable
    good (actual departure present)
  simp [fields.1, retired]

theorem an_alternative_fresh_body_cannot_reuse_the_old_selected_arms_head_credit
    {certificate : Seal} {source : Source} {nullable : Address → Bool}
    {current potential : Rows} {body : Body} {location : EndpointKey → Location}
    {origins : List (Nat × Witness)} {word : List Point}
    (checked : headsCheck certificate source nullable current = true)
    (original : originalPath source potential = true)
    (actual : ∀ departure ∈ certificate.heads,
      RetirementSuffix source certificate.scope current departure (location departure.carrier))
    (rooted : rootedOrigins source nullable potential body certificate.coordinator
      (originalHeads source certificate.scope potential) origins = true)
    (fresh : RetiredHistory source nullable potential body certificate.coordinator
      (originalHeads source certificate.scope potential) location word)
    {row : Nat × Binding} (present : row ∈ potential)
    (inside : originalBodyDomain body row.1 = true) :
    seen word (entryPoint row) = false :=
  actual_head_retirement_prevents_a_new_body_invocation fresh
    (every_original_future_body_path_keeps_all_its_entry_carriers_retired checked original actual)
    rooted present inside

/-- The sender still checks the complete current invocation cut. Replacing
only the future catalogue does not replace, weaken, or synthesize receipts. -/
def acceptanceCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (location : EndpointKey → Location)
    (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness))
    (word : List Point) (unpublished : Bool) : Bool :=
  sealCheck certificate source nullable bindings body origins finishes &&
    NullableTerminalClosure.closed source nullable bindings body certificate.coordinator
      (originalHeads source certificate.scope bindings) location origins finishes word unpublished

inductive CheckedRelay (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (location : EndpointKey → Location)
    (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness)) :
    List Record → Prop where
  | empty : CheckedRelay certificate source nullable bindings body location origins finishes []
  | body {prior : List Record} {point : Point}
      (history : CheckedRelay certificate source nullable bindings body location origins finishes prior)
      (ready : NullableHardOrigins.ready source nullable bindings body (bodyWord prior) point = true) :
      CheckedRelay certificate source nullable bindings body location origins finishes (.body point :: prior)
  | accept {prior : List Record} {unpublished : Bool}
      (history : CheckedRelay certificate source nullable bindings body location origins finishes prior)
      (fresh : Record.accepted ∉ prior)
      (checked : acceptanceCheck certificate source nullable bindings body location origins finishes
        (bodyWord prior) unpublished = true) :
      CheckedRelay certificate source nullable bindings body location origins finishes (.accepted :: prior)
  | receive {prior : List Record}
      (history : CheckedRelay certificate source nullable bindings body location origins finishes prior)
      (accepted : Record.accepted ∈ prior) :
      CheckedRelay certificate source nullable bindings body location origins finishes (.received :: prior)
  | publish {prior : List Record}
      (history : CheckedRelay certificate source nullable bindings body location origins finishes prior)
      (accepted : Record.accepted ∈ prior) :
      CheckedRelay certificate source nullable bindings body location origins finishes (.published :: prior)

theorem path_relay_keeps_every_actual_body_point
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : CheckedRelay certificate source nullable bindings body location origins finishes trace) :
    NullableHardOrigins.History source nullable bindings body (bodyWord trace) := by
  induction history with
  | empty => exact .empty
  | body _ ready ih => exact .step ih ready
  | accept _ _ _ ih | receive _ _ ih | publish _ _ ih => exact ih

theorem path_receipt_cannot_invent_an_acceptance
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : CheckedRelay certificate source nullable bindings body location origins finishes trace)
    (received : Record.received ∈ trace) : Record.accepted ∈ trace := by
  induction history with
  | empty => simp at received
  | body _ _ ih | publish _ _ ih =>
      exact List.mem_cons_of_mem _ (ih (by simpa using received))
  | accept => exact List.mem_cons_self
  | receive _ accepted _ => exact List.mem_cons_of_mem _ accepted

theorem a_path_acceptance_retains_its_exact_current_sender_cut
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : CheckedRelay certificate source nullable bindings body location origins finishes trace)
    (accepted : Record.accepted ∈ trace) :
    ∃ word unpublished, NullableHardOrigins.History source nullable bindings body word ∧
      acceptanceCheck certificate source nullable bindings body location origins finishes word unpublished = true ∧
      ∀ point ∈ word, point ∈ bodyWord trace := by
  induction history with
  | empty => simp at accepted
  | @body prior point old ready ih =>
      obtain ⟨word, unpublished, bodyHistory, checked, preserved⟩ := ih (by simpa using accepted)
      exact ⟨word, unpublished, bodyHistory, checked,
        fun p member => List.mem_cons_of_mem _ (preserved p member)⟩
  | @accept prior unpublished old fresh checked ih =>
      exact ⟨bodyWord prior, unpublished, path_relay_keeps_every_actual_body_point old,
        checked, fun _ member => member⟩
  | receive _ _ ih | publish _ _ ih => exact ih (by simpa using accepted)

theorem a_path_receipt_still_carries_no_accepted_unreceived_body_message
    {certificate : Seal} {source : Source} {nullable : Address → Bool} {bindings : Rows}
    {body : Body} {location : EndpointKey → Location} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {trace : List Record}
    (history : CheckedRelay certificate source nullable bindings body location origins finishes trace)
    (received : Record.received ∈ trace) :
    ∃ word unpublished, acceptanceCheck certificate source nullable bindings body location
        origins finishes word unpublished = true ∧
      (∀ point ∈ word, point ∈ bodyWord trace) ∧
      ∀ row ∈ bindings, originalBodyDomain body row.1 = true →
        seen word (entryPoint row) = true → seen (bodyWord trace) (receivePoint row) = true := by
  obtain ⟨word, unpublished, bodyHistory, checked, preserved⟩ :=
    a_path_acceptance_retains_its_exact_current_sender_cut history
      (path_receipt_cannot_invent_an_acceptance history received)
  refine ⟨word, unpublished, checked, preserved, ?_⟩
  intro row present inside accepted
  have actual := NullableTerminalClosure.a_closed_ancestor_has_no_accepted_unreceived_body_message
    bodyHistory (Bool.and_eq_true_iff.mp checked).2 present inside accepted
  exact decide_eq_true (preserved _ (of_decide_eq_true actual))

theorem alternative_coverage_never_waives_unpublished_body_or_fresh_reset_evidence
    (certificate : Seal) (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (location : EndpointKey → Location) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) (word : List Point) :
    acceptanceCheck certificate source nullable bindings body location origins finishes word true = false := by
  simp [acceptanceCheck, NullableTerminalClosure.closed]

def receiverCheck (certificate : Seal) (source : Source) (nullable : Address → Bool)
    (bindings : Rows) (body : Body) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) (trace : List Record) : Bool :=
  sealCheck certificate source nullable bindings body origins finishes && decide (Record.received ∈ trace)

theorem publication_without_actual_receipt_still_grants_no_receiver_permission
    (certificate : Seal) (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness)) :
    receiverCheck certificate source nullable bindings body origins finishes [.accepted] = false ∧
    receiverCheck certificate source nullable bindings body origins finishes [.published, .accepted] = false := by
  simp [receiverCheck]

/-- Runtime uses a sink from its checked current Binding path and an actual
commit in that invocation. Construction may enumerate future alternatives;
runtime may neither predict that choice nor reuse an unselected old row. -/
def selectedSink (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (row : Nat × Binding) (witness : FinishWitness)
    (word : List Point) : Bool :=
  witness.check source nullable bindings body owner (receivePoint row) &&
    seen word (.committed witness.sink)

theorem an_actual_selected_sink_carries_the_original_body_receipt
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {row : Nat × Binding} {witness : FinishWitness} {word : List Point}
    (history : NullableHardOrigins.History source nullable bindings body word)
    (checked : selectedSink source nullable bindings body owner row witness word = true) :
    seen word (receivePoint row) = true := by
  have fields := Bool.and_eq_true_iff.mp checked
  have path := (Bool.and_eq_true_iff.mp fields.1).2
  exact hard_path_preserves_actual_observation
    (admitted_history_preserves_exact_required_body_edges history) path fields.2

theorem an_unselected_sink_row_cannot_supply_old_credit
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {row : Nat × Binding} {witness : FinishWitness} {word : List Point}
    (absent : actor? bindings (.committed witness.sink) = none) :
    selectedSink source nullable bindings body owner row witness word = false := by
  simp [selectedSink, FinishWitness.check, absent]

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver resource : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key resource)⟩

def source : Source :=
  .seq fixtureBoot (.seq (.roll fixtureBody)
    (.seq (.route none
      (.seq (.send (wire 0 20 103)) (.send (loan 0 20 10)))
      (.seq (.send (wire 0 20 104)) (.send (loan 0 20 10))))
      (.seq (.send (wire 0 11 102)) fixtureReturns)))

def initialRows : Rows := [
  (0, ⟨loan 20 0 10, 20, 0⟩), (1, ⟨loan 21 1 11, 21, 1⟩),
  (2, ⟨loan 22 0 12, 22, 0⟩), (3, ⟨wire 10 11 100, 0, 1⟩),
  (4, ⟨wire 11 12 101, 1, 0⟩)]
def terminalRows : Rows := [
  (9, ⟨wire 0 11 102, 0, 1⟩), (10, ⟨loan 1 21 11, 1, 21⟩),
  (11, ⟨loan 0 22 12, 0, 22⟩)]
def leftRows : Rows := initialRows ++ [
  (5, ⟨wire 0 20 103, 0, 20⟩), (6, ⟨loan 0 20 10, 0, 20⟩)] ++ terminalRows
def rightRows : Rows := initialRows ++ [
  (7, ⟨wire 0 20 104, 0, 20⟩), (8, ⟨loan 0 20 10, 0, 20⟩)] ++ terminalRows
def leftCertificate : Seal :=
  ⟨fixtureScope, 0, 9, ⟨10, key 11, 1, 21⟩, [⟨6, key 10, 0, 20⟩]⟩
def rightCertificate : Seal :=
  ⟨fixtureScope, 0, 9, ⟨10, key 11, 1, 21⟩, [⟨8, key 10, 0, 20⟩]⟩
def leftPackage : Package :=
  ⟨leftRows, [leftCertificate], fixtureOrigins, fixtureFinishes⟩
def rightPackage : Package :=
  ⟨rightRows, [rightCertificate], fixtureOrigins, fixtureFinishes⟩

theorem the_two_retirement_rows_are_in_distinct_original_normalized_paths :
    (normalize source).map (fun normalized => normalized.paths.map (·.bindings)) =
      some [leftRows, rightRows] := by decide

theorem both_actual_closing_arms_have_their_own_full_certificate :
    everyOriginalPath source fixtureNullable fixtureScope fixtureInvocation (key 11) 1
      [leftPackage, rightPackage] = true := by decide

theorem a_missing_closing_arm_is_rejected :
    everyOriginalPath source fixtureNullable fixtureScope fixtureInvocation (key 11) 1
      [leftPackage] = false := by decide

theorem actual_head_evidence_is_branch_exact_and_not_a_future_guess :
    actualHead leftCertificate source fixtureNullable leftRows 3 ⟨6, key 10, 0, 20⟩
      [.committed ⟨6, .send⟩] = true ∧
    actualHead leftCertificate source fixtureNullable leftRows 3 ⟨6, key 10, 0, 20⟩ [] = false ∧
    actualHead rightCertificate source fixtureNullable rightRows 3 ⟨6, key 10, 0, 20⟩
      [.committed ⟨6, .send⟩] = false ∧
    actualHead rightCertificate source fixtureNullable rightRows 3 ⟨8, key 10, 0, 20⟩
      [.committed ⟨8, .send⟩] = true := by decide

theorem alternative_retirements_preserve_the_actual_zero_partial_and_unpublished_cuts :
    acceptanceCheck leftCertificate source fixtureNullable leftRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes [] false = true ∧
    acceptanceCheck rightCertificate source fixtureNullable rightRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes completedFixtureWord false = true ∧
    acceptanceCheck rightCertificate source fixtureNullable rightRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes [.accepted 3] false = false ∧
    acceptanceCheck rightCertificate source fixtureNullable rightRows fixtureInvocation
      fixtureLocation fixtureOrigins fixtureFinishes completedFixtureWord true = false := by decide

def headAlternativeBody : Source :=
  .route none (.send (wire 10 11 100)) (.send (wire 13 11 103))
def headAlternativeSource : Source :=
  .seq (.seq fixtureBoot (.send (loan 23 0 13)))
    (.seq (.roll headAlternativeBody)
      (.seq (.send (loan 0 20 10))
        (.seq (.send (wire 0 11 102))
          (.par fixtureReturns (.send (loan 0 23 13))))))
def headAlternativeRows : Rows := [
  (0, ⟨loan 20 0 10, 20, 0⟩), (1, ⟨loan 21 1 11, 21, 1⟩),
  (2, ⟨loan 22 0 12, 22, 0⟩), (3, ⟨loan 23 0 13, 23, 0⟩),
  (4, ⟨wire 10 11 100, 0, 1⟩), (6, ⟨loan 0 20 10, 0, 20⟩),
  (7, ⟨wire 0 11 102, 0, 1⟩), (8, ⟨loan 1 21 11, 1, 21⟩),
  (9, ⟨loan 0 22 12, 0, 22⟩), (10, ⟨loan 0 23 13, 0, 23⟩)]
def headAlternativeSeal : Seal :=
  ⟨⟨[0, 1], headAlternativeBody, 4⟩, 0, 7, ⟨8, key 11, 1, 21⟩,
    [⟨6, key 10, 0, 20⟩]⟩

theorem a_selected_body_arm_cannot_hide_another_original_live_head :
    originalPath headAlternativeSource headAlternativeRows = true ∧
    originalHeads headAlternativeSource headAlternativeSeal.scope headAlternativeRows = [4] ∧
    headCheck headAlternativeSeal headAlternativeSource fixtureNullable
      headAlternativeRows headAlternativeRows 4 ⟨6, key 10, 0, 20⟩ = true ∧
    headsCheck headAlternativeSeal headAlternativeSource fixtureNullable headAlternativeRows = false := by decide

def reviewBody : Source := .seq (.send (wire 10 11 100))
  (.seq (.send (wire 11 13 102))
    (.route none (.send (wire 11 12 103)) (.send (wire 11 12 104))))
def reviewSource : Source :=
  .seq (.seq fixtureBoot (.send (loan 23 1 13)))
    (.seq (.roll reviewBody)
      (.seq (.send (loan 0 20 10))
        (.seq (.send (wire 0 11 105))
          (.par fixtureReturns (.send (loan 1 23 13))))))
def reviewInitial : Rows := [
  (0, ⟨loan 20 0 10, 20, 0⟩), (1, ⟨loan 21 1 11, 21, 1⟩),
  (2, ⟨loan 22 0 12, 22, 0⟩), (3, ⟨loan 23 1 13, 23, 1⟩),
  (4, ⟨wire 10 11 100, 0, 1⟩), (5, ⟨wire 11 13 102, 1, 1⟩)]
def reviewFinal : Rows := [
  (8, ⟨loan 0 20 10, 0, 20⟩), (9, ⟨wire 0 11 105, 0, 1⟩),
  (10, ⟨loan 1 21 11, 1, 21⟩), (11, ⟨loan 0 22 12, 0, 22⟩),
  (12, ⟨loan 1 23 13, 1, 23⟩)]
def reviewLeft : Rows := reviewInitial ++ [(6, ⟨wire 11 12 103, 1, 0⟩)] ++ reviewFinal
def reviewRight : Rows := reviewInitial ++ [(7, ⟨wire 11 12 104, 1, 0⟩)] ++ reviewFinal
def reviewInvocation : Body := ⟨⟨[0, 1], []⟩, 4, 8⟩
def publication : Nat × Binding := (5, ⟨wire 11 13 102, 1, 1⟩)
def leftFinish : FinishWitness :=
  ⟨reviewInvocation.identity, ⟨6, .receive⟩, [.accepted 6, .committed ⟨6, .receive⟩]⟩
def rightFinish : FinishWitness :=
  ⟨reviewInvocation.identity, ⟨7, .receive⟩, [.accepted 7, .committed ⟨7, .receive⟩]⟩

theorem future_review_alternatives_have_original_normalized_bindings :
    (normalize reviewSource).map (fun normalized => normalized.paths.map (·.bindings)) =
      some [reviewLeft, reviewRight] := by decide

theorem each_selected_actual_review_supplies_its_real_same_body_sink :
    selectedSink reviewSource fixtureNullable reviewLeft reviewInvocation 0 publication leftFinish
      [.committed ⟨6, .receive⟩] = true ∧
    selectedSink reviewSource fixtureNullable reviewRight reviewInvocation 0 publication rightFinish
      [.committed ⟨7, .receive⟩] = true := by decide

theorem missing_or_other_arm_review_is_not_a_terminal_sink :
    selectedSink reviewSource fixtureNullable reviewLeft reviewInvocation 0 publication leftFinish
      [] = false ∧
    selectedSink reviewSource fixtureNullable reviewRight reviewInvocation 0 publication leftFinish
      [.committed ⟨6, .receive⟩] = false := by decide

end Hibana.NullableControlledAlternatives
