import Hibana.NullableHardOrigins

set_option autoImplicit false

namespace Hibana.NullableTerminalCut
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableHardOrigins

/- A terminal source admission needs a catalogue for the complete original
body. The incoming-R catalogue used for a temporary excursion is insufficient:
a remote non-R prefix can be live before its eventual outgoing-R tail.

The checked terminal receipt certifies that every selected message has really
been received (or that a logical self-event has committed). It deliberately
does not infer a remote sender's publication from its receiver's publication.
Those sender futures remain obligations of the ordinary participant runtime.
No complete_range/is_complete bit or visit credit is created by this model.

As for HardOrigins, body/bindings denote the original, selected actual
invocation. The existing checked expansion/Binding adapter must supply that
identity; an erased Dormant node is not the original catalogue.
-/

def entryPoint (row : Nat × Binding) : Point :=
  if row.2.message.sender = row.2.message.receiver
  then .committed ⟨row.1, .local⟩ else .accepted row.1

def originalRows (bindings : Rows) (body : Body) : Rows :=
  bodyRows bindings (originalBodyDomain body)

theorem original_row_catalogue_is_exact
    {bindings : Rows} {body : Body} {row : Nat × Binding} :
    row ∈ originalRows bindings body ↔
      row ∈ bindings ∧ originalBodyDomain body row.1 = true := by
  simp [originalRows, bodyRows]

def fullOrigins (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (witnesses : List (Nat × Witness)) : Bool :=
  (originalRows bindings body).all fun row =>
    match witnessFor witnesses row.1 with
    | none => false
    | some witness => checkedWitness witness source nullable bindings body owner (entryPoint row)

theorem a_full_origin_catalogue_covers_every_original_message
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {witnesses : List (Nat × Witness)}
    (checked : fullOrigins source nullable bindings body owner witnesses = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    ∃ witness, witnessFor witnesses row.1 = some witness ∧
      checkedWitness witness source nullable bindings body owner (entryPoint row) = true := by
  have member := original_row_catalogue_is_exact.mpr ⟨present, inside⟩
  have test := List.all_eq_true.mp checked row member
  cases found : witnessFor witnesses row.1 with
  | none => simp [found] at test
  | some witness => exact ⟨witness, rfl, by simpa [found] using test⟩

theorem full_owner_quiet_excludes_even_a_remote_nonresource_prefix
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {witnesses : List (Nat × Witness)} {word : List Point}
    (history : NullableHardOrigins.History source nullable bindings body word)
    (checked : fullOrigins source nullable bindings body owner witnesses = true)
    (quiet : quietCheck bindings body owner (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    seen word (entryPoint row) = false := by
  obtain ⟨witness, _, path⟩ := a_full_origin_catalogue_covers_every_original_message
    checked present inside
  have fields := Bool.and_eq_true_iff.mp path
  have head := Bool.and_eq_true_iff.mp fields.1
  have ownerAt : actor? bindings witness.seed = some owner := of_decide_eq_true head.2
  have seedInside := hard_path_starts_inside_the_original_body fields.2
  cases accepted : seen word (entryPoint row) with
  | false => rfl
  | true =>
      have observed := hard_path_preserves_actual_observation
        (admitted_history_preserves_exact_required_body_edges history) fields.2 accepted
      have visible := replay_covers_every_actual_observation observed
      have absent := finite_quiet_check_covers_every_owner_point quiet witness.seed seedInside ownerAt
      simp [visible] at absent

structure FinishWitness where
  identity : NullableEntryCut.Instance
  sink : ActionId
  rest : List Point
  deriving Repr, DecidableEq

def finishFor (witnesses : List (Nat × FinishWitness)) (event : Nat) : Option FinishWitness :=
  (witnesses.find? fun row => row.1 == event).map Prod.snd

def FinishWitness.check (witness : FinishWitness) (source : Source)
    (nullable : Address → Bool) (bindings : Rows) (body : Body) (owner : Nat)
    (initial : Point) : Bool :=
  (decide (witness.identity = body.identity) &&
    decide (actor? bindings (.committed witness.sink) = some owner)) &&
    hardPath source nullable bindings body (.committed witness.sink) initial witness.rest

def terminalReceipts (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (witnesses : List (Nat × FinishWitness))
    (visible : Point → Bool) : Bool :=
  (originalRows bindings body).all fun row =>
    match finishFor witnesses row.1 with
    | none => false
    | some witness => witness.check source nullable bindings body owner (receivePoint row) &&
        visible (.committed witness.sink)

theorem a_checked_terminal_catalogue_supplies_an_actual_owner_commit
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {witnesses : List (Nat × FinishWitness)} {visible : Point → Bool}
    (checked : terminalReceipts source nullable bindings body owner witnesses visible = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    ∃ witness, finishFor witnesses row.1 = some witness ∧
      witness.identity = body.identity ∧
      actor? bindings (.committed witness.sink) = some owner ∧
      hardPath source nullable bindings body (.committed witness.sink)
        (receivePoint row) witness.rest = true ∧
      visible (.committed witness.sink) = true := by
  have member := original_row_catalogue_is_exact.mpr ⟨present, inside⟩
  have test := List.all_eq_true.mp checked row member
  cases found : finishFor witnesses row.1 with
  | none => simp [found] at test
  | some witness =>
      have both : witness.check source nullable bindings body owner (receivePoint row) = true ∧
          visible (.committed witness.sink) = true := by simpa [found] using test
      have fields := Bool.and_eq_true_iff.mp both.1
      have head := Bool.and_eq_true_iff.mp fields.1
      exact ⟨witness, rfl, of_decide_eq_true head.1, of_decide_eq_true head.2,
        fields.2, both.2⟩

theorem real_owner_terminal_receipts_close_every_selected_message
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {witnesses : List (Nat × FinishWitness)} {word : List Point}
    (history : NullableHardOrigins.History source nullable bindings body word)
    (checked : terminalReceipts source nullable bindings body owner witnesses
      (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    seen word (receivePoint row) = true := by
  obtain ⟨witness, _, _, _, path, visible⟩ :=
    a_checked_terminal_catalogue_supplies_an_actual_owner_commit checked present inside
  have actual : seen word (.committed witness.sink) = true := by
    simpa only [replay_committed_rows_are_exact] using visible
  exact hard_path_preserves_actual_observation
    (admitted_history_preserves_exact_required_body_edges history) path actual

def terminalCut (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (origins : List (Nat × Witness))
    (finishes : List (Nat × FinishWitness)) (visible : Point → Bool) : Bool :=
  (fullOrigins source nullable bindings body owner origins &&
    quietCheck bindings body owner visible) ||
      terminalReceipts source nullable bindings body owner finishes visible

theorem a_terminal_cut_never_discards_an_accepted_unreceived_message
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {origins : List (Nat × Witness)}
    {finishes : List (Nat × FinishWitness)} {word : List Point}
    (history : NullableHardOrigins.History source nullable bindings body word)
    (checked : terminalCut source nullable bindings body owner origins finishes
      (replay word).observe = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (accepted : seen word (entryPoint row) = true) :
    seen word (receivePoint row) = true := by
  rcases Bool.or_eq_true_iff.mp checked with zero | done
  · have tests := Bool.and_eq_true_iff.mp zero
    have absent := full_owner_quiet_excludes_even_a_remote_nonresource_prefix
      history tests.1 tests.2 present inside
    simp [accepted] at absent
  · exact real_owner_terminal_receipts_close_every_selected_message history done present inside

structure Retirement where
  event : Nat
  carrier : EndpointKey
  owner : Nat
  receiver : Nat
  deriving Repr, DecidableEq

def Retirement.check (retirement : Retirement) (bindings : Rows) : Bool :=
  match row? bindings retirement.event with
  | none => false
  | some binding => decide (retirement.owner ≠ retirement.receiver ∧
      binding.message.payload = .endpoint retirement.carrier ∧
      binding.senderActor = retirement.owner ∧ binding.receiverActor = retirement.receiver)

theorem a_checked_retirement_moves_the_same_real_entry_carrier
    {retirement : Retirement} {bindings : Rows}
    (checked : retirement.check bindings = true) :
    acceptTransfer bindings retirement.carrier retirement.event (.held retirement.owner) =
      some (.inFlight retirement.event retirement.owner retirement.receiver) ∧
    receiveTransfer bindings retirement.carrier retirement.event
      (.inFlight retirement.event retirement.owner retirement.receiver) =
      some (.held retirement.receiver) ∧
    carrierCanPublish (.inFlight retirement.event retirement.owner retirement.receiver)
      retirement.owner = false ∧
    carrierCanPublish (.held retirement.receiver) retirement.owner = false := by
  cases found : row? bindings retirement.event with
  | none => simp [Retirement.check, found] at checked
  | some binding =>
      have facts : retirement.owner ≠ retirement.receiver ∧
          binding.message.payload = .endpoint retirement.carrier ∧
          binding.senderActor = retirement.owner ∧ binding.receiverActor = retirement.receiver :=
        of_decide_eq_true (by simpa [Retirement.check, found] using checked)
      obtain ⟨different, payload, sender, receiver⟩ := facts
      have reverse : retirement.receiver ≠ retirement.owner := Ne.symm different
      simp [acceptTransfer, receiveTransfer, found, payload, sender, receiver,
        carrierCanPublish, reverse]

/- A fresh invocation is disabled by the real retired values of all its
certified entry carriers. This is separate from the current invocation's
drained cut. Source heads are checked from the original catalogue; the caller
may not pass an empty list to manufacture retirement. -/
def headCarrier (bindings : Rows) (owner : Nat) (head : Nat) : Option EndpointKey := do
  let row ← row? bindings head
  if row.senderActor = owner ∧ row.message.sender ≠ row.message.receiver
  then some row.message.sender else none

def rootedOrigins (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (heads : List Nat)
    (witnesses : List (Nat × Witness)) : Bool :=
  (originalRows bindings body).all fun row =>
    match witnessFor witnesses row.1 with
    | none => false
    | some witness => checkedWitness witness source nullable bindings body owner (entryPoint row) &&
        heads.any (fun head => decide (witness.seed = .accepted head) &&
          (headCarrier bindings owner head).isSome)

def allHeadsRetired (bindings : Rows) (owner : Nat) (heads : List Nat)
    (location : EndpointKey → Location) : Bool :=
  heads.all fun head => match headCarrier bindings owner head with
    | none => false
    | some carrier => !carrierCanPublish (location carrier) owner

def headAdmitted (bindings : Rows) (owner : Nat) (heads : List Nat)
    (location : EndpointKey → Location) (next : Point) : Bool :=
  heads.all fun head =>
    if next = .accepted head then
      match headCarrier bindings owner head with
      | none => false
      | some carrier => carrierCanPublish (location carrier) owner
    else true

inductive RetiredHistory (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (heads : List Nat) (location : EndpointKey → Location) :
    List Point → Prop where
  | empty : RetiredHistory source nullable bindings body owner heads location []
  | step {word : List Point} {next : Point} :
      RetiredHistory source nullable bindings body owner heads location word →
      NullableHardOrigins.ready source nullable bindings body word next = true →
      headAdmitted bindings owner heads location next = true →
      RetiredHistory source nullable bindings body owner heads location (next :: word)

theorem retired_history_keeps_the_original_hard_body_order
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {heads : List Nat} {location : EndpointKey → Location} {word : List Point}
    (history : RetiredHistory source nullable bindings body owner heads location word) :
    NullableHardOrigins.History source nullable bindings body word := by
  induction history with
  | empty => exact .empty
  | step _ ready _ ih => exact .step ih ready

theorem an_actually_retired_entry_carrier_cannot_supply_a_fresh_seed
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {heads : List Nat} {location : EndpointKey → Location} {word : List Point}
    (history : RetiredHistory source nullable bindings body owner heads location word)
    (retired : allHeadsRetired bindings owner heads location = true)
    {head : Nat} (member : head ∈ heads) : seen word (.accepted head) = false := by
  induction history with
  | empty => rfl
  | @step word next history ready admitted ih =>
      have check := List.all_eq_true.mp admitted head member
      have noHead := List.all_eq_true.mp retired head member
      by_cases same : next = .accepted head
      · simp only [headAdmitted] at admitted
        have atHead := List.all_eq_true.mp admitted head member
        simp only [same, ↓reduceIte] at atHead
        cases carrier : headCarrier bindings owner head with
        | none => simp [carrier] at atHead
        | some key =>
            have unavailable : carrierCanPublish (location key) owner = false := by
              simpa [carrier] using noHead
            simp [carrier, unavailable] at atHead
      · have reverse : (.accepted head : Point) ≠ next := Ne.symm same
        simpa [seen, reverse] using ih

theorem actual_head_retirement_prevents_a_new_body_invocation
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {heads : List Nat} {location : EndpointKey → Location}
    {witnesses : List (Nat × Witness)} {word : List Point}
    (history : RetiredHistory source nullable bindings body owner heads location word)
    (retired : allHeadsRetired bindings owner heads location = true)
    (catalogue : rootedOrigins source nullable bindings body owner heads witnesses = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    seen word (entryPoint row) = false := by
  have member := original_row_catalogue_is_exact.mpr ⟨present, inside⟩
  have test := List.all_eq_true.mp catalogue row member
  cases found : witnessFor witnesses row.1 with
  | none => simp [found] at test
  | some witness =>
      have both : checkedWitness witness source nullable bindings body owner (entryPoint row) = true ∧
          heads.any (fun head => decide (witness.seed = .accepted head) &&
            (headCarrier bindings owner head).isSome) = true := by simpa [found] using test
      obtain ⟨head, headPresent, headFact⟩ := List.any_eq_true.mp both.2
      have seed : witness.seed = .accepted head :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp headFact).1
      have path := (Bool.and_eq_true_iff.mp both.1).2
      cases observed : seen word (entryPoint row) with
      | false => rfl
      | true =>
          have seenSeed := hard_path_preserves_actual_observation
            (admitted_history_preserves_exact_required_body_edges
              (retired_history_keeps_the_original_hard_body_order history)) path observed
          have absent := an_actually_retired_entry_carrier_cannot_supply_a_fresh_seed
            history retired headPresent
          simp [seed, absent] at seenSeed

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver resource label : Nat) : Message :=
  ⟨key sender, key receiver, label, .endpoint (key resource)⟩

def roundTrip : Source :=
  .seq (.send (wire 1 2 40)) (.seq (.send (wire 2 3 41)) (.send (wire 3 1 42)))
def roundTripRows : Rows := [
  (0, ⟨wire 1 2 40, 1, 2⟩), (1, ⟨wire 2 3 41, 2, 3⟩),
  (2, ⟨wire 3 1 42, 3, 1⟩)]
def roundTripBody : Body := ⟨⟨[], []⟩, 0, 3⟩
def roundTripOrigins : List (Nat × Witness) := [
  (0, ⟨roundTripBody.identity, .accepted 0, []⟩),
  (1, ⟨roundTripBody.identity, .accepted 0, [.committed ⟨0, .receive⟩, .accepted 1]⟩),
  (2, ⟨roundTripBody.identity, .accepted 0,
    [.committed ⟨0, .receive⟩, .accepted 1, .committed ⟨1, .receive⟩, .accepted 2]⟩)]
def roundTripFinishes : List (Nat × FinishWitness) := [
  (0, ⟨roundTripBody.identity, ⟨2, .receive⟩,
    [.accepted 1, .committed ⟨1, .receive⟩, .accepted 2, .committed ⟨2, .receive⟩]⟩),
  (1, ⟨roundTripBody.identity, ⟨2, .receive⟩, [.accepted 2, .committed ⟨2, .receive⟩]⟩),
  (2, ⟨roundTripBody.identity, ⟨2, .receive⟩, []⟩)]

theorem a_real_owner_reply_closes_the_whole_remote_chain :
    fullOrigins roundTrip (fun _ => false) roundTripRows roundTripBody 1 roundTripOrigins = true ∧
    rootedOrigins roundTrip (fun _ => false) roundTripRows roundTripBody 1 [0] roundTripOrigins = true ∧
    terminalReceipts roundTrip (fun _ => false) roundTripRows roundTripBody 1 roundTripFinishes
      (fun point => decide (point = .committed ⟨2, .receive⟩)) = true := by decide

theorem the_round_trip_catalogue_uses_the_original_normalized_actors :
    normalize roundTrip = some ⟨[], [⟨[], roundTripRows⟩]⟩ := by decide

theorem an_accepted_but_unreceived_final_reply_is_not_terminal :
    terminalReceipts roundTrip (fun _ => false) roundTripRows roundTripBody 1 roundTripFinishes
      (replay [.accepted 2]).observe = false := by decide

theorem no_retired_head_list_can_erase_the_original_seed_obligation :
    rootedOrigins roundTrip (fun _ => false) roundTripRows roundTripBody 1 [] roundTripOrigins = false :=
  by decide

theorem actual_affine_carrier_retirement_disables_its_head :
    allHeadsRetired roundTripRows 1 [0] (fun _ => .held 4) = true ∧
    headAdmitted roundTripRows 1 [0] (fun _ => .held 4) (.accepted 0) = false := by decide

def foreignPrefix : Source :=
  .seq (.send (loan 0 1 10 30))
    (.seq (.send (wire 2 3 50)) (.send (wire 10 2 51)))
def foreignPrefixRows : Rows := [
  (0, ⟨loan 0 1 10 30, 0, 1⟩),
  (1, ⟨wire 2 3 50, 2, 3⟩), (2, ⟨wire 10 2 51, 1, 2⟩)]
def foreignPrefixBody : Body := ⟨⟨[1], []⟩, 1, 3⟩

theorem the_foreign_prefix_counterexample_uses_the_actual_bootstrap_owner :
    normalize foreignPrefix = some ⟨[⟨key 10, 0⟩], [⟨[], foreignPrefixRows⟩]⟩ := by decide

theorem the_old_resource_specific_quiet_rule_misses_a_foreign_prefix :
    NullableHardOrigins.completeOriginCheck foreignPrefix (fun _ => false)
      foreignPrefixRows foreignPrefixBody 1 (key 10) [] = true ∧
    quietCheck foreignPrefixRows foreignPrefixBody 1 (replay [.accepted 1]).observe = true ∧
    fullOrigins foreignPrefix (fun _ => false) foreignPrefixRows foreignPrefixBody 1 [] = false := by
  decide

theorem receiving_a_remote_frame_does_not_claim_its_sender_has_published :
    (replay [.committed ⟨2, .receive⟩, .accepted 2]).observe (.committed ⟨2, .send⟩) = false ∧
    (replay [.committed ⟨2, .receive⟩, .accepted 2]).observe (.committed ⟨2, .receive⟩) = true := by
  decide

end Hibana.NullableTerminalCut
