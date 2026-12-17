import Hibana.NullableEntryCut
import Hibana.NullableExpansion

set_option autoImplicit false

/-!
Finite selected-input and actual-value cut for a conservative nullable
continuation. This module does not change Roll or the Rust runtime. `domain`
must be supplied by the checked expansion adapter; arbitrary event sets do
not constitute the final compiler certificate. Actual observations include
transport acceptance before source publication.
-/
namespace Hibana.NullableTransferCut
open EndpointDelegation
open NullableEntryCut (Point)

abbrev Rows := List (Nat × Binding)

def bodyRows (bindings : Rows) (domain : Nat → Bool) : Rows :=
  bindings.filter fun row => domain row.1

def incoming (bindings : Rows) (domain : Nat → Bool) (resource : EndpointKey) : Rows :=
  (bodyRows bindings domain).filter fun row => decide (row.2.message.receiver = resource)

def carrierRows (bindings : Rows) (domain : Nat → Bool) (resource : EndpointKey) : Rows :=
  (bodyRows bindings domain).filter fun row =>
    decide (row.2.message.sender = resource ∨ row.2.message.receiver = resource)

def bodyDoesNotTransfer (bindings : Rows) (domain : Nat → Bool)
    (resource : EndpointKey) : Bool :=
  (bodyRows bindings domain).all fun row => decide (row.2.message.payload ≠ .endpoint resource)

def receivePoint (row : Nat × Binding) : Point :=
  .committed ⟨row.1, if row.2.message.sender = row.2.message.receiver then .local else .receive⟩

def sendPoint (row : Nat × Binding) : Point :=
  .committed ⟨row.1, if row.2.message.sender = row.2.message.receiver then .local else .send⟩

def inputsReceived (bindings : Rows) (domain : Nat → Bool)
    (resource : EndpointKey) (observed : Point → Bool) : Bool :=
  (incoming bindings domain resource).all fun row => observed (receivePoint row)

theorem incoming_catalogue_is_complete
    {bindings : Rows} {domain : Nat → Bool} {resource : EndpointKey}
    {row : Nat × Binding} :
    row ∈ incoming bindings domain resource ↔
      row ∈ bindings ∧ domain row.1 = true ∧ row.2.message.receiver = resource := by
  simp [incoming, bodyRows, and_comm]

theorem no_body_transfer_is_omitted
    {bindings : Rows} {domain : Nat → Bool} {resource : EndpointKey}
    (checked : bodyDoesNotTransfer bindings domain resource = true)
    {row : Nat × Binding} (present : row ∈ bindings) (inside : domain row.1 = true) :
    row.2.message.payload ≠ .endpoint resource := by
  apply of_decide_eq_true
  exact List.all_eq_true.mp checked row (List.mem_filter.mpr ⟨present, inside⟩)

theorem every_selected_incoming_has_its_actual_receipt
    {bindings : Rows} {domain : Nat → Bool} {resource : EndpointKey}
    {observed : Point → Bool}
    (checked : inputsReceived bindings domain resource observed = true)
    {row : Nat × Binding} (present : row ∈ bindings) (inside : domain row.1 = true)
    (addressed : row.2.message.receiver = resource) :
    observed (receivePoint row) = true := by
  exact List.all_eq_true.mp checked row
    (incoming_catalogue_is_complete.mpr ⟨present, inside, addressed⟩)

theorem an_accepted_unreceived_input_rejects_the_drained_cut
    {bindings : Rows} {domain : Nat → Bool} {resource : EndpointKey}
    {observed : Point → Bool} {row : Nat × Binding}
    (present : row ∈ bindings) (inside : domain row.1 = true)
    (addressed : row.2.message.receiver = resource)
    (_accepted : observed (.accepted row.1) = true)
    (notReceived : observed (receivePoint row) = false) :
    inputsReceived bindings domain resource observed = false := by
  cases checked : inputsReceived bindings domain resource observed with
  | false => rfl
  | true =>
      have received := every_selected_incoming_has_its_actual_receipt checked present inside addressed
      simp [notReceived] at received

def row? (bindings : Rows) (event : Nat) : Option Binding :=
  (bindings.find? fun row => row.1 == event).map Prod.snd

structure ReturnCut where
  departure : Nat
  returned : Nat
  owner : Nat
  borrower : Nat
  resource : EndpointKey
  deriving Repr, DecidableEq

def ReturnCut.facts (cut : ReturnCut) (source : Source) (bindings : Rows)
    (depart returned : Binding) : Prop :=
  cut.owner ≠ cut.borrower ∧ cut.departure < cut.returned ∧
  source.before cut.departure cut.returned = true ∧
  depart.message.payload = .endpoint cut.resource ∧
  returned.message.payload = .endpoint cut.resource ∧
  depart.senderActor = cut.owner ∧ depart.receiverActor = cut.borrower ∧
  returned.senderActor = cut.borrower ∧ returned.receiverActor = cut.owner ∧
  ∀ row ∈ bindings, cut.departure < row.1 → row.1 < cut.returned →
    row.2.message.payload ≠ .endpoint cut.resource

instance (cut : ReturnCut) (source : Source) (bindings : Rows)
    (depart returned : Binding) : Decidable (cut.facts source bindings depart returned) := by
  unfold ReturnCut.facts
  infer_instance

def ReturnCut.check (cut : ReturnCut) (source : Source) (bindings : Rows) : Bool :=
  match row? bindings cut.departure, row? bindings cut.returned with
  | some depart, some returned => decide (cut.facts source bindings depart returned)
  | _, _ => false

theorem a_checked_return_is_the_same_selected_resource
    {cut : ReturnCut} {source : Source} {bindings : Rows}
    (checked : cut.check source bindings = true) :
    ∃ depart returned,
      row? bindings cut.departure = some depart ∧
      row? bindings cut.returned = some returned ∧
      cut.facts source bindings depart returned := by
  cases dep : row? bindings cut.departure with
  | none => simp [ReturnCut.check, dep] at checked
  | some depart =>
      cases ret : row? bindings cut.returned with
      | none => simp [ReturnCut.check, dep, ret] at checked
      | some returned =>
          exact ⟨depart, returned, rfl, rfl,
            of_decide_eq_true (by simpa [ReturnCut.check, dep, ret] using checked)⟩

/- This is an interpretation of the one actual affine Endpoint value, not a
new runtime holder table. Only the selected full-key transfer can move it. -/
inductive Location where
  | held (actor : Nat)
  | inFlight (event sender receiver : Nat)
  deriving Repr, DecidableEq

def acceptTransfer (bindings : Rows) (resource : EndpointKey)
    (event : Nat) (whereIs : Location) : Option Location := do
  let binding ← row? bindings event
  if binding.message.payload = .endpoint resource ∧ whereIs = .held binding.senderActor then
    some (.inFlight event binding.senderActor binding.receiverActor)
  else none

def receiveTransfer (bindings : Rows) (resource : EndpointKey)
    (event : Nat) (whereIs : Location) : Option Location := do
  let binding ← row? bindings event
  if binding.message.payload = .endpoint resource ∧
      whereIs = .inFlight event binding.senderActor binding.receiverActor then
    some (.held binding.receiverActor)
  else none

def carrierCanPublish (whereIs : Location) (actor : Nat) : Bool :=
  match whereIs with
  | .held owner => decide (owner = actor)
  | .inFlight _ _ _ => false

theorem a_checked_excursion_moves_and_restores_the_actual_value
    {cut : ReturnCut} {source : Source} {bindings : Rows}
    (checked : cut.check source bindings = true) :
    acceptTransfer bindings cut.resource cut.departure (.held cut.owner) =
      some (.inFlight cut.departure cut.owner cut.borrower) ∧
    receiveTransfer bindings cut.resource cut.departure
      (.inFlight cut.departure cut.owner cut.borrower) = some (.held cut.borrower) ∧
    acceptTransfer bindings cut.resource cut.returned (.held cut.borrower) =
      some (.inFlight cut.returned cut.borrower cut.owner) ∧
    receiveTransfer bindings cut.resource cut.returned
      (.inFlight cut.returned cut.borrower cut.owner) = some (.held cut.owner) := by
  obtain ⟨depart, returned, dep, ret, facts⟩ := a_checked_return_is_the_same_selected_resource checked
  rcases facts with ⟨_, _, _, depPayload, retPayload, depSender, depReceiver, retSender, retReceiver, _⟩
  simp [acceptTransfer, receiveTransfer, dep, ret, depPayload, retPayload,
    depSender, depReceiver, retSender, retReceiver]

theorem unfinished_outgoing_body_use_waits_for_the_actual_return
    {cut : ReturnCut} {source : Source} {bindings : Rows}
    (checked : cut.check source bindings = true) :
    carrierCanPublish (.inFlight cut.departure cut.owner cut.borrower) cut.owner = false ∧
    carrierCanPublish (.held cut.borrower) cut.owner = false ∧
    carrierCanPublish (.inFlight cut.returned cut.borrower cut.owner) cut.owner = false ∧
    carrierCanPublish (.held cut.owner) cut.owner = true := by
  obtain ⟨_, _, _, _, facts⟩ := a_checked_return_is_the_same_selected_resource checked
  have different : cut.borrower ≠ cut.owner := Ne.symm facts.1
  simp [carrierCanPublish, different]

theorem a_received_value_cannot_be_received_twice
    (bindings : Rows) (resource : EndpointKey) (event actor : Nat) :
    receiveTransfer bindings resource event (.held actor) = none := by
  cases found : row? bindings event <;> simp [receiveTransfer, found]

theorem one_actual_value_cannot_publish_as_two_physical_actors
    {whereIs : Location} {first second : Nat}
    (left : carrierCanPublish whereIs first = true)
    (right : carrierCanPublish whereIs second = true) : first = second := by
  cases whereIs with
  | inFlight => simp [carrierCanPublish] at left
  | held actor =>
      have one : actor = first := of_decide_eq_true left
      have two : actor = second := of_decide_eq_true right
      exact one.symm.trans two

def carrierComplete (row : Nat × Binding) (resource : EndpointKey)
    (observed : Point → Bool) : Bool :=
  ((!decide (row.2.message.sender = resource)) || observed (sendPoint row)) &&
    ((!decide (row.2.message.receiver = resource)) || observed (receivePoint row))

def retirementCut (bindings : Rows) (domain : Nat → Bool) (resource : EndpointKey)
    (observed : Point → Bool) : Bool :=
  bodyDoesNotTransfer bindings domain resource &&
    (carrierRows bindings domain resource).all fun row => carrierComplete row resource observed

theorem a_future_outgoing_body_use_blocks_terminal_retirement
    {bindings : Rows} {domain : Nat → Bool} {resource : EndpointKey}
    {observed : Point → Bool} {row : Nat × Binding}
    (present : row ∈ bindings) (inside : domain row.1 = true)
    (carried : row.2.message.sender = resource)
    (unfinished : observed (sendPoint row) = false) :
    retirementCut bindings domain resource observed = false := by
  cases checked : retirementCut bindings domain resource observed with
  | false => rfl
  | true =>
      have all := (Bool.and_eq_true_iff.mp checked).2
      have member : row ∈ carrierRows bindings domain resource := by
        simp [carrierRows, bodyRows, present, inside, carried]
      have complete := List.all_eq_true.mp all row member
      simp [carrierComplete, carried, unfinished] at complete

/- Exact small source instances bind the logical views to their actual
physical owners; neither role equality nor a host progress flag supplies it. -/
private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def wire (sender receiver label : Nat) : Message :=
  ⟨key sender, key receiver, label, .wire 0⟩
private def loan (sender receiver payload label : Nat) : Message :=
  ⟨key sender, key receiver, label, .endpoint (key payload)⟩

def profileBootSource : Source :=
  .seq (.send (loan 11 67 70 1))
    (.seq (.send (loan 33 67 45 2))
      (.seq (.roll (.send (wire 70 45 3)))
        (.seq (.send (loan 67 21 45 4)) (.send (loan 21 67 45 5)))))

def profileBootBindings : Rows := [
  (0, ⟨loan 11 67 70 1, 11, 67⟩), (1, ⟨loan 33 67 45 2, 33, 67⟩),
  (2, ⟨wire 70 45 3, 67, 67⟩), (3, ⟨loan 67 21 45 4, 67, 21⟩),
  (4, ⟨loan 21 67 45 5, 21, 67⟩)]

theorem profile_head_has_the_real_shared_physical_owner :
    normalize profileBootSource = some {
      issuance := [⟨key 45, 33⟩, ⟨key 70, 11⟩],
      paths := [⟨[], profileBootBindings⟩]
    } ∧ NullableEntryCut.actor? profileBootBindings (.accepted 2) = some 67 := by
  decide

def profileBody : NullableEntryCut.Body := ⟨⟨[0, 1, 1], []⟩, 2, 3⟩
def profileOwnerWitness : NullableEntryCut.Witness :=
  ⟨profileBody.identity, .accepted 2, []⟩

theorem the_first_profile_acceptance_is_an_owner_seed :
    profileOwnerWitness.check profileBootSource profileBootBindings profileBody 67
      (.accepted 2) = true := by decide

def reactiveRows : Rows := [
  (0, ⟨wire 44 45 190, 48, 67⟩),
  (1, ⟨wire 45 44 191, 67, 48⟩),
  (2, ⟨wire 44 45 192, 48, 67⟩),
  (3, ⟨loan 44 45 50 193, 48, 67⟩),
  (4, ⟨wire 62 50 194, 67, 67⟩),
  (5, ⟨loan 45 44 50 201, 67, 48⟩),
  (6, ⟨loan 67 21 45 202, 67, 37⟩),
  (7, ⟨loan 21 67 45 203, 37, 67⟩)]

def reactiveSource : Source :=
  .seq (.roll (.seq (.send (wire 44 45 190))
    (.seq (.send (wire 45 44 191)) (.seq (.send (wire 44 45 192))
    (.seq (.send (loan 44 45 50 193))
      (.seq (.send (wire 62 50 194)) (.send (loan 45 44 50 201))))))))
    (.seq (.send (loan 67 21 45 202)) (.send (loan 21 67 45 203)))

def reactiveDomain (event : Nat) : Bool := decide (event < 6)
def reactiveCut : ReturnCut := ⟨6, 7, 67, 37, key 45⟩
def afterLoad (point : Point) : Bool := decide (point.event < 4)
def afterPermit (point : Point) : Bool := decide (point.event < 2)

theorem the_selected_actual_return_and_loaded_cut_are_checked :
    reactiveCut.check reactiveSource reactiveRows = true ∧
    bodyDoesNotTransfer reactiveRows reactiveDomain (key 45) = true ∧
    inputsReceived reactiveRows reactiveDomain (key 45) afterLoad = true ∧
    inputsReceived reactiveRows reactiveDomain (key 45) afterPermit = false ∧
    afterLoad (sendPoint (5, ⟨loan 45 44 50 201, 67, 48⟩)) = false ∧
    retirementCut reactiveRows reactiveDomain (key 45) afterLoad = false := by
  decide

theorem an_unrelated_65_does_not_acquire_a_peer_body_barrier :
    bodyDoesNotTransfer reactiveRows reactiveDomain (key 65) = true ∧
    incoming reactiveRows reactiveDomain (key 65) = [] ∧
    retirementCut reactiveRows reactiveDomain (key 65) (fun _ => false) = true := by
  decide

end Hibana.NullableTransferCut
