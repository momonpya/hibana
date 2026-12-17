import Hibana.NullableControlledReceipt

set_option autoImplicit false

namespace Hibana.NullableFutureCatalogue
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableExpansionAdapter NullablePredecessors
open NullableTerminalCut NullableTerminalCustody NullableControlledReceipt

/- Current body receipts use one actual selected Binding path. Future
restoration cannot use that path as its catalogue: another original route
arm, including a later visit of a retained roll, may contain the transfer.
This checker constructs the potential catalogue from every normalized path
of the immutable original source. It stores no runtime ownership state.
-/

def rowPermits (resource : EndpointKey) (blocked : Nat) (events : List Nat)
    (row : Nat × Binding) : Bool :=
  if row.1 ∈ events ∧ row.2.message.payload = .endpoint resource
  then decide (row.2.receiverActor ≠ blocked) else true

def potentialCatalogue (source : Source) (resource : EndpointKey)
    (blocked : Nat) (events : List Nat) : Bool :=
  match normalize source with
  | none => false
  | some normalized => normalized.paths.all fun path =>
      path.bindings.all (rowPermits resource blocked events)

theorem a_located_binding_has_its_exact_original_row
    {bindings : Rows} {event : Nat} {binding : Binding}
    (found : row? bindings event = some binding) : (event, binding) ∈ bindings := by
  unfold row? at found
  cases located : bindings.find? (fun row => row.1 == event) with
  | none => simp [located] at found
  | some row =>
      obtain ⟨slot, actual⟩ := row
      have message : actual = binding := by simpa [located] using found
      have index : slot = event := by
        simpa using (List.find?_some (p := fun row : Nat × Binding => row.1 == event) located)
      subst slot
      subst actual
      exact List.mem_of_find?_eq_some located

theorem every_possible_original_binding_keeps_the_away_receiver_check
    {source : Source} {resource : EndpointKey} {blocked event : Nat} {events : List Nat}
    {bindings : Rows} {binding : Binding}
    (checked : potentialCatalogue source resource blocked events = true)
    (original : originalPath source bindings = true)
    (listed : event ∈ events) (found : row? bindings event = some binding) :
    excludesRestore bindings resource blocked event = true := by
  obtain ⟨normalized, path, sourcePath, member, same⟩ :=
    checked_rows_come_from_the_original_unique_issuance original
  have paths : (normalized.paths.all fun path =>
      path.bindings.all (rowPermits resource blocked events)) = true := by
    simpa [potentialCatalogue, sourcePath] using checked
  have rows : bindings.all (rowPermits resource blocked events) = true := by
    simpa [same] using List.all_eq_true.mp paths path member
  have row := List.all_eq_true.mp rows (event, binding)
    (a_located_binding_has_its_exact_original_row found)
  by_cases payload : binding.message.payload = .endpoint resource
  · have away : binding.receiverActor ≠ blocked := of_decide_eq_true
      (by simpa [rowPermits, listed, payload] using row)
    simp [excludesRestore, found, payload, away]
  · simp [excludesRestore, found, payload]

theorem every_actual_original_acceptance_keeps_the_same_value_away
    {source : Source} {resource : EndpointKey} {blocked event : Nat} {events : List Nat}
    {bindings : Rows} {before after : Location}
    (checked : potentialCatalogue source resource blocked events = true)
    (original : originalPath source bindings = true) (listed : event ∈ events)
    (actual : acceptTransfer bindings resource event before = some after) :
    destinedAway blocked after = true := by
  cases found : row? bindings event with
  | none => simp [acceptTransfer, found] at actual
  | some binding =>
      exact a_catalogued_actual_acceptance_has_an_away_receiver
        (every_possible_original_binding_keeps_the_away_receiver_check checked original listed found)
        actual

/- A future transfer may use a different original normalized path from a
previous visit. Each transition still names its real original source row and
full-key affine value. Membership in the complete future event catalogue is
explicit; the source-order/once-only boundary must supply that membership.
This model does not assume that a final selected path predicts future work.
-/
inductive OriginalSuffix (source : Source) (resource : EndpointKey) (events : List Nat) :
    Location → Location → Prop where
  | here (location : Location) : OriginalSuffix source resource events location location
  | accepted {initial before after : Location} {event : Nat} {bindings : Rows}
      (prior : OriginalSuffix source resource events initial before)
      (original : originalPath source bindings = true) (listed : event ∈ events)
      (actual : acceptTransfer bindings resource event before = some after) :
      OriginalSuffix source resource events initial after
  | received {initial before after : Location} {event : Nat} {bindings : Rows}
      (prior : OriginalSuffix source resource events initial before)
      (original : originalPath source bindings = true)
      (actual : receiveTransfer bindings resource event before = some after) :
      OriginalSuffix source resource events initial after

theorem the_complete_potential_catalogue_preserves_actual_future_custody
    {source : Source} {resource : EndpointKey} {events : List Nat} {blocked : Nat}
    {initial final : Location}
    (checked : potentialCatalogue source resource blocked events = true)
    (away : destinedAway blocked initial = true)
    (history : OriginalSuffix source resource events initial final) :
    destinedAway blocked final = true := by
  induction history with
  | here => exact away
  | accepted _prior original listed actual _ih =>
      exact every_actual_original_acceptance_keeps_the_same_value_away
        checked original listed actual
  | received _prior _original actual ih =>
      exact receiving_that_same_actual_transfer_preserves_away_custody ih actual

theorem no_future_original_transfer_reenables_the_excluded_actor
    {source : Source} {resource : EndpointKey} {events : List Nat} {blocked : Nat}
    {initial final : Location}
    (checked : potentialCatalogue source resource blocked events = true)
    (away : destinedAway blocked initial = true)
    (history : OriginalSuffix source resource events initial final) :
    carrierCanPublish final blocked = false :=
  an_away_value_cannot_publish_at_the_old_foreign_actor
    (the_complete_potential_catalogue_preserves_actual_future_custody checked away history)

private def key (role : Nat) : EndpointKey := ⟨0, role⟩
private def loan (sender receiver : Nat) : Message :=
  ⟨key sender, key receiver, 47, .endpoint (key 10)⟩
def awaySource : Source := .seq (.send (loan 0 1))
  (.route none (.send (loan 1 2)) (.send (loan 1 3)))
def restoreSource : Source := .seq (.send (loan 0 1))
  (.route none (.send (loan 1 0)) (.send (loan 1 3)))
def selectedAwayRows : Rows := [(0, ⟨loan 0 1, 0, 1⟩), (2, ⟨loan 1 3, 1, 3⟩)]

theorem different_nonrestoring_arms_are_both_covered :
    potentialCatalogue awaySource (key 10) 0 [1, 2] = true := by decide

theorem selecting_a_safe_arm_does_not_erase_a_possible_restoration :
    originalPath restoreSource selectedAwayRows = true ∧
    futureCatalogue selectedAwayRows (key 10) 0 [2] = true ∧
    potentialCatalogue restoreSource (key 10) 0 [1, 2] = false := by decide

theorem an_earlier_retained_restoration_remains_rejected :
    potentialCatalogue earlierLoopSource (key 13) 3
      (futureSourceEvents earlierLoopSource closedMiddle 3) = false := by decide

end Hibana.NullableFutureCatalogue
