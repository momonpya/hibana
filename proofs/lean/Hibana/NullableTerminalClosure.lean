import Hibana.NullableTerminalSearch

set_option autoImplicit false

namespace Hibana.NullableTerminalClosure
open EndpointDelegation NullableEntryCut NullableTransferCut NullableZeroCut
open NullableExpansion NullableHardOrigins NullableTerminalCut

/- A closed nullable ancestor is derived from actual retired outer values
and the same invocation's checked zero/drained observation. No closure flag
is stored. A later attempted child visit is refused before acceptance. An
already accepted or partial child must remain in the checked history; it
cannot be replaced by the old parent's completion rows.
-/

def closed (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (heads : List Nat) (location : EndpointKey → Location)
    (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness))
    (word : List Point) (unpublished : Bool) : Bool :=
  !unpublished && allHeadsRetired bindings owner heads location &&
    rootedOrigins source nullable bindings body owner heads origins &&
    terminalCut source nullable bindings body owner origins finishes (replay word).observe

theorem no_empty_head_list_can_close_a_nonempty_original_body
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {location : EndpointKey → Location}
    {origins : List (Nat × Witness)} {finishes : List (Nat × FinishWitness)}
    {word : List Point} {unpublished : Bool}
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true) :
    closed source nullable bindings body owner [] location origins finishes word unpublished = false := by
  cases checked : closed source nullable bindings body owner [] location origins finishes word unpublished with
  | false => rfl
  | true =>
      have roots := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
      have member := original_row_catalogue_is_exact.mpr ⟨present, inside⟩
      have test := List.all_eq_true.mp roots row member
      cases found : witnessFor origins row.1 <;> simp [found] at test

def admitBodyAttempt (closedAncestor : Bool) : Bool := !closedAncestor

theorem an_unpublished_body_acceptance_keeps_the_ancestor_open
    (source : Source) (nullable : Address → Bool) (bindings : Rows)
    (body : Body) (owner : Nat) (heads : List Nat) (location : EndpointKey → Location)
    (origins : List (Nat × Witness)) (finishes : List (Nat × FinishWitness)) (word : List Point) :
    closed source nullable bindings body owner heads location origins finishes word true = false := by
  simp [closed]

theorem a_closed_ancestor_has_no_accepted_unreceived_body_message
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {heads : List Nat} {location : EndpointKey → Location}
    {origins : List (Nat × Witness)} {finishes : List (Nat × FinishWitness)}
    {word : List Point} {unpublished : Bool}
    (history : NullableHardOrigins.History source nullable bindings body word)
    (checked : closed source nullable bindings body owner heads location
      origins finishes word unpublished = true)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (accepted : seen word (entryPoint row) = true) :
    seen word (receivePoint row) = true := by
  have terminal := (Bool.and_eq_true_iff.mp checked).2
  exact a_terminal_cut_never_discards_an_accepted_unreceived_message
    history terminal present inside accepted

theorem partial_accepted_work_cannot_be_closed_by_old_sink_credit
    {source : Source} {nullable : Address → Bool} {bindings : Rows} {body : Body}
    {owner : Nat} {heads : List Nat} {location : EndpointKey → Location}
    {origins : List (Nat × Witness)} {finishes : List (Nat × FinishWitness)}
    {word : List Point} {unpublished : Bool}
    (history : NullableHardOrigins.History source nullable bindings body word)
    {row : Nat × Binding} (present : row ∈ bindings)
    (inside : originalBodyDomain body row.1 = true)
    (accepted : seen word (entryPoint row) = true)
    (unreceived : seen word (receivePoint row) = false) :
    closed source nullable bindings body owner heads location
      origins finishes word unpublished = false := by
  cases checked : closed source nullable bindings body owner heads location
      origins finishes word unpublished with
  | false => rfl
  | true =>
      have receipt := a_closed_ancestor_has_no_accepted_unreceived_body_message
        history checked present inside accepted
      simp [unreceived] at receipt

/-- Refusal has no transport or progress transition. Both the exact accepted
history and its replayed observation remain the original values. -/
def attemptedWord (closedAncestor : Bool) (word : List Point) (candidate : Point) : List Point :=
  if admitBodyAttempt closedAncestor then candidate :: word else word

theorem rejecting_a_new_child_visit_preserves_every_actual_prior_observation
    (word : List Point) (candidate point : Point) :
    attemptedWord true word candidate = word ∧
      (replay (attemptedWord true word candidate)).observe point = (replay word).observe point := by
  simp [attemptedWord, admitBodyAttempt]

theorem current_partial_work_is_not_rejected_by_the_closed_ancestor_rule
    (word : List Point) (candidate : Point) :
    attemptedWord false word candidate = candidate :: word := by
  simp [attemptedWord, admitBodyAttempt]

theorem the_real_returned_carrier_excludes_a_foreign_nested_head
    {actualOwner originalSender : Nat} (different : actualOwner ≠ originalSender) :
    carrierCanPublish (.held actualOwner) originalSender = false := by
  simp [carrierCanPublish, different]

theorem a_pending_real_transfer_also_excludes_its_former_sender
    (event owner receiver : Nat) :
    carrierCanPublish (.inFlight event owner receiver) owner = false := rfl

end Hibana.NullableTerminalClosure
