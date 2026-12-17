import Hibana.CompatibleGuardHistory
import Hibana.ImageGuardImageFacts

namespace Hibana.PositiveEntryChoice
open EndpointDelegation PositiveEntrySelector

/-- Proof-only certificate read from the same immutable source and descriptor
as one raw receipt row. The runtime catalog is not filtered or replaced by
this record. Every field is a source, image, or bounded decoding obligation. -/
structure PermanentReceiptConflict (image : RustDescriptorImage) (choreo : Choreo)
    (guardEff receiptEvent : Nat) where
  receiptEff : Nat
  scope : Nat
  slot : Nat
  first : Nat
  stop : Nat
  guardArm : RouteArm
  receiptArm : RouteArm
  guardPath : List (Nat × Nat)
  receiptPath : List (Nat × Nat)
  receiptAt : image.eventEffIndex? receiptEvent = some receiptEff
  guardPathAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
    guardEff = some guardPath
  receiptPathAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
    receiptEff = some receiptPath
  guardMember : guardPath.find? (fun row => row.1 == scope) =
    some (scope, encodeRouteArm guardArm)
  receiptMember : receiptPath.find? (fun row => row.1 == scope) =
    some (scope, encodeRouteArm receiptArm)
  opposite : guardArm ≠ receiptArm
  bounded : slot < image.routeScopeCount
  scopeAt : image.decodeRouteScope? slot = some scope
  nonrepeating : sourceEventNonrepeating (canonicalProgramSource choreo) guardEff = true
  bounds : routeBounds? (canonicalProgramSource choreo).markers scope = some (first, stop)
  inside : first ≤ guardEff ∧ guardEff < stop
  resetFree : imageChoiceResetFree image scope = true

/-- The existing complete raw slice contains any actual decoded receive of
the guarded resource, across all normalized paths. No active-arm filtering
occurs in this coverage step. -/
theorem the_complete_raw_slice_contains_every_actual_guard_receive
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role first length : Nat} {expected : List (Nat × Nat)} {actual : List Nat}
    {sample : ActorCommitObservation} {facts : OwnedCommitFacts}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount)
    (decoded : sample.ownedFacts? image choreo = some facts)
    (same : facts.resource.role = role) (receiving : facts.side = .receive) :
    sample.event ∈ (actual.drop first).take length := by
  exact the_existing_guard_slice_covers_all_normalized_source_receipts
    sourceChecked catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound
    (every_decoded_guard_receive_is_in_the_complete_row_population decoded same receiving)

/-- Match a raw receipt certificate back to the attempted operation's exact
decoded source event, then apply the actual-history exclusion theorem. -/
theorem a_raw_receipt_conflict_rejects_its_exact_owned_operation
    {image : RustDescriptorImage} {choreo : Choreo} {session firstCount lastCount : Nat}
    {guard attempted : ActorCommitObservation} {guardWire attemptedWire : OwnedWireObservation}
    {guardFacts attemptedFacts : OwnedCommitFacts}
    (guardChecked : guard.ownedCheck image choreo guardWire session = true)
    (guardDecoded : guard.ownedFacts? image choreo = some guardFacts)
    (history : CheckedChoiceHistory image choreo session
      (guard.after, firstCount) (attempted.before, lastCount))
    (attemptedDecoded : attempted.ownedFacts? image choreo = some attemptedFacts)
    (conflict : PermanentReceiptConflict image choreo guardFacts.effIndex attempted.event) :
    attempted.ownedCheck image choreo attemptedWire session = false := by
  have sourceAt := decoded_owned_commit_retains_its_source_facts attemptedDecoded
  have wireAt := decoded_owned_source_facts_bind_wire_columns sourceAt
  have same : attemptedFacts.effIndex = conflict.receiptEff :=
    Option.some.inj (wireAt.1.symm.trans conflict.receiptAt)
  have attemptedAt : canonicalEventRoutePath? (canonicalProgramSource choreo)
      attemptedFacts.effIndex = some conflict.receiptPath := by
    simpa only [same] using conflict.receiptPathAt
  exact an_incompatible_owned_operation_cannot_follow_the_nonrepeating_guard
    guardChecked guardDecoded conflict.guardPathAt conflict.guardMember
    conflict.bounded conflict.scopeAt conflict.nonrepeating conflict.bounds conflict.inside
    conflict.resetFree history attemptedDecoded attemptedAt conflict.receiptMember conflict.opposite

/-- Every raw row remains checked. A completed row is protected by the
existing no-double-commit rule; an unfinished row needs its exact permanent
source/image incompatibility certificate. Neither case permits an actual
receive of the guarded resource at this cut. -/
theorem a_complete_done_or_incompatible_partition_rejects_every_guard_receive
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role first length session firstCount lastCount : Nat}
    {expected : List (Nat × Nat)} {actual : List Nat}
    {guard attempted : ActorCommitObservation} {guardWire attemptedWire : OwnedWireObservation}
    {guardFacts attemptedFacts : OwnedCommitFacts}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount)
    (guardChecked : guard.ownedCheck image choreo guardWire session = true)
    (guardDecoded : guard.ownedFacts? image choreo = some guardFacts)
    (history : CheckedChoiceHistory image choreo session
      (guard.after, firstCount) (attempted.before, lastCount))
    (partition : ∀ receipt ∈ (actual.drop first).take length,
      attempted.before.doneState.done receipt = true ∨
      Nonempty (PermanentReceiptConflict image choreo guardFacts.effIndex receipt))
    (attemptedDecoded : attempted.ownedFacts? image choreo = some attemptedFacts)
    (same : attemptedFacts.resource.role = role)
    (receiving : attemptedFacts.side = .receive) :
    attempted.ownedCheck image choreo attemptedWire session = false := by
  have member := the_complete_raw_slice_contains_every_actual_guard_receive
    sourceChecked catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound
    attemptedDecoded same receiving
  rcases partition attempted.event member with done | packed
  · cases checked : attempted.ownedCheck image choreo attemptedWire session with
    | false => rfl
    | true =>
      have unfinished := checked_physical_transition_requires_an_unfinished_row
        (a_checked_source_commit_has_its_physical_transition (Bool.and_eq_true_iff.mp checked).1)
      have impossible : true = false := done.symm.trans unfinished
      cases impossible
  · obtain ⟨conflict⟩ := packed
    exact a_raw_receipt_conflict_rejects_its_exact_owned_operation
      guardChecked guardDecoded history attemptedDecoded conflict

end Hibana.PositiveEntryChoice
