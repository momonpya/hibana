import Hibana.LinearGuardRoundTrip

namespace Hibana.PositiveEntrySelector

/-- The exact fields used by the existing owned-receipt catalog. No selected
source path, held view, current branch, or observed execution subset occurs in
this query. All local row indices are visited by expectedOwnedReceipts?. -/
def decodedOwnedReceiveRow? (image : RustDescriptorImage)
    (atoms : List DecodedProgramAtom) (row : Nat) : Option (Option (Nat × Nat)) := do
  let flags ← image.eventFlags? row
  let effect ← image.eventEffIndex? row
  let atom ← resolveUnique? (atoms.filter fun atom => atom.effIndex = effect)
  pure (if flags / 2 = 2 ∧ 4294967296 ≤ atom.schema then
    some (atom.schema - 4294967296, row) else none)

private theorem successful_mapM_retains_each_actual_result
    {α β : Type} {query : α → Option β} {inputs : List α} {outputs : List β}
    {input : α} {output : β}
    (mapped : inputs.mapM query = some outputs)
    (present : input ∈ inputs) (result : query input = some output) : output ∈ outputs := by
  induction inputs generalizing outputs with
  | nil => simp at present
  | cons head tail ih =>
      cases headAt : query head with
      | none => simp [headAt] at mapped
      | some value =>
        cases tailAt : tail.mapM query with
        | none => simp [headAt, tailAt] at mapped
        | some rest =>
          have same : outputs = value :: rest :=
            (Option.some.inj (by simpa [headAt, tailAt] using mapped)).symm
          rw [same]
          rcases List.mem_cons.mp present with rfl | present
          · have identical := Option.some.inj (headAt.symm.trans result)
            simp only [identical, List.mem_cons, true_or]
          · exact List.mem_cons_of_mem _ (ih tailAt present)

/-- Every actual descriptor receive of G is in the complete expected catalog.
The resource and row domains are the image's existing bounded domains; neither
one is inferred from a current holder or a completed execution prefix. -/
theorem every_decoded_owned_receive_is_in_the_complete_expected_catalog
    {image : RustDescriptorImage} {atoms : List DecodedProgramAtom}
    {role row : Nat} {expected : List (Nat × Nat)}
    (hasEntries : 0 < image.rollEntryViewCount)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (roleBound : role < image.roleCount) (rowBound : row < image.eventCount)
    (received : decodedOwnedReceiveRow? image atoms row = some (some (role, row))) :
    (role, row) ∈ expected := by
  have nonzero : image.rollEntryViewCount ≠ 0 := Nat.ne_of_gt hasEntries
  unfold RustDescriptorImage.expectedOwnedReceipts? at expectedAt
  simp only [nonzero, if_false, atomsAt] at expectedAt
  change ((List.range image.eventCount).mapM
    (decodedOwnedReceiveRow? image atoms)).bind _ = some expected at expectedAt
  obtain ⟨raw, mapped, written⟩ := Option.bind_eq_some_iff.mp expectedAt
  have identity : expected = (List.range image.roleCount).flatMap (fun resource =>
      (raw.filterMap id).filter fun receipt => receipt.1 == resource) :=
    (Option.some.inj written).symm
  have rawMember := successful_mapM_retains_each_actual_result mapped
    (List.mem_range.mpr rowBound) received
  have projected : (role, row) ∈ raw.filterMap id :=
    List.mem_filterMap.mpr ⟨some (role, row), rawMember, rfl⟩
  rw [identity]
  exact List.mem_flatMap.mpr ⟨role, List.mem_range.mpr roleBound,
    List.mem_filter.mpr ⟨projected, beq_iff_eq.mpr rfl⟩⟩

/-- The existing source-validated slice is complete even for rows not yet
observed, and for repeated rows whose done bits could otherwise be reset.
This connects a raw descriptor receive to the exact immutable range consumed
by roll-entry recovery. No extra receipt table is introduced. -/
theorem a_checked_entry_slice_contains_every_decoded_receive_of_its_resource
    {image : RustDescriptorImage} {atoms : List DecodedProgramAtom}
    {entry role first length row : Nat}
    {expected : List (Nat × Nat)} {actual : List Nat}
    (checked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount) (rowBound : row < image.eventCount)
    (received : decodedOwnedReceiveRow? image atoms row = some (some (role, row))) :
    row ∈ (actual.drop first).take length := by
  have expectedMember := every_decoded_owned_receive_is_in_the_complete_expected_catalog
    (by omega) atomsAt expectedAt roleBound rowBound received
  have checkedEntry := accepted_owned_recovery_entries_are_complete
    expectedAt actualAt checked entry entryBound
  simp only [RustDescriptorImage.ownedEntryReceiptsCheck, entryAt, atomsAt,
    Bool.and_eq_true] at checkedEntry
  have exactSlice : (actual.drop first).take length =
      (expected.filter fun receipt => receipt.1 == role).map Prod.snd :=
    beq_iff_eq.mp checkedEntry.2
  rw [exactSlice]
  exact List.mem_map.mpr ⟨(role, row),
    List.mem_filter.mpr ⟨expectedMember, beq_iff_eq.mpr rfl⟩, rfl⟩

/-- A live check over every row in the existing slice therefore cannot hide
an unfinished G receipt by omitting that row from a convenient history. -/
theorem checking_all_catalog_done_bits_checks_every_decoded_guard_receipt
    {image : RustDescriptorImage} {atoms : List DecodedProgramAtom}
    {entry role first length row : Nat}
    {expected : List (Nat × Nat)} {actual : List Nat}
    {snapshot : ActorProgressObservation}
    (checked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount) (rowBound : row < image.eventCount)
    (received : decodedOwnedReceiveRow? image atoms row = some (some (role, row)))
    (complete : ((actual.drop first).take length).all snapshot.doneState.done = true) :
    snapshot.doneState.done row = true := by
  exact List.all_eq_true.mp complete row
    (a_checked_entry_slice_contains_every_decoded_receive_of_its_resource
      checked atomsAt expectedAt actualAt entryBound entryAt roleBound rowBound received)

end Hibana.PositiveEntrySelector
