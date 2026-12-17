import Hibana.ImageGuardCoverage

namespace Hibana.PositiveEntrySelector
open EndpointDelegation

/-- The already-required ownership-image check compares the complete global
message sequence. Extract only its payload columns; physical lane recoloring
is irrelevant to this equality. This is not a supplied holder assumption. -/
theorem a_checked_ownership_image_has_the_complete_source_payload_columns
    {image : RustDescriptorImage} {choreo : Choreo}
    {atoms : List DecodedProgramAtom}
    (checked : image.ownershipCheck choreo = true)
    (atomsAt : image.decodeAtoms? = some atoms) :
    atoms.map DecodedProgramAtom.schema = choreo.globalEvents.map GlobalEvent.schema := by
  unfold RustDescriptorImage.ownershipCheck at checked
  split at checked
  next missing => contradiction
  next source normalized columns actualAtoms markers dataAt =>
    obtain ⟨inputSource, _, remaining⟩ := Option.bind_eq_some_iff.mp dataAt
    obtain ⟨inputNormalized, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨inputColumns, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨inputAtoms, inputAtomsAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨inputMarkers, _, written⟩ := Option.bind_eq_some_iff.mp remaining
    have retained : inputAtoms = actualAtoms := congrArg
      (fun data : Source × Normalization × DecodedProgramColumns ×
          List DecodedProgramAtom × List DecodedScopeMarker => data.2.2.2.1)
      (Option.some.inj written)
    have identical : actualAtoms = atoms :=
      retained.symm.trans (Option.some.inj (inputAtomsAt.symm.trans atomsAt))
    have whole := Bool.and_eq_true_iff.mp checked
    have initial := Bool.and_eq_true_iff.mp whole.1
    have scopes := Bool.and_eq_true_iff.mp initial.1
    have messages := Bool.and_eq_true_iff.mp scopes.1
    have exactEvents := beq_iff_eq.mp messages.2
    have selectors := congrArg (List.map GlobalEvent.schema) exactEvents
    simp only [List.map_map] at selectors
    change actualAtoms.map DecodedProgramAtom.schema =
      choreo.globalEvents.map GlobalEvent.schema at selectors
    simpa only [identical] using selectors

/-- A raw owned-operation row and the independently normalized source binding
name one payload selector. Both the occurrence and selector are derived from
the checked image, not from a caller-supplied resource classification. -/
theorem decoded_owned_source_payload_is_the_same_raw_program_atom
    {image : RustDescriptorImage} {choreo : Choreo} {pathIndex event : Nat}
    {facts : OwnedSourceFacts}
    (checked : image.actorRowsCheck choreo = true)
    (decoded : image.ownedSourceFacts? choreo pathIndex event = some facts) :
    ∃ atom, image.eventAtom? event = some atom ∧
      atom.schema = guardMessageSelector facts.binding.message.payload := by
  obtain ⟨data, path, row, entry, dataAt, pathAt, rowAt, entryAt,
    payloadAt, sideAt, bindingAt⟩ :=
    decoded_owned_source_facts_retain_the_exact_source_row decoded
  obtain ⟨sourceAt, normalizedAt, _, _, rowsAt, _⟩ := decoded_actor_order_fields dataAt
  obtain ⟨_, _, _, atoms, _, _, _, _, _, atomsAt, _, _, ownership, _⟩ :=
    accepted_actor_rows_bind_source_operations checked
  have index := decoded_actor_row_lookup_preserves_its_index rowsAt rowAt
  obtain ⟨_, action, actionAt, _⟩ :=
    decoded_actor_rows_bind_operation_identity rowsAt (List.mem_of_getElem? rowAt)
  rw [index] at actionAt
  obtain ⟨atom, _, atomAt, _, _, _, _⟩ := decoded_event_action_binds_logical_view actionAt
  obtain ⟨effect, rawAtoms, effectAt, rawAtomsAt, unique⟩ :=
    decoded_event_atom_is_unique atomAt
  have rawSame := Option.some.inj (rawAtomsAt.symm.trans atomsAt)
  subst rawAtoms
  obtain ⟨sourceEffect, sourceAtom, sourceEffectAt, sourcePosition⟩ :=
    decoded_actor_row_retains_its_unique_source_position rowsAt atomsAt
      (List.mem_of_getElem? rowAt)
  rw [index] at sourceEffectAt
  have sameEffect := Option.some.inj (sourceEffectAt.symm.trans effectAt)
  rw [sameEffect] at sourcePosition
  have selectedSource : (sourceAtom, row.actionId.event) ∈
      atoms.zipIdx.filter (fun item => item.1.effIndex == effect) := by
    rw [resolveUnique?_eq_some_iff.mp sourcePosition]
    simp
  have sourceMember := List.mem_filter.mp selectedSource
  have sourceAtIndex := List.mem_zipIdx_iff_getElem?.mp sourceMember.1
  have sourceInAtoms : sourceAtom ∈ atoms := List.mem_of_getElem? sourceAtIndex
  have matched : sourceAtom ∈ atoms.filter (fun item => item.effIndex = effect) :=
    List.mem_filter.mpr ⟨sourceInAtoms, by simpa using sourceMember.2⟩
  rw [unique] at matched
  have sameAtom : sourceAtom = atom := by simpa using matched
  rw [sameAtom] at sourceAtIndex
  have key : entry.1 = row.actionId.event := beq_iff_eq.mp
    (List.find?_some (p := fun item : Nat × Binding =>
      item.1 == row.actionId.event) entryAt)
  have bindingMember : (row.actionId.event, entry.2) ∈ path.bindings := by
    rw [← key]
    exact List.mem_of_find?_eq_some entryAt
  have sourceSelector := normalized_guard_binding_has_its_global_selector
    sourceAt normalizedAt (List.mem_of_getElem? pathAt) bindingMember
  have imageSelectors :=
    a_checked_ownership_image_has_the_complete_source_payload_columns ownership atomsAt
  rw [← imageSelectors, List.getElem?_map, sourceAtIndex] at sourceSelector
  refine ⟨atom, atomAt, ?_⟩
  simpa only [bindingAt, Option.map_some, Option.some.injEq] using sourceSelector

private theorem a_local_receive_has_its_distinct_receiver_view
    {view sender receiver label schema peer receivedLabel receivedSchema : Nat}
    (projected : Choreo.localAction? view sender receiver label schema =
      some (.recv peer receivedLabel receivedSchema)) :
    view = receiver ∧ view ≠ sender := by
  cases fromEq : Nat.beq view sender with
  | false =>
    cases toEq : Nat.beq view receiver with
    | false => simp [Choreo.localAction?, fromEq, toEq] at projected
    | true => exact ⟨Nat.eq_of_beq_eq_true toEq, Nat.ne_of_beq_eq_false fromEq⟩
  | true =>
    cases toEq : Nat.beq view receiver with
    | false => simp [Choreo.localAction?, fromEq, toEq] at projected
    | true =>
      by_cases zero : schema = 0 <;>
        simp [Choreo.localAction?, fromEq, toEq, zero] at projected

/-- The existing role-event direction byte is not an independent assumption:
decoding an actual receive action forces its raw flags to mean receive. -/
theorem a_decoded_receive_action_has_the_raw_receive_direction
    {image : RustDescriptorImage} {event peer label schema : Nat}
    (decoded : image.eventAction? event = some (.recv peer label schema)) :
    ∃ flags, image.eventFlags? event = some flags ∧ flags / 2 = 2 := by
  obtain ⟨atom, view, atomAt, viewAt, projected, _, _⟩ :=
    decoded_event_action_binds_logical_view decoded
  have views := a_local_receive_has_its_distinct_receiver_view projected
  have distinct : atom.sender ≠ atom.receiver := by
    intro same
    exact views.2 (views.1.trans same.symm)
  unfold RustDescriptorImage.eventView? at viewAt
  by_cases roleValid : image.role < image.roleCount
  · simp only [roleValid, if_pos, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, atomAt] at viewAt
    obtain ⟨flags, flagsAt, remaining⟩ := Option.bind_eq_some_iff.mp viewAt
    obtain ⟨actualView, parsed, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨columns, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    split at remaining
    next allowed =>
      have sameView := Option.some.inj remaining
      subst actualView
      change (if flags < 6 then
        if atom.sender = atom.receiver then
          if flags / 2 = 0 then some atom.sender else none
        else match flags / 2 with
          | 1 => some atom.sender
          | 2 => some atom.receiver
          | _ => none
        else none) = some view at parsed
      by_cases bounded : flags < 6
      · simp only [bounded, if_pos, distinct, if_false] at parsed
        have directions : flags / 2 = 0 ∨ flags / 2 = 1 ∨ flags / 2 = 2 := by omega
        rcases directions with zero | one | two
        · simp [zero] at parsed
        · have same : atom.sender = view := by simpa [one] using parsed
          exact False.elim (views.2 same.symm)
        · exact ⟨flags, flagsAt, two⟩
      · simp [bounded] at parsed
    next rejected => simp at remaining
  · simp [roleValid] at viewAt

private theorem raw_owned_receive_query_uses_its_decoded_atom
    {image : RustDescriptorImage} {atoms : List DecodedProgramAtom}
    {atom : DecodedProgramAtom} {event role flags : Nat}
    (atomsAt : image.decodeAtoms? = some atoms)
    (atomAt : image.eventAtom? event = some atom)
    (flagsAt : image.eventFlags? event = some flags)
    (receiving : flags / 2 = 2) (payload : atom.schema = 4294967296 + role) :
    decodedOwnedReceiveRow? image atoms event = some (some (role, event)) := by
  unfold RustDescriptorImage.eventAtom? at atomAt
  obtain ⟨effect, effectAt, remaining⟩ := Option.bind_eq_some_iff.mp atomAt
  have selected : resolveUnique? (atoms.filter fun atom => atom.effIndex = effect) =
      some atom := by simpa only [atomsAt, Option.bind_some] using remaining
  simp only [decodedOwnedReceiveRow?, flagsAt, effectAt, selected, Option.bind_eq_bind,
    Option.bind_some, receiving, payload, true_and, Option.pure_def]
  simp

/-- Every source receive of G is a raw G receive in the immutable image.
Neither the active path nor the current owner shrinks the population. -/
theorem every_source_guard_receive_is_a_raw_guard_receive
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {pathIndex event role : Nat} {facts : OwnedSourceFacts}
    (checked : image.actorRowsCheck choreo = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (decoded : image.ownedSourceFacts? choreo pathIndex event = some facts)
    (resource : facts.resource.role = role) (receiving : facts.side = .receive) :
    decodedOwnedReceiveRow? image atoms event = some (some (role, event)) := by
  obtain ⟨data, path, row, entry, dataAt, _, rowAt, _, payloadAt, sideAt, bindingAt⟩ :=
    decoded_owned_source_facts_retain_the_exact_source_row decoded
  have rowsAt := (decoded_actor_order_fields dataAt).2.2.2.2.1
  have index := decoded_actor_row_lookup_preserves_its_index rowsAt rowAt
  obtain ⟨_, action, actionAt, actionSide⟩ :=
    decoded_actor_rows_bind_operation_identity rowsAt (List.mem_of_getElem? rowAt)
  rw [index] at actionAt
  have actualSide : row.actionId.side = Side.receive := sideAt.trans receiving
  obtain ⟨atom, atomAt, selector⟩ :=
    decoded_owned_source_payload_is_the_same_raw_program_atom checked decoded
  have payload : atom.schema = 4294967296 + role := by
    simpa only [bindingAt, payloadAt, guardMessageSelector, resource] using selector
  cases action with
  | send peer label schema => simp [actualSide] at actionSide
  | «local» label schema => simp [actualSide] at actionSide
  | recv peer label schema =>
    obtain ⟨flags, flagsAt, direction⟩ :=
      a_decoded_receive_action_has_the_raw_receive_direction actionAt
    exact raw_owned_receive_query_uses_its_decoded_atom atomsAt atomAt flagsAt direction payload

theorem the_existing_guard_slice_covers_all_normalized_source_receipts
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role first length event : Nat}
    {expected : List (Nat × Nat)} {actual : List Nat}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount)
    (member : event ∈ allGuardReceiveRows image choreo role) :
    event ∈ (actual.drop first).take length := by
  cases dataAt : image.decodeActorOrder? choreo with
  | none => simp [allGuardReceiveRows, dataAt] at member
  | some data =>
    simp only [allGuardReceiveRows, dataAt] at member
    obtain ⟨pathIndex, _, inRows⟩ := List.mem_flatMap.mp member
    have accepted := (List.mem_filter.mp inRows).2
    cases factsAt : image.ownedSourceFacts? choreo pathIndex event with
    | none => simp [factsAt] at accepted
    | some facts =>
      have mode : facts.resource.role = role ∧ facts.side = Side.receive := by
        simpa only [factsAt, Option.any_some, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] using accepted
      have raw := every_source_guard_receive_is_a_raw_guard_receive
        sourceChecked atomsAt factsAt mode.1 mode.2
      have rowBound : event < image.eventCount := by
        by_cases bounded : event < image.eventCount
        · exact bounded
        · have absent : image.eventFlags? event = none := by
            simp [RustDescriptorImage.eventFlags?, bounded]
          simp [decodedOwnedReceiveRow?, absent] at raw
      exact a_checked_entry_slice_contains_every_decoded_receive_of_its_resource
        catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound rowBound raw

/-- Reading all existing catalog bits establishes the complete source receipt
barrier. The guard tag is the actual issued-header observation, not a flag. -/
theorem the_live_complete_catalog_check_establishes_the_source_barrier
    {image : RustDescriptorImage} {choreo : Choreo} {atoms : List DecodedProgramAtom}
    {entry role first length : Nat} {snapshot : ActorProgressObservation}
    {expected : List (Nat × Nat)} {actual : List Nat}
    (sourceChecked : image.actorRowsCheck choreo = true)
    (catalogChecked : image.ownedRecoveryIndexCheck = true)
    (atomsAt : image.decodeAtoms? = some atoms)
    (expectedAt : image.expectedOwnedReceipts? = some expected)
    (actualAt : image.decodeOwnedReceipts? = some actual)
    (entryBound : entry < image.rollEntryViewCount)
    (entryAt : image.decodeEntryReceipts? entry = some (role, first, length))
    (roleBound : role < image.roleCount)
    (absent : observedResourceTag? snapshot role = none)
    (done : ((actual.drop first).take length).all snapshot.doneState.done = true) :
    receiptBarrier role (allGuardReceiveRows image choreo role) snapshot := by
  refine ⟨absent, ?_⟩
  intro event member
  exact List.all_eq_true.mp done event
    (the_existing_guard_slice_covers_all_normalized_source_receipts sourceChecked
      catalogChecked atomsAt expectedAt actualAt entryBound entryAt roleBound member)

end Hibana.PositiveEntrySelector
