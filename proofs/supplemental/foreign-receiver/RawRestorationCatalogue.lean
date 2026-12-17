import RetainedHandoffCounts

/-! Complete finite classification of a queried full EndpointKey.
The raw scan includes unselected source arms. Physical references on every
queried transfer must be concrete. The local partition then names each real
receipt/acceptance row exactly once; neither a missing row nor an additional
same-role/different-component row can count as a member. These are immutable
source/image checks, independent of history and of any custody conclusion.
-/

namespace Hibana.RawRestorationCatalogue
open EndpointDelegation RetainedHandoffCounts

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

structure RawBoundary where
  message : Message
  sender : Nat
  receiver : Nat
  side : Side
  deriving DecidableEq

def rawBoundary? (data : DecodedActorOrder) (event : Nat) : Option RawBoundary := do
  let row ← data.rows[event]?
  let (_, message) ← (data.source.messageEntries 0).find?
    (fun entry => entry.1 == row.actionId.event)
  let (sender, receiver) ← data.columns.actorBindings[row.actionId.event]?
  pure { message, sender, receiver, side := row.actionId.side }

def allRawTransfersFixed (data : DecodedActorOrder) (key : EndpointKey) : Bool :=
  (data.source.messageEntries 0).all fun (event, message) =>
    if message.payload = .endpoint key then
      match data.columns.actorBindings[event]? with
      | some (sender, receiver) => sender < 256 && receiver < 256
      | none => false
    else true

def receives (actor : Nat) (key : EndpointKey) (row : RawBoundary) : Bool :=
  decide (row.message.payload = .endpoint key ∧ row.side = .receive ∧ row.receiver = actor)

def accepts (actor : Nat) (key : EndpointKey) (row : RawBoundary) : Bool :=
  decide (row.message.payload = .endpoint key ∧ row.side = .send ∧ row.sender = actor)

def partitionCheck (data : DecodedActorOrder) (actor : Nat) (key : EndpointKey)
    (incoming outgoing : List Nat) : Bool :=
  decide incoming.Nodup && decide outgoing.Nodup &&
    (incoming ++ outgoing).all (fun event => event < data.rows.length) &&
    (List.range data.rows.length).all fun event =>
      match rawBoundary? data event with
      | none => false
      | some row =>
          incoming.count event == (if receives actor key row then 1 else 0) &&
            outgoing.count event == (if accepts actor key row then 1 else 0)

private theorem normalized_binding_is_an_immutable_source_message
    {source : Source} {normalized : Normalization} {path : NormalizedPath}
    {event : Nat} {binding : Binding}
    (accepted : normalize source = some normalized) (selected : path ∈ normalized.paths)
    (member : (event, binding) ∈ path.bindings) :
    (event, binding.message) ∈ source.messageEntries 0 := by
  obtain ⟨issuance, run, elaborated, _, mapped⟩ :=
    accepted_normalized_path_has_a_solved_source_derivation accepted selected
  obtain ⟨⟨sourceEvent, symbolic⟩, present, lowered⟩ :=
    successful_option_mapM_has_input mapped (event, binding) member
  obtain ⟨value, valueAt, written⟩ := Option.bind_eq_some_iff.mp lowered
  have same := Option.some.inj written
  cases same
  have messageAt := (instantiated_binding_retains_message_and_actor_references valueAt).1
  apply (elaboration_retains_exact_source_message_occurrences elaborated).subset
  exact List.mem_map.mpr ⟨(event, symbolic), present,
    by simp only [messageAt]⟩

private theorem ordered_message_lookup
    {α : Type} {entries : List (Nat × α)} {event : Nat} {value : α}
    (ordered : entries.Pairwise (fun left right => left.1 < right.1))
    (member : (event, value) ∈ entries) :
    entries.find? (fun entry => entry.1 == event) = some (event, value) := by
  induction entries with
  | nil => simp at member
  | cons head tail ih =>
      have parts := List.pairwise_cons.mp ordered
      rcases List.mem_cons.mp member with same | member
      · subst head
        have identity : (event == event) = true := decide_eq_true rfl
        simp only [List.find?_cons, identity]
      · have less := parts.1 _ member
        have different : head.1 ≠ event := by omega
        simpa [different] using ih parts.2 member

theorem the_existing_ownership_check_matches_all_decoded_paths
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    (decoded : image.decodeActorOrder? choreo = some data)
    (ownership : image.ownershipCheck choreo = true)
    (owned : choreo.hasOwnedPayload = true) :
    ∀ path ∈ data.normalized.paths,
      data.columns.sourcePathMatches data.markers path = true := by
  obtain ⟨sourceAt, normalizedAt, columnsAt, markersAt, _, _⟩ := decoded_actor_order_fields decoded
  obtain ⟨source, normalized, columns, atoms, markers, sourceFound, normalizedFound,
    columnsFound, _, markersFound, _, paths⟩ :=
    accepted_owned_program_binds_source_ownership ownership owned
  have sourceSame := Option.some.inj (sourceFound.symm.trans sourceAt)
  subst source
  have normalizedSame := Option.some.inj (normalizedFound.symm.trans normalizedAt)
  subst normalized
  have columnsSame := Option.some.inj (columnsFound.symm.trans columnsAt)
  subst columns
  have markersSame := Option.some.inj (markersFound.symm.trans markersAt)
  subst markers
  exact paths

/-- Raw actor references are interpreted with the existing source ownership
translation. A future arm choice cannot change either accepted reference. -/
theorem a_queried_actual_source_identity_has_its_exact_raw_boundary
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {pathIndex event eff : Nat} {binding : Binding} {side : Side} {key : EndpointKey}
    (decoded : image.decodeActorOrder? choreo = some data)
    (paths : ∀ path ∈ data.normalized.paths,
      data.columns.sourcePathMatches data.markers path = true)
    (fixed : allRawTransfersFixed data key = true)
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, side))
    (payload : binding.message.payload = .endpoint key) :
    event < data.rows.length ∧ rawBoundary? data event = some {
      message := binding.message, sender := binding.senderActor,
      receiver := binding.receiverActor, side } := by
  unfold sourceOperationIdentity? at identity
  simp only [decoded, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at identity
  obtain ⟨path, pathAt, row, rowAt, entry, entryAt, actual, effectAt, same⟩ := identity
  have bindingSame : entry.2 = binding :=
    congrArg (fun triple : Nat × Binding × Side => triple.2.1) same
  have sideSame : row.actionId.side = side :=
    congrArg (fun triple : Nat × Binding × Side => triple.2.2) same
  have entryEvent := beq_iff_eq.mp (List.find?_some
    (p := fun pair : Nat × Binding => pair.1 == row.actionId.event) entryAt)
  have selected := List.mem_of_getElem? pathAt
  have member := List.mem_of_find?_eq_some entryAt
  have sourceMember := normalized_binding_is_an_immutable_source_message
    (decoded_actor_order_fields decoded).2.1 selected member
  have rawMember : (row.actionId.event, binding.message) ∈ data.source.messageEntries 0 := by
    simpa only [entryEvent, bindingSame] using sourceMember
  have rawAt := ordered_message_lookup (source_occurrence_enumeration_increases data.source 0) rawMember
  have rawChecked := List.all_eq_true.mp fixed (row.actionId.event, binding.message) rawMember
  obtain ⟨sender, receiver, actorsAt, senderAt, receiverAt⟩ :=
    matching_source_path_has_the_source_actors (paths path selected) member
  have references : data.columns.actorBindings[row.actionId.event]? = some (sender, receiver) := by
    simpa only [entryEvent] using actorsAt
  have concrete : sender < 256 ∧ receiver < 256 := by
    simpa only [allRawTransfersFixed, payload, if_true, references,
      Bool.and_eq_true, decide_eq_true_eq] using rawChecked
  have senderSame : sender = binding.senderActor := by
    have direct := fixed_actor_reference_is_choice_independent data.columns
      (sourcePathArm? data.markers path) concrete.1
    exact Option.some.inj (direct.symm.trans (by simpa only [bindingSame] using senderAt))
  have receiverSame : receiver = binding.receiverActor := by
    have direct := fixed_actor_reference_is_choice_independent data.columns
      (sourcePathArm? data.markers path) concrete.2
    exact Option.some.inj (direct.symm.trans (by simpa only [bindingSame] using receiverAt))
  refine ⟨(List.getElem?_eq_some_iff.mp rowAt).1, ?_⟩
  simp only [rawBoundary?, Option.bind_eq_bind, rowAt, rawAt, references, Option.bind_some, Option.pure_def,
    senderSame, receiverSame, sideSame]

theorem a_partitioned_row_has_exact_receipt_and_acceptance_counts
    {data : DecodedActorOrder} {actor event : Nat} {key : EndpointKey}
    {incoming outgoing : List Nat} {row : RawBoundary}
    (partition : partitionCheck data actor key incoming outgoing = true)
    (bound : event < data.rows.length) (located : rawBoundary? data event = some row) :
    incoming.count event = (if receives actor key row then 1 else 0) ∧
      outgoing.count event = (if accepts actor key row then 1 else 0) := by
  have all := (Bool.and_eq_true_iff.mp partition).2
  have one := List.all_eq_true.mp all event (List.mem_range.mpr bound)
  simpa only [located, Bool.and_eq_true, beq_iff_eq] using one

theorem a_complete_partition_has_no_duplicate_boundary_rows
    {data : DecodedActorOrder} {actor : Nat} {key : EndpointKey}
    {incoming outgoing : List Nat}
    (partition : partitionCheck data actor key incoming outgoing = true) :
    incoming.Nodup ∧ outgoing.Nodup := by
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp partition).1).1
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp first).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp first).2⟩

theorem every_actual_queried_receipt_is_catalogued_exactly_once
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {pathIndex event eff actor : Nat} {binding : Binding} {key : EndpointKey}
    {incoming outgoing : List Nat}
    (decoded : image.decodeActorOrder? choreo = some data)
    (paths : ∀ path ∈ data.normalized.paths,
      data.columns.sourcePathMatches data.markers path = true)
    (fixed : allRawTransfersFixed data key = true)
    (partition : partitionCheck data actor key incoming outgoing = true)
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, .receive))
    (payload : binding.message.payload = .endpoint key)
    (receiver : binding.receiverActor = actor) :
    incoming.count event = 1 ∧ outgoing.count event = 0 := by
  have raw := a_queried_actual_source_identity_has_its_exact_raw_boundary
    decoded paths fixed identity payload
  have counts := a_partitioned_row_has_exact_receipt_and_acceptance_counts partition raw.1 raw.2
  simpa [receives, accepts, payload, receiver] using counts

theorem every_actual_queried_acceptance_is_catalogued_exactly_once
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {pathIndex event eff actor : Nat} {binding : Binding} {key : EndpointKey}
    {incoming outgoing : List Nat}
    (decoded : image.decodeActorOrder? choreo = some data)
    (paths : ∀ path ∈ data.normalized.paths,
      data.columns.sourcePathMatches data.markers path = true)
    (fixed : allRawTransfersFixed data key = true)
    (partition : partitionCheck data actor key incoming outgoing = true)
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, .send))
    (payload : binding.message.payload = .endpoint key)
    (sender : binding.senderActor = actor) :
    incoming.count event = 0 ∧ outgoing.count event = 1 := by
  have raw := a_queried_actual_source_identity_has_its_exact_raw_boundary
    decoded paths fixed identity payload
  have counts := a_partitioned_row_has_exact_receipt_and_acceptance_counts partition raw.1 raw.2
  simpa [receives, accepts, payload, sender] using counts

theorem a_different_full_key_cannot_be_a_queried_receipt
    {actor : Nat} {key other : EndpointKey} {row : RawBoundary}
    (payload : row.message.payload = .endpoint other) (different : other ≠ key) :
    receives actor key row = false ∧ accepts actor key row = false := by
  simp [receives, accepts, payload, different]

theorem an_unlisted_or_duplicate_actual_receipt_declines_the_partition
    {data : DecodedActorOrder} {actor event : Nat} {key : EndpointKey}
    {incoming outgoing : List Nat} {row : RawBoundary}
    (bound : event < data.rows.length) (located : rawBoundary? data event = some row)
    (receipt : receives actor key row = true) (wrong : incoming.count event ≠ 1) :
    partitionCheck data actor key incoming outgoing = false := by
  cases accepted : partitionCheck data actor key incoming outgoing with
  | false => rfl
  | true =>
      have exactCount := (a_partitioned_row_has_exact_receipt_and_acceptance_counts accepted bound located).1
      simp only [receipt, if_true] at exactCount
      exact False.elim (wrong exactCount)

private theorem an_actual_identity_has_its_raw_message_and_side
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {pathIndex event eff : Nat} {binding : Binding} {side : Side} {raw : RawBoundary}
    (decoded : image.decodeActorOrder? choreo = some data)
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, side))
    (located : rawBoundary? data event = some raw) :
    raw.message = binding.message ∧ raw.side = side := by
  unfold sourceOperationIdentity? at identity
  simp only [decoded, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at identity
  obtain ⟨path, pathAt, row, rowAt, entry, entryAt, actual, effectAt, same⟩ := identity
  have bindingSame : entry.2 = binding :=
    congrArg (fun triple : Nat × Binding × Side => triple.2.1) same
  have sideSame : row.actionId.side = side :=
    congrArg (fun triple : Nat × Binding × Side => triple.2.2) same
  have entryEvent := beq_iff_eq.mp (List.find?_some
    (p := fun pair : Nat × Binding => pair.1 == row.actionId.event) entryAt)
  have member := normalized_binding_is_an_immutable_source_message
    (decoded_actor_order_fields decoded).2.1 (List.mem_of_getElem? pathAt)
    (List.mem_of_find?_eq_some entryAt)
  have rawMember : (row.actionId.event, binding.message) ∈ data.source.messageEntries 0 := by
    simpa only [entryEvent, bindingSame] using member
  have rawAt := ordered_message_lookup (source_occurrence_enumeration_increases data.source 0) rawMember
  unfold rawBoundary? at located
  simp only [Option.bind_eq_bind, rowAt, rawAt, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at located
  obtain ⟨actors, actorsAt, sameRaw⟩ := located
  have messageSame := congrArg RawBoundary.message sameRaw
  have actualSide := congrArg RawBoundary.side sameRaw
  exact ⟨messageSame.symm, actualSide.symm.trans sideSame⟩

/-- Completeness in both directions. The lists count exactly the actual
queried binding's local receive/send rows and count no other payload. -/
theorem the_raw_catalogue_classifies_every_actual_source_identity_exactly
    {image : RustDescriptorImage} {choreo : Choreo} {data : DecodedActorOrder}
    {pathIndex event eff actor : Nat} {binding : Binding} {side : Side} {key : EndpointKey}
    {incoming outgoing : List Nat}
    (decoded : image.decodeActorOrder? choreo = some data)
    (paths : ∀ path ∈ data.normalized.paths,
      data.columns.sourcePathMatches data.markers path = true)
    (fixed : allRawTransfersFixed data key = true)
    (partition : partitionCheck data actor key incoming outgoing = true)
    (identity : sourceOperationIdentity? image choreo pathIndex event = some (eff, binding, side)) :
    incoming.count event = (if binding.message.payload = .endpoint key ∧
        side = .receive ∧ binding.receiverActor = actor then 1 else 0) ∧
      outgoing.count event = (if binding.message.payload = .endpoint key ∧
        side = .send ∧ binding.senderActor = actor then 1 else 0) := by
  by_cases payload : binding.message.payload = .endpoint key
  · have raw := a_queried_actual_source_identity_has_its_exact_raw_boundary
      decoded paths fixed identity payload
    have counts := a_partitioned_row_has_exact_receipt_and_acceptance_counts partition raw.1 raw.2
    simpa only [receives, accepts, decide_eq_true_eq] using counts
  · have bound : event < data.rows.length := by
      unfold sourceOperationIdentity? at identity
      simp only [decoded, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at identity
      obtain ⟨path, pathAt, row, rowAt, _⟩ := identity
      exact (List.getElem?_eq_some_iff.mp rowAt).1
    have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp partition).2
      event (List.mem_range.mpr bound)
    cases located : rawBoundary? data event with
    | none => simp only [located, Bool.false_eq_true] at one
    | some raw =>
        have actual := an_actual_identity_has_its_raw_message_and_side decoded identity located
        have counts := a_partitioned_row_has_exact_receipt_and_acceptance_counts partition bound located
        simpa [receives, accepts, actual.1, payload] using counts

theorem a_conditional_raw_transfer_declines_even_if_its_arm_is_unselected
    {data : DecodedActorOrder} {key : EndpointKey} {event sender receiver : Nat}
    {message : Message}
    (member : (event, message) ∈ data.source.messageEntries 0)
    (payload : message.payload = .endpoint key)
    (actors : data.columns.actorBindings[event]? = some (sender, receiver))
    (conditional : 256 ≤ sender ∨ 256 ≤ receiver) :
    allRawTransfersFixed data key = false := by
  cases checked : allRawTransfersFixed data key with
  | false => rfl
  | true =>
      have one := List.all_eq_true.mp checked (event, message) member
      have direct : sender < 256 ∧ receiver < 256 := by
        simpa only [payload, if_true, actors, Bool.and_eq_true, decide_eq_true_eq] using one
      rcases conditional with left | right <;> omega

end Hibana.RawRestorationCatalogue
