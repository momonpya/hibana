import Hibana.ImageGuardCatalog

namespace Hibana.PositiveEntrySelector
open EndpointDelegation

/-- The selector already stored by the immutable program atom. This proof
conversion adds neither a public codec nor a second runtime payload kind. -/
def guardMessageSelector (payload : Payload) : Nat :=
  match payload with
  | .wire schema => schema
  | .endpoint resource => 4294967296 + resource.role

private theorem source_message_indices_are_complete (source : Source) (start : Nat) :
    (source.messageEntries start).map Prod.fst = List.range' start source.eventCount := by
  induction source generalizing start with
  | send message => simp [Source.messageEntries, Source.eventCount]
  | seq left right ihLeft ihRight
  | par left right ihLeft ihRight
  | route resolver left right ihLeft ihRight =>
      simp only [Source.messageEntries, Source.eventCount, List.map_append,
        ihLeft, ihRight]
      exact List.range'_append_1
  | roll body ih => simpa only [Source.messageEntries, Source.eventCount] using ih start

/-- Ownership elaboration and ordinary global atoms retain the identical
payload-selector sequence. Parallel lane recoloring changes no payload. -/
theorem source_ownership_payloads_are_the_global_payloads
    {choreo : Choreo} {source : Source}
    (decoded : choreo.ownershipSource? = some source) (start : Nat) :
    (source.messageEntries start).map (fun entry => guardMessageSelector entry.2.payload) =
      choreo.globalEvents.map GlobalEvent.schema := by
  induction choreo generalizing source start with
  | send sender receiver label selector =>
      change (do
        let payload ← (if selector < 4294967296 then some (Payload.wire selector)
          else if selector - 4294967296 < 256 then
            some (.endpoint { component := 0, role := selector - 4294967296 }) else none)
        pure (Source.send {
          sender := { component := 0, role := sender }
          receiver := { component := 0, role := receiver }
          label, payload })) = some source at decoded
      split at decoded
      next wire =>
        cases Option.some.inj decoded
        rfl
      next owned =>
        split at decoded
        next bounded =>
          cases Option.some.inj decoded
          simp only [Source.messageEntries, List.map_cons, List.map_nil,
            guardMessageSelector, Choreo.globalEvents, Choreo.globalEventsFrom,
            Choreo.compiledOccurrences, compiledSourceFrom,
            CompiledOccurrence.globalEventFrom, List.cons.injEq, and_true]
          omega
        next invalid => simp at decoded
  | seq left right ihLeft ihRight =>
      change (left.ownershipSource?).bind _ = some source at decoded
      obtain ⟨first, firstAt, tail⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨second, secondAt, same⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj same
      simp only [Source.messageEntries, List.map_append]
      rw [ihLeft firstAt, ihRight secondAt]
      simp [Choreo.globalEvents, Choreo.globalEventsFrom,
        Choreo.compiledOccurrences, compiledSourceFrom, List.map_append]
  | par left right ihLeft ihRight =>
      change (left.ownershipSource?).bind _ = some source at decoded
      obtain ⟨first, firstAt, tail⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨second, secondAt, same⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj same
      simp only [Source.messageEntries, List.map_append]
      rw [ihLeft firstAt, ihRight secondAt]
      simp [Choreo.globalEvents, Choreo.globalEventsFrom,
        Choreo.compiledOccurrences, mergeParallelOccurrences, compiledSourceFrom,
        List.map_append, List.map_map, CompiledOccurrence.globalEventFrom]
  | route authority left right ihLeft ihRight =>
      change (left.ownershipSource?).bind _ = some source at decoded
      obtain ⟨first, firstAt, tail⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨second, secondAt, same⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj same
      simp only [Source.messageEntries, List.map_append]
      rw [ihLeft firstAt, ihRight secondAt]
      simp [Choreo.globalEvents, Choreo.globalEventsFrom,
        Choreo.compiledOccurrences, mergeRouteOccurrences, compiledSourceFrom,
        List.map_append]
  | roll body ih =>
      change (body.ownershipSource?).bind _ = some source at decoded
      obtain ⟨inner, innerAt, same⟩ := Option.bind_eq_some_iff.mp decoded
      cases Option.some.inj same
      simpa only [Source.messageEntries, Choreo.globalEvents,
        Choreo.globalEventsFrom, Choreo.compiledOccurrences] using ih innerAt start

private theorem source_message_is_at_its_occurrence
    {source : Source} {event : Nat} {message : Message}
    (member : (event, message) ∈ source.messageEntries 0) :
    (source.messageEntries 0)[event]? = some (event, message) := by
  have indices := source_message_indices_are_complete source 0
  obtain ⟨position, locatedAt⟩ := List.mem_iff_getElem?.mp member
  have bound := (List.getElem?_eq_some_iff.mp locatedAt).1
  have lengths := congrArg List.length indices
  simp only [List.length_map, List.length_range'] at lengths
  have identity := congrArg (fun rows => rows[position]?) indices
  simp only [List.getElem?_map, locatedAt, Option.map_some] at identity
  rw [List.getElem?_range' (by omega)] at identity
  have same : event = position := by
    simpa only [Nat.one_mul, Nat.zero_add] using Option.some.inj identity
  simpa only [same] using locatedAt

/-- An elaborated receive's payload is the payload at that one immutable
global occurrence. This closes the source-to-byte selector step independently
of current choices and without supplying an assumed resource identity. -/
theorem normalized_guard_binding_has_its_global_selector
    {choreo : Choreo} {source : Source} {normalized : Normalization}
    {path : NormalizedPath} {event : Nat} {binding : Binding}
    (sourceAt : choreo.ownershipSource? = some source)
    (accepted : normalize source = some normalized)
    (selected : path ∈ normalized.paths)
    (member : (event, binding) ∈ path.bindings) :
    (choreo.globalEvents.map GlobalEvent.schema)[event]? =
      some (guardMessageSelector binding.message.payload) := by
  obtain ⟨issuance, run, elaborated, _, mapped⟩ :=
    accepted_normalized_path_has_a_solved_source_derivation accepted selected
  obtain ⟨⟨sourceEvent, symbolic⟩, present, lowered⟩ :=
    successful_option_mapM_has_input mapped (event, binding) member
  obtain ⟨value, valueAt, written⟩ := Option.bind_eq_some_iff.mp lowered
  have same := Option.some.inj written
  cases same
  have messageAt := (instantiated_binding_retains_message_and_actor_references valueAt).1
  have sourceMember : (event, binding.message) ∈ source.messageEntries 0 := by
    apply (elaboration_retains_exact_source_message_occurrences elaborated).subset
    exact List.mem_map.mpr ⟨(event, symbolic), present, by simp only [messageAt]⟩
  have located := source_message_is_at_its_occurrence sourceMember
  rw [← source_ownership_payloads_are_the_global_payloads sourceAt 0,
    List.getElem?_map, located]
  rfl

end Hibana.PositiveEntrySelector
