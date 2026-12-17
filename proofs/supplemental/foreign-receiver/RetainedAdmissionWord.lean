import RetainedSourceWord

/-! Prepare the next actual source letter with arbitrary retained-child
credits. This uses actual source readiness before I/O, not a successful
post-operation snapshot and not an assumed available affine value. -/

namespace Hibana.RetainedAdmissionWord
open EndpointDelegation RetainedRestorationReset RetainedSourceWord

private instance : ReflBEq Nat where
  rfl {a} := by
    change decide (a = a) = true
    exact decide_eq_true rfl

private theorem a_ready_source_row_is_the_next_class_row
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {event position : Nat} {snapshot : ActorProgressObservation} {data : DecodedActorOrder}
    {path : NormalizedPath} {row : DecodedActorRow}
    (decoded : image.decodeActorOrder? choreo = some data)
    (pathMember : path ∈ data.normalized.paths) (rowAt : data.rows[event]? = some row)
    (active : row ∈ data.activeRows path) (ready : sourceRowReady data path snapshot row = true)
    (initialSegment : sourceFramePrefix group.rows snapshot position)
    (member : event ∈ group.rows) :
    group.rows[position]? = some event := by
  have rowSame := decoded_actor_row_lookup_preserves_its_index (decoded_actor_order_fields decoded).2.2.2.2.1 rowAt
  have sameData := Option.some.inj (decoded.symm.trans group.decoded)
  subst data
  have readyParts := Bool.and_eq_true_iff.mp ready
  have unfinished : snapshot.doneState.done event = false := by
    simpa only [sourceRowReady, rowSame, Bool.not_eq_true'] using readyParts.1
  have parents : (group.data.sourcePredecessors path event).all snapshot.doneState.done = true := by
    simpa only [rowSame] using readyParts.2
  obtain ⟨index, eventAt⟩ := List.mem_iff_getElem?.mp member
  have later : position ≤ index := by
    have excluded : ¬ index < position := by
      intro before
      have done := (initialSegment.2 index event eventAt).2 before
      rw [unfinished] at done
      cases done
    omega
  have earlier : index ≤ position := by
    by_cases within : index ≤ position
    · exact within
    apply False.elim
    have bound := (List.getElem?_eq_some_iff.mp eventAt).1
    have positionBound : position < group.rows.length := by omega
    let previous := group.rows[position]
    have previousAt : group.rows[position]? = some previous :=
      List.getElem?_eq_some_iff.mpr ⟨positionBound, rfl⟩
    have required := group.ordered path pathMember
      (previous, position) (List.mk_mem_zipIdx_iff_getElem?.mpr previousAt)
      (event, index) (List.mk_mem_zipIdx_iff_getElem?.mpr eventAt)
      (List.any_eq_true.mpr ⟨row, active, beq_iff_eq.mpr rowSame⟩) (by omega)
    have done := List.all_eq_true.mp parents previous required
    have impossible := (initialSegment.2 position previous previousAt).1 done
    omega
  have same : index = position := by omega
  simpa only [same] using eventAt


/-- These bases expose the real current/prepared source observations. Further
header, borrow and transport checks may restrict a real call. Arbitrary credit
lists are retained explicitly in the actual fresh preparation equality. -/
inductive PreparedBase (image : RustDescriptorImage) (choreo : Choreo)
    (before : ActorProgressObservation) : ActorProgressObservation → Prop where
  | current : PreparedBase image choreo before before
  | fresh {base : ActorProgressObservation} {previousPath nextPath scope event : Nat}
      {credits : List Nat} {roll : DecodedRollRow}
      (prepared : prepareObservedActorBody? image choreo before
        previousPath nextPath scope event credits = some (roll, base)) :
      PreparedBase image choreo before base

theorem an_actual_retained_candidate_has_its_next_source_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session pathIndex event : Nat} {first last base : ActorProgressObservation}
    {records : List ActorCommitRecord} {data : DecodedActorOrder}
    {path : NormalizedPath} {row : DecodedActorRow}
    (single : oneContainingScope group)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (decoded : image.decodeActorOrder? choreo = some data)
    (pathAt : data.normalized.paths[pathIndex]? = some path)
    (rowAt : data.rows[event]? = some row)
    (active : row ∈ data.activeRows path) (ready : sourceRowReady data path base row = true)
    (origin : PreparedBase image choreo last base) (member : event ∈ group.rows) :
    sourceFrameWord group.rows (groupWord group.rows records ++ [event]) ∧
      group.rows[(groupWord group.rows records).length % group.rows.length]? = some event := by
  obtain ⟨ordered, cycles, position, initialSegment, known, balance⟩ :=
    an_actual_retained_history_has_its_exact_source_word_and_prefix single history initial
  have qualify : ∀ {rounds point},
      sourceFramePrefix group.rows base point →
      (groupWord group.rows records).length = rounds * group.rows.length + point →
      group.rows[(groupWord group.rows records).length % group.rows.length]? = some event := by
    intro rounds point initialPart equation
    have next := a_ready_source_row_is_the_next_class_row decoded (List.mem_of_getElem? pathAt)
      rowAt active ready initialPart member
    have bound := (List.getElem?_eq_some_iff.mp next).1
    have residue : (groupWord group.rows records).length % group.rows.length = point := by
      simp only [equation, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
        Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt bound]
    simpa only [residue] using next
  have next : group.rows[(groupWord group.rows records).length % group.rows.length]? = some event := by
    cases origin with
    | current => exact qualify initialSegment balance
    | fresh prepared =>
      rcases an_actual_retained_reset_preserves_a_source_group_boundary
        single prepared initialSegment known with kept | reset
      · exact qualify kept.1 balance
      · rcases reset.1 with empty | full
        · apply qualify reset.2 (rounds := cycles)
          simpa only [empty] using balance
        · apply qualify reset.2 (rounds := cycles + 1)
          simpa only [Nat.add_mul, Nat.one_mul, Nat.add_zero, full] using balance
  exact ⟨a_source_word_extends_by_its_next_actual_letter ordered next, next⟩

theorem a_checked_retained_send_is_the_next_actual_group_letter
    {image : RustDescriptorImage} {choreo : Choreo} {group : SourceOrderGroup image choreo}
    {session : Nat} {first last : ActorProgressObservation} {records : List ActorCommitRecord}
    {sample : SourceSendAdmission}
    (single : oneContainingScope group)
    (history : History image choreo session first last records)
    (initial : ∀ event ∈ group.rows, first.doneState.done event = false)
    (sameImage : sample.image = image)
    (checked : sample.check choreo session = true)
    (origin : PreparedBase image choreo last sample.base)
    (member : sample.event ∈ group.rows) :
    group.rows[(groupWord group.rows records).length % group.rows.length]? = some sample.event := by
  obtain ⟨data, path, row, _, decoded, pathAt, rowAt, _, active, _, ready, _⟩ :=
    checked_source_send_has_its_ready_source_row checked
  rw [sameImage] at decoded
  exact (an_actual_retained_candidate_has_its_next_source_letter single history initial
    decoded pathAt rowAt active ready origin member).2

end Hibana.RetainedAdmissionWord
